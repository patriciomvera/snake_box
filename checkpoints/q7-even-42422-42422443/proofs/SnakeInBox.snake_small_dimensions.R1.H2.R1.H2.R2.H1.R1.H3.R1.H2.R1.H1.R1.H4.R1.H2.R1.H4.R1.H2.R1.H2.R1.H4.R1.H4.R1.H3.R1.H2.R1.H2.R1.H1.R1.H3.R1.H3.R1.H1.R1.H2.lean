import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 129753781469226) (lf 57349)) (node (lf 319523) (lf 1135014320964337722) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 1004410481391730744) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033517067) (lf 3457359) (lf 15838576720) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 94567664025616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134419) (lf 963883575726948424) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 972892974609006674) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3187075) (lf 8560262138778398425162) (lf 12013723795)) (node (lf 66524816023607) (lf 117658213859356) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1004411577682149384) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643491687329514818043960) (lf 882780299124572168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 1080971124227833896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 963862685005971496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 101160438923300) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597575) (lf 3309867) (lf 120958225186866) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 117658683621448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 13825065032) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 909834883244310596) (lf 16846250187) (lf 16846250187))) (node (node (lf 1417355) (lf 3277145) (lf 8117414167024857743410) (lf 1417355)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 123153356161096) (lf 16443400341) (lf 16443400341)) (node (lf 7986913395) (lf 81372987424776) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286293) (lf 774708755769425936) (lf 1286293) (lf 1286293)) (node (lf 103916399648923) (lf 963856087936204828) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 1080958479508570156) (lf 12684861589) (lf 12684861589)) (node (lf 1614019) (lf 783720897994670124) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 990885382885965866) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 129749620490276) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1220741) (lf 3391803) (lf 111063291478076) (lf 1220741)) (node (lf 57727112241189) (lf 1008923975214694486) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 131956428636256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 1004413780866187334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3260771) (lf 7969885255928744820796) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 79172890853392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269854576788) (lf 8855419057754612645974) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 68727597867123) (lf 8560036922513145774088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416376969) (lf 13087506460) (lf 12416376969) (lf 12416376969)) (node (lf 33539064438813) (lf 1134992876326813724) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 1004418175557320724) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 129752305074196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 13826023502) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 864785691287486508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 13556768842) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 103365233573926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13288210502) (lf 13356032135)) (node (lf 127555698237606) (lf 1135030264486920288) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434513) (lf 9298023806540972556346) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 111063492853834) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035389081661512728584) (lf 3408241) (lf 1044942872669454404) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 6346436651858344083484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 666607518017028104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 9127460872) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684649324680) (lf 1134996726765027356) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 139100905906333) (lf 113260972589096) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827023) (lf 111057050353700) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 93463857414180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509830173) (lf 927841589735833654) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 1135001672419835948) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 15571083368) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 7969885243834116915238) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 8117414162626811232298) (lf 90119)) (node (lf 1400995) (lf 963877535526600768) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 12482838586) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582760) (lf 1004418177973239864) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1400971) (lf 3211601) (lf 129756465823826) (lf 1400971)) (node (lf 8633913991695749628042) (lf 7895981161854204739600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 113257751363656) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 1044950569250971730) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161436819) (lf 3416479) (lf 990910671452045392) (lf 14161436819)) (node (lf 106115288719529) (lf 10469965852) (lf 106115288719529) (lf 106115288719529)) (node (lf 104575551798932480008470554) (lf 105012487913480) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 7969885227341442498568) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 1135014319756378152) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 92367030386728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 1004418176765280294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 1044942872669356068) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335443) (lf 3408175) (lf 107764488110136) (lf 1335443)) (node (lf 100616656707719) (lf 131952334995528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810635) (lf 16107044936) (lf 1810635) (lf 1810635)) (node (lf 1941613) (lf 945863680263340100) (lf 1941613) (lf 1941613))) (node (node (lf 1286289) (lf 3293533) (lf 8560280139982768406578) (lf 1286289)) (node (lf 11142328850567594819598) (lf 819734301850910736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443449541) (lf 138546787582024) (lf 16443449541) (lf 16443449541)) (node (lf 7718199347) (lf 9127100424) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 864780748316999696) (lf 1237139) (lf 1237139)) (node (lf 138001394393243) (lf 85769960620060) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846489067610) (lf 12819005460) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 93468420816916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 11678277678) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 11543314476) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 14966734898) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 1044956066809085988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 120958896275516) (lf 2617319431)) (node (lf 31338833158153) (lf 117660831383638) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 16912449656) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 1004418178912763974) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3506535) (lf 990895278289190972) (lf 13892722831)) (node (lf 133603213598867) (lf 8265069165716397735952) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106488855) (lf 9298167937122211463254) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675405039932162148) (lf 6936741458422261956616) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12416458901) (lf 878307490923020316) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311917) (lf 774711499716657192) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072797) (lf 1062972117538930708) (lf 2072797) (lf 2072797)) (node (lf 141304224719037) (lf 8117540251321749930004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269903) (lf 15033720928) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 963864884029227052) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906676933) (lf 1826896) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 115459861659686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 129755660517446) (lf 40134926016521)) (node (lf 1400875) (lf 7084252365015470014480) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8265105217603160948794) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1004421477716131914) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 3539313) (lf 9003056050843736145988) (lf 87970662170760)) (node (lf 135802102669491) (lf 8043537106642709839900) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 122604673597448) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 127552476479496) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 13087604776) (lf 3959660571) (lf 3959660571)) (node (lf 9298023808194401632412) (lf 131952670539816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555800609) (lf 122609640030244) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056863) (lf 12616957988) (lf 1056863) (lf 1056863))) (node (node (lf 1319069) (lf 864793393975787578) (lf 1319069) (lf 1319069)) (node (lf 48933703852101) (lf 11677925422) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 16376127604) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 1062940778772955174) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8707773023381373927466) (lf 1106053)) (node (lf 10773096719422698307588) (lf 1008913531800387648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772278987) (lf 12483231802) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1062972119954849848) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3162451) (lf 129756868477016) (lf 11476885643)) (node (lf 59927477723179) (lf 783705504831881232) (lf 59927477723179) (lf 59927477723179)) (node (lf 14564352197) (lf 1080981565829988424) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347177) (lf 990910671653404760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 151734483853330) (lf 3359103) (lf 1062970465587003472) (lf 151734483853330)) (node (lf 105565532897448) (lf 8264979100320919928860) (lf 105565532897448) (lf 105565532897448)) (node (lf 120410684874907) (lf 972852292678778888) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 7969903241739952013320) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361557) (lf 837764099630121004) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231151800) (lf 8265105207707556298792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1062972118746890278) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 972886377069330468) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 115461069619256) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 138549404860488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1941701) (lf 131955220676686) (lf 1941701) (lf 1941701)) (node (lf 68727060930605) (lf 990899676335603775) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1417349) (lf 3440993) (lf 882806687403638840) (lf 1417349)) (node (lf 131403384938639) (lf 864770298124697616) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672917) (lf 8265123242996786741326) (lf 14832672917) (lf 14832672917)) (node (lf 16443662515) (lf 909801896485879816) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 8043744272225569259548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 1004400583371014164) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 107762072190996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 13087719478) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 11543707692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 12617244732) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 93469628776486) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 108864805060676) (lf 9597689991)) (node (lf 10920940896786378440740) (lf 1080983768276009050) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998050958) (lf 1008906378532159542) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091565) (lf 990900776048754758) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892706439) (lf 3178861) (lf 8560262131081817030716) (lf 13892706439)) (node (lf 1089973376418857106) (lf 8265105194513416765456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 765686708812726280) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139157) (lf 963859940924637212) (lf 14564139157) (lf 14564139157)) (node (lf 106115557187741) (lf 8855211866882985787432) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 1564708) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 828753594659684388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 983075) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 1135001672419442732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 14497079384) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152083120300036) (lf 3457353) (lf 120959835799626) (lf 9740205152083120300036)) (node (lf 90068884532266470469812234) (lf 6346436645261274316816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078722576) (lf 1008911876090298432) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 115461539381328) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3309941) (lf 990900775847329862) (lf 3422724115)) (node (lf 135801968418983) (lf 94568469331996) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 14966390792) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 7969822176946659196936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 878307491728326696) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 837761894499958824) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 129749620613156) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 655396) (lf 974959) (lf 974959))) (node (node (lf 1319057) (lf 963872585778118714) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 963865983540854830) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 1004410480989077554) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 103365502009386) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 103366038880306) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1135012670153392192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246155) (lf 123158187999296) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 891820491177246788) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611021451) (lf 3293523) (lf 134155183489116) (lf 11611021451)) (node (lf 130304812884139) (lf 105562780467216) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443482323) (lf 1080983764853276744) (lf 16443482323) (lf 16443482323)) (node (lf 140753663541484) (lf 1062972122102333528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312403) (lf 3539327) (lf 8560280160873489334360) (lf 10537312403)) (node (lf 67623924949035) (lf 8265006121918684200988) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 1044909887320743944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1044909887320621064) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813397) (lf 927836092177694764) (lf 10805813397) (lf 10805813397)) (node (lf 565315) (lf 1008898683561574440) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 14966669354) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 115454224498724) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 129754720993336) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 14362280022) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590572) (lf 1062972120760156228) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 3539297) (lf 882808886426894396) (lf 3154255887)) (node (lf 1071961176664227982) (lf 963849490866438160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990910679371776148) (lf 9298167932724164952142) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16846315699) (lf 1044909887320260616) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 981870488727535644) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 891794096455729172) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 115458653700116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778255) (lf 13087801408) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 819749695013699628) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 14966882372) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 765703201487142950) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 120959433146436) (lf 11208351879)) (node (lf 128105521160359) (lf 1080987068958376032) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434569) (lf 1008906380142968886) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 1062958370959122502) (lf 15906676909) (lf 15906676909))) (node (node (lf 44532435656713) (lf 3309933) (lf 7969885260326791331908) (lf 44532435656713)) (node (lf 30239992635415) (lf 8855446040869469945872) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1135030259722158176) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 103363220307976) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139145) (lf 1008913529384468508) (lf 14564139145) (lf 14564139145)) (node (lf 139100906021021) (lf 100066832859176) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 122607894986788) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 1044926379994693668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627507527822) (lf 16912769148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 14764728412) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 7453331373773036159014) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11342520453) (lf 3260747) (lf 14093533264) (lf 11342520453)) (node (lf 129205167038635) (lf 7895963147455695224848) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470512451469747699730) (lf 8043744292016778559552) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040911023) (lf 122610311200848) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3424633) (lf 8560280150977884684358) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 882810539452432392) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 846751502105542664) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 963862690173468712) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 8855301938875533361192) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005191840) (lf 12819152934) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105595) (lf 15570108452) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 1008913531397734458) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874249) (lf 102266795671606) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1004418177570586674) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 11409162282) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 134151828045866) (lf 90117)) (node (lf 352291) (lf 107215269199936) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 12214796342) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 1004411580903374904) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9814001136677396004875) (lf 3490127) (lf 16375513168) (lf 9814001136677396004875)) (node (lf 8633913991695816810658) (lf 7084324422609508073488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16309248211) (lf 981897974504865864) (lf 16309248211) (lf 16309248211)) (node (lf 111225898279995991999184976) (lf 1004421478253002834) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161207443) (lf 3219847) (lf 972892974139195472) (lf 14161207443)) (node (lf 66524279136297) (lf 119857237147676) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978123) (lf 909832137216704520) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445145505848) (lf 7969876220142187741192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 92369916461096) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 981877083783888936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1044936275599491108) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3326251) (lf 127555295051826) (lf 1204363)) (node (lf 100617059377319) (lf 117660831105096) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463941) (lf 14362001480) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279621) (lf 3490139) (lf 7748515314347014651954) (lf 10537279621)) (node (lf 25841409253391) (lf 131951059927056) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836805) (lf 1135030259721961544) (lf 14832836805) (lf 14832836805)) (node (lf 7852679251) (lf 666607517010395144) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220741) (lf 10939924496) (lf 1220741) (lf 1220741)) (node (lf 138001394393267) (lf 981870486714122268) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 122605478903828) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 9932406804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345237) (lf 94568939716652) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1044928579018416170) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 134148203872292) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1613957) (lf 3440955) (lf 12617121852) (lf 1613957)) (node (lf 31338833174537) (lf 1008923977362178134) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 15033368672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 108864469598278) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956875) (lf 3309923) (lf 909830484191166524) (lf 9731956875)) (node (lf 102816619585683) (lf 1134986279256653840) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 981902374564741206) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 8707610875103090622472) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14563860617) (lf 819744752848519196) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860077) (lf 94569274638376) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 972858889748545556) (lf 16980386013) (lf 16980386013)) (node (lf 139105067049149) (lf 134150351650836) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 14362894422) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 14966931530) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 107763280150566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 118760544075846) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 131952335061104) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192777) (lf 927843783054786618) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 122609103142986) (lf 7584211023) (lf 7584211023))) (node (node (lf 1225023081257508872) (lf 3457393) (lf 8117513256112264724548) (lf 1225023081257508872)) (node (lf 93696104730989123407757334) (lf 92369446043676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1004384089891045384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 115457848393736) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320429704) (lf 1135014318951071772) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 864795044787617948) (lf 117659019165736) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843297) (lf 122609103093796) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1062942977795899428) (lf 1056891) (lf 1056891))) (node (node (lf 4362346513) (lf 981884785264377910) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745223) (lf 102266258800686) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 15839256684) (lf 16040911015) (lf 16040911015)) (node (lf 3490067) (lf 8707755006783841157158) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 8707709972986590625834) (lf 155655)) (node (lf 1466531) (lf 981890282822516800) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 117660227125306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033566376) (lf 972882535221231672) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1663115) (lf 3244369) (lf 134154512400466) (lf 1663115)) (node (lf 1417261) (lf 8264916043329066860560) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 1135020364117164104) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323209296) (lf 1062964968028889170) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 1044953867785797712) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 138548935098396) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 122604673957896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 8117459179931387346952) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799962132) (lf 11544059948) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557171361) (lf 1134999473396187176) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 1004421475300212774) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 1062957271447273508) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3457327) (lf 108863999754296) (lf 1597587)) (node (lf 127005875314855) (lf 131954482479176) (lf 127005875314855) (lf 127005875314855)) (node (lf 1941707) (lf 983112) (lf 1941707) (lf 1941707)) (node (lf 68727060930667) (lf 1004418178778546244) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1417361) (lf 3318163) (lf 7969840217733447778360) (lf 1417361)) (node (lf 96218744414351) (lf 7600878292670588829712) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564237461) (lf 8265105228598277226574) (lf 14564237461) (lf 14564237461)) (node (lf 16577896691) (lf 828737101985251336) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 89619861930000) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 1134992876326420508) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846287716380) (lf 9932890132) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366077) (lf 97866467393556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 13087653934) (lf 270363) (lf 270363)) (node (lf 1459221259681833026) (lf 113261241024556) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876069) (lf 12819300408) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 1062977062656868388) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 127555966140476) (lf 4764803079)) (node (lf 57728185999397) (lf 1135024766928781398) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 864791188845625398) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177957) (lf 972886383981690950) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3539303) (lf 1044938474622943292) (lf 11745222795)) (node (lf 837769598262853778) (lf 8855364976076177129488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 1135024762164019286) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407238955417700) (lf 7231889363602151653384) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14563942549) (lf 89620667236380) (lf 14563942549) (lf 14563942549)) (node (lf 68723839311901) (lf 7895981175048344272936) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810589) (lf 1099000914557960212) (lf 1810589) (lf 1810589)) (node (lf 141304224653501) (lf 8560262109091584475156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564827) (lf 15033983072) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1008900880974020652) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 14094426194) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 118758396592166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 134153707094086) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 702640711539064848) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771784) (lf 9298167921729048674362) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194347) (lf 1004423676739420234) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3178869) (lf 9003074065242245660740) (lf 1204243)) (node (lf 101717107859607) (lf 8855193845887406506012) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1004393985495842824) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 129751499767816) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 819747502097350696) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 11275272232) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332287299617) (lf 118753631862820) (lf 53332287299617) (lf 53332287299617)) (node (lf 1007735) (lf 13153894436) (lf 1007735) (lf 1007735))) (node (node (lf 10805813393) (lf 102265520717882) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 138550143057966) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 16375513183) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 8560262118987189125158) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 990885382684540970) (lf 1138821)) (node (lf 10773348923201055662114) (lf 1080969474624847936) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893197963) (lf 138550948364346) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 1099000916973879352) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3195219) (lf 134154915053656) (lf 13624369291)) (node (lf 59927477723173) (lf 7600842263873569800208) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443449555) (lf 117655797940296) (lf 16443449555) (lf 16443449555)) (node (lf 1153054011731837160) (lf 1004423677678944344) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 151734014066692) (lf 3383707) (lf 1099008059235991632) (lf 151734014066692)) (node (lf 1531963) (lf 837755300651417628) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 1004421473286946824) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 8707773004689676255240) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 864785697394393132) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 963862687287787560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876131) (lf 1099000915765919782) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 1062958370958917668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 118759604551736) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 963883583041880142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1941725) (lf 13825409102) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314408036) (lf 990899676537126980) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1417373) (lf 3473761) (lf 891813886658396216) (lf 1417373)) (node (lf 855780147877691534) (lf 7600923328666862616592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482261) (lf 9298140911126400680014) (lf 16443482261) (lf 16443482261)) (node (lf 16577880275) (lf 74772159692808) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 1008895936393117712) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8265105201110486532124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810651) (lf 828743701672427540) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672658288700) (lf 108861583835156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 12483584058) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 138550008840236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 14966816828) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 6936741474914936373286) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 13153992772) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 1080983770423492698) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 100063611781174) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177901) (lf 1044943978019749958) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892968591) (lf 3195245) (lf 9002983988851651575868) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 9298122862643030704144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 1135026961187274842) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754148) (lf 8117333079141820743688) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12416458889) (lf 981874339434151964) (lf 12416458889) (lf 12416458889)) (node (lf 139101174472891) (lf 774711502937882664) (lf 139101174472891) (lf 139101174472891)) (node (lf 794719) (lf 778276) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 846767993437601828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826967) (lf 1335416) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 8265069181109560524844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 14496292952) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907719) (lf 3162443) (lf 127556905664586) (lf 9731907719)) (node (lf 102816082665643) (lf 92368640737296) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 105561169920064) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 122609640030288) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3342709) (lf 1044943972181082182) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 774704902646890524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498056) (lf 1004400582565707784) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077753) (lf 8560117987306438590472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 92369916067880) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 864783492264230952) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 129757338239012) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974943) (lf 14093533220) (lf 974943) (lf 974943))) (node (node (lf 1581217) (lf 981886984287633466) (lf 1581217) (lf 1581217)) (node (lf 57729259970569) (lf 1008901980485648430) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 107763548586026) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 107764085456946) (lf 1138823)) (node (lf 1368103) (lf 113260637044808) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 131954281152576) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187979) (lf 3342675) (lf 129757942218856) (lf 1187979)) (node (lf 15906218155) (lf 9664266256) (lf 15906218155) (lf 15906218155)) (node (lf 14832787605) (lf 119854821228616) (lf 14832787605) (lf 14832787605)) (node (lf 140753663541480) (lf 1099000919121363032) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220755) (lf 1597475) (lf 8707854113463434182744) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 864776898415689756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1062954524547579912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 1062924286098538504) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 963864889196724268) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 1080956277599633448) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1004410480452206634) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 118753162035236) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122437) (lf 3522871) (lf 134152767569976) (lf 1122437)) (node (lf 1384489) (lf 1080977171206242382) (lf 1384489) (lf 1384489)) (node (lf 61028331806791) (lf 138552827412566) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788193594314358828) (lf 1099000917779185732) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301739535) (lf 3162467) (lf 7969876248729490063420) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 981863889644355600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 1080977168320561230) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659209) (lf 756694358065217564) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026797) (lf 1008892086491807772) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853149) (lf 1004411578487455764) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 118757188632596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 1335368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 819749698234925100) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 13289119814) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 8707628905994274553894) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 127556503011396) (lf 13355835527)) (node (lf 128104447402121) (lf 123156242038880) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523123217) (lf 864793387868880954) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484269) (lf 1062972120894373958) (lf 16980484269) (lf 16980484269))) (node (node (lf 1224996691971784712) (lf 3342701) (lf 8117459212916736180292) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 1008885489422041104) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 122604673818632) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 107761266884616) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302433935496) (lf 1080953531236483100) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115557073053) (lf 102265856147496) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843423) (lf 122608700391460) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 1062940778772611108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1008900882584829996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 14967079004) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 8117414160427787976742) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342585993) (lf 3293515) (lf 14496235600) (lf 11342585993)) (node (lf 102816082649227) (lf 8264898028930557345808) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 9298167925027583557696) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16040714415) (lf 129757338239056) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3449251) (lf 945866977925791818) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 102265050841116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777879) (lf 882780300131205128) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950943320) (lf 7969840191345168711688) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 981877088682983464) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 864783495485456424) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 14966636582) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 15838576676) (lf 2105591) (lf 2105591))) (node (node (lf 15101075617) (lf 1080966176089964602) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745161) (lf 105565330604086) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 1004421476105519154) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 118758665027626) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 801734197529428010) (lf 155653)) (node (lf 417827) (lf 927847087293972544) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 138550679928886) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 1004413779926663224) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171595) (lf 3539279) (lf 120960372670546) (lf 1171595)) (node (lf 8633859947400709554314) (lf 774698305577123856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 1008919572671742024) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161132323242088) (lf 990907373118521426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3375485) (lf 990907372917112912) (lf 12013756563)) (node (lf 66524816023593) (lf 123155772080156) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 909801897895477256) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955257345633878072) (lf 8560172030501967134728) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237069845) (lf 107213658980392) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788228421268288241696) (lf 1008898681950765096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 103359462211620) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335435) (lf 3391789) (lf 129754318340146) (lf 1335435)) (node (lf 96218610196615) (lf 123156241842248) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663173) (lf 14630469704) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 107764957970500) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611021445) (lf 3244381) (lf 7969939293626715226162) (lf 11611021445)) (node (lf 61026049810471) (lf 9664659472) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482329) (lf 131949449314376) (lf 16443482329) (lf 16443482329)) (node (lf 7852679219) (lf 747672307484622856) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1008892084880998428) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 747678908379611156) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 81369229459476) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 107213927415852) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 102266124582956) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1099000916034355242) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 990910671452045348) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 115461338054716) (lf 13221666949)) (node (lf 57728185999399) (lf 1080981569252753494) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 138553498501216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 122608834707526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 3342691) (lf 945859281344397372) (lf 9731956871)) (node (lf 133603213631667) (lf 7896134284241535614992) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 9298140915524447191126) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 93467615510536) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139159) (lf 837759151358033948) (lf 14564139159) (lf 14564139159)) (node (lf 68723570860061) (lf 6715389554328785485864) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 1004421474092253204) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 7231952420594004721684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 14631067738) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 864785694508711980) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 1564752) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3342661) (lf 120959567364166) (lf 1122313)) (node (lf 1044936279962468488) (lf 1135039058432458864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 1008908577555415098) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 3482023) (lf 8560280149878373056580) (lf 9731956873)) (node (lf 101717107957927) (lf 7084306414808068325404) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 105012487553032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 118756383326216) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320413320) (lf 774711505823563816) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1135012671898730668) (lf 119858042454056) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 53332555800657) (lf 14965932068) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056887) (lf 11945787428) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 1008906383028650038) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964745) (lf 11677532206) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 15838576735) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 8707773021182350671910) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 8707755008982864412714) (lf 155659)) (node (lf 24741763391493) (lf 981891934036115520) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291233317385788735498) (lf 123157785346106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1004421476508172344) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3260753) (lf 120960775323736) (lf 11476787339)) (node (lf 33538124898341) (lf 8855211853688846254096) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 981902372551442504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 1062972121699680338) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1220629) (lf 3506557) (lf 1062968266563715152) (lf 1220629)) (node (lf 12416639145) (lf 7084387479601361141788) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 945830694914506760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 8560181037701221892104) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280084) (lf 13087637548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197728441) (lf 8265069178910537269288) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 1098986069003108388) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 111063023042616) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 10939727944) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906611397) (lf 16912449608) (lf 15906611397) (lf 15906611397)) (node (lf 62129722712109) (lf 972885278027612228) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11611119749) (lf 3375457) (lf 8560136028093227171896) (lf 11611119749)) (node (lf 131403384971431) (lf 8264961079325340647440) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449493) (lf 8855401038958056620110) (lf 16443449493) (lf 16443449493)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 927831143100301328) (lf 1499287) (lf 1499287)) (node (lf 138001260109995) (lf 8043708243428550230044) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 14966489108) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 101165002326036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 878304193596047406) (lf 270351) (lf 270351)) (node (lf 1459205866317692932) (lf 123156845821996) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315726437) (lf 14966784056) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 1099005860212703268) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 129754989428796) (lf 4764917767)) (node (lf 57727112224777) (lf 1008926174237950042) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 927841584031531062) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823917) (lf 972886377539240006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 3211625) (lf 1062952873400860732) (lf 13892706443)) (node (lf 1089973376620322978) (lf 927820696129224720) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151174) (lf 8855446081551400173658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675407239156768868) (lf 7305676339897124077576) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12416360585) (lf 927831143905607708) (lf 12416360585) (lf 12416360585)) (node (lf 68723570745373) (lf 8043555127638289121320) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 122606686879780) (lf 16980353181) (lf 16980353181)) (node (lf 141304224522429) (lf 8560280123490093989908) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 16107462768) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 1080958476085690412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 14093639762) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 120957419880486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 13556645962) (lf 79791760605864921497911300)) (node (lf 25841543503883) (lf 8264843985735028801552) (lf 25841543503883) (lf 25841543503883)) (node (lf 12396644407632502259728) (lf 927847081589669952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 1062972121162809418) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3228021) (lf 7969903275824812474438) (lf 1543675923)) (node (lf 135802102669479) (lf 756690507358601244) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 860280996443275272) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 134149546344456) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 837761900606865448) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898615964) (lf 138549740404776) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106389051217826615441096736) (lf 122610042732580) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007727) (lf 13288128548) (lf 1007727) (lf 1007727))) (node (node (lf 12953329821) (lf 927843788759089210) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 864786790799114286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 16376389748) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 8707854085975643488294) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1062942977796210730) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1080971125838446656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772377291) (lf 12885491776) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 1004418178241675324) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3227987) (lf 127558113624156) (lf 13624500363)) (node (lf 1351139265865949220) (lf 8264925050528321617936) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14564352149) (lf 1135024762163740744) (lf 14564352149) (lf 14564352149)) (node (lf 1153054011731837160) (lf 1044953867785855064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243008891726479364) (lf 3473791) (lf 8560262143176444936274) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 990866691188293640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 972852292208951304) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861595) (lf 94568939323436) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151776) (lf 8855419032465845207080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 12819185706) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 111056043720740) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 120958627840056) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 981897979403911246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682628) (lf 119861129461846) (lf 129757137682628) (lf 129757137682628)) (node (lf 13429734148749317144620) (lf 1044942872669577284) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907479498884) (lf 3490145) (lf 8560262128882793775160) (lf 774704907479498884)) (node (lf 1071961176664260774) (lf 8265006115321614434320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443285653) (lf 8855446074954330406990) (lf 16443285653) (lf 16443285653)) (node (lf 16577880243) (lf 972852292208590856) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 9298122869240100470812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 1004403881905946644) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 111060607123476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 13087752250) (lf 188431) (lf 188431)) (node (lf 1876165) (lf 6863008545114027376684) (lf 1876165) (lf 1876165)) (node (lf 7852630117) (lf 13154902084) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 7305676356389798494246) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 115461874925636) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 1135026965952036954) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8781650092016033906830) (lf 8265069186607118663734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1044943972181205062) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 9003056046445689634876) (lf 7600842263877932630150)) (node (lf 1499191) (lf 8265123208911926280208) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1080987063925211232) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 97865662087176) (lf 2023543) (lf 2023543))) (node (node (lf 14563942537) (lf 981891931620196380) (lf 14563942537) (lf 14563942537)) (node (lf 103916399599773) (lf 95668786282536) (lf 103916399599773) (lf 103916399599773)) (node (lf 778331) (lf 1826852) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 91264834125860) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564815) (lf 983107) (lf 1564815) (lf 1564815)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 14967046232) (lf 6912794663) (lf 6912794663)) (node (lf 3440907) (lf 8560118003799113007142) (lf 3440907) (lf 3440907)))) (node (node (node (lf 11342520455) (lf 3195211) (lf 129755928952906) (lf 11342520455)) (node (lf 96218878664843) (lf 756683907067609104) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668972421186) (lf 1135012667535720512) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040943791) (lf 122610042732624) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3252619) (lf 8560262136579375169606) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 8264916049926136627228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346977352) (lf 1004403881100640264) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 66528305946681) (lf 7231970428395444469768) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 107213658587176) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 7896071247040891846696) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 134155384815652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 909407) (lf 14496235556) (lf 909407) (lf 909407))) (node (node (lf 1843361) (lf 981891933633462330) (lf 1843361) (lf 1843361)) (node (lf 57730333810761) (lf 8265069182209072152622) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 1004413779524010034) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 108863060230186) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 11946033202) (lf 1204359)) (node (lf 30239724216359) (lf 113262784528456) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 12885884992) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611119755) (lf 3424599) (lf 134155988795496) (lf 11611119755)) (node (lf 15906349229) (lf 113259361976336) (lf 15906349229) (lf 15906349229)) (node (lf 16443400389) (lf 1135026961187029064) (lf 16443400389) (lf 16443400389)) (node (lf 140753663525096) (lf 1062972122370768988) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 9003056061838852423768) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9298023790048298139676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1062924286098661384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 8560262102494514708488) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684894365) (lf 981879287706239020) (lf 12684894365) (lf 12684894365)) (node (lf 614467) (lf 1134999473396580392) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 909820589593149482) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 120952453726244) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3326265) (lf 107764756545596) (lf 10000343173)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 123159932829786) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 909835989198389318) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3195235) (lf 8560172059089269456956) (lf 5301723147)) (node (lf 11289920815357227327522) (lf 1008885487811231760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098997070428668052) (lf 9298239990318203011150) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376981) (lf 774708756574732316) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 120956211920916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1597512) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 837764093523214380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 13288333382) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 97867675353126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 129755526299716) (lf 11208417415)) (node (lf 128105521160329) (lf 123158389522528) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192783) (lf 8265006138411358617658) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 1098987173548294214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023080250851336) (lf 3285391) (lf 8560181070686570725444) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 9298167898639304491024) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 122606687084582) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 108860778528776) (lf 7986896983) (lf 7986896983))) (node (node (lf 972865490509791368) (lf 1080971123422527516) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 139101174472877) (lf 105564391079976) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827035) (lf 108858027065380) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 11408850980) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214830097) (lf 837769597188259894) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852103) (lf 9298167914032467279916) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 15570821224) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 8707709970787567370278) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756683911430455428) (lf 3359055) (lf 14764703824) (lf 756683911430455428)) (node (lf 129205167055019) (lf 8855193839290336739344) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 1080969471739166784) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 134153237332048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3473785) (lf 972888576092667978) (lf 12013707411)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1004410478170505224) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943288) (lf 8560136001704948105224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9298023796645367906344) (lf 1564847) (lf 1564847)) (node (lf 1153045214564909216) (lf 1004400584578973734) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105583) (lf 16375513124) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 102265521111098) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485877768) (lf 12214403126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 1062972119552196658) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473695) (lf 120957688315946) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 7305739408983605051434) (lf 548869)) (node (lf 1368227) (lf 927848738507571264) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 105565599039546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108541542568) (lf 122607895183416) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1269899) (lf 3178833) (lf 127557442535506) (lf 1269899)) (node (lf 8633913990596238000266) (lf 7600833256674315042832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16309182611) (lf 1080977167783411784) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992464) (lf 1004423677276291154) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 3391869) (lf 1062964968028782672) (lf 14161240211)) (node (lf 1405189058732695606) (lf 131951865233436) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 67626072694859) (lf 1004413776705437704) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 891787498379329544) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521685) (lf 1134999476013858856) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705601568) (lf 1080956277062434856) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 122606687223846) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 107757508788260) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597579) (lf 3359023) (lf 103366441533496) (lf 1597579)) (node (lf 127005338443943) (lf 123158389325896) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611403) (lf 15033172040) (lf 15906611403) (lf 15906611403)) (node (lf 9224444023324234301610) (lf 122608700489796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187973) (lf 3277149) (lf 8560262125584258891826) (lf 1187973)) (node (lf 11142328850567594852366) (lf 138548129792016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832836757) (lf 1135039055815114824) (lf 14832836757) (lf 14832836757)) (node (lf 7986896979) (lf 765686706262540296) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 837759150552727568) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 1080949679992668188) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 1004393986301149204) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 91269397528596) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832607389) (lf 1135001675037114412) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 105564659515436) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 12819251250) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 1044953867785797668) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3506491) (lf 118759872987196) (lf 1105927)) (node (lf 57727112241161) (lf 117658683899990) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 16107110512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 945864779774967878) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745239183) (lf 3424615) (lf 972880879511273532) (lf 11745239183)) (node (lf 133602945163411) (lf 8043708236831480463376) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426915254343) (lf 8855446079352376918102) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675407239156768882) (lf 6789167505832317108232) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10805747849) (lf 864780749122306076) (lf 10805747849) (lf 10805747849)) (node (lf 35738221912093) (lf 7084324435803647606824) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 1044916484390510612) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 846758099175309332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 927836086473392172) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443613413) (lf 778320) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 11140726822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 127556637229126) (lf 22541129293831)) (node (lf 127555698237576) (lf 85771570872336) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843385361) (lf 1135009369000837178) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449927759) (lf 972888576562495562) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715081) (lf 3506545) (lf 8707908145663846449220) (lf 10805715081)) (node (lf 101717107957911) (lf 756690504137375772) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 74773166325768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 120955406614536) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 11275624488) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730652) (lf 123156577386536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70925010313305) (lf 115455096930340) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056879) (lf 12348489764) (lf 1056879) (lf 1056879))) (node (node (lf 6510092321) (lf 1080963977066709046) (lf 6510092321) (lf 6510092321)) (node (lf 57729259986953) (lf 123156980039726) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 15839518828) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 972868784883367974) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 909820588586516522) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1008911880586788928) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698537163) (lf 131953878499386) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 990893079467360312) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3342673) (lf 127557845188696) (lf 13624270987)) (node (lf 59926403964965) (lf 9297933711458680799248) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832836819) (lf 1008923970718318664) (lf 14832836819) (lf 14832836819)) (node (lf 132507192107241) (lf 1099000918718709842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243008891726479364) (lf 3539325) (lf 1098997064119550032) (lf 1243008891726479364)) (node (lf 12953526441) (lf 837755297430192156) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 1004418174752014344) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 8707754990291166740488) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164998020239958042) (lf 819749701120606252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 869299194305118368) (lf 8855364989270316662824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990885) (lf 1044957720237375526) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 108857020432420) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 12348686392) (lf 1409359877)) (node (lf 100617059360903) (lf 13087211592) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810629) (lf 123159127523406) (lf 1810629) (lf 1810629)) (node (lf 68727060930661) (lf 1004421477313478724) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1286277) (lf 3408225) (lf 9002857885863061717048) (lf 1286277)) (node (lf 131403384971407) (lf 837748700360425488) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482309) (lf 9298122896727891165262) (lf 16443482309) (lf 16443482309)) (node (lf 16443662547) (lf 891787497707962376) (lf 16443662547) (lf 16443662547))) (node (node (lf 1761431) (lf 963859940119330832) (lf 1761431) (lf 1761431)) (node (lf 7010609527555859234970) (lf 9298086840443081441308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305051) (lf 801722103908155412) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 103364025614356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 12215148598) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 131952938975276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 12819333180) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1099008059235991588) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 134153036005436) (lf 4765048839)) (node (lf 57728185999369) (lf 1008926176385433690) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 963870381587365942) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980517101) (lf 1004421477447696454) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222791) (lf 3309929) (lf 1098981670956695612) (lf 11745222791)) (node (lf 1089971177395601554) (lf 9298086833846011674640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103366625961301253300994070) (lf 1008926171352268890) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 7453250292487068925960) (lf 16980549875) (lf 16980549875))) (node (node (lf 14563844233) (lf 927848736091652124) (lf 14563844233) (lf 14563844233)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353181) (lf 122606955348004) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 11140382756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 16107724912) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 94566053642284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 14966997074) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 127554489745446) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 118760812511306) (lf 9740205152082650513412)) (node (lf 58827026571307) (lf 9297861653864642740240) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716465226540187664) (lf 963875879145504832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3277173) (lf 972886377069412422) (lf 1812111379)) (node (lf 100617327796375) (lf 9297915703657241051164) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 12818907144) (lf 66526426882121) (lf 66526426882121)) (node (lf 1112522164304265398) (lf 828737103596027912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537361555) (lf 864783498371137576) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 819747495990444072) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 127550328922148) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007711) (lf 13556596772) (lf 1007711) (lf 1007711))) (node (node (lf 15100813469) (lf 927848738104918074) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 927837185985019950) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 1004403883919212594) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391773) (lf 101166478721066) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 101167015591986) (lf 1335429)) (node (lf 10773348921001831055364) (lf 107215269593152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 119859653066816) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 972880879981101116) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537279627) (lf 3277139) (lf 129757136912476) (lf 10537279627)) (node (lf 12684992683) (lf 100065222246416) (lf 12684992683) (lf 12684992683)) (node (lf 14832787653) (lf 1008926169741606984) (lf 14832787653) (lf 14832787653)) (node (lf 132507124990184) (lf 1062968266563772504) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 151734483853316) (lf 3506559) (lf 8560280157574954451026) (lf 151734483853316)) (node (lf 32439015923739) (lf 864776895194464284) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 1044940126038065160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 990866690986868744) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345243) (lf 107213927022636) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231119008) (lf 8855446054063609479208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990887) (lf 11409285162) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1062960569982205988) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 127555697705016) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1008919577168183374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 1062957271447494724) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3514795) (lf 7305793462074738245692) (lf 1171471)) (node (lf 1071961176664260750) (lf 927820693310603280) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854691524) (lf 1008919574282502222) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16846315731) (lf 990866690986508296) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8855419025868775440412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 1004410478975811604) (lf 14832853149) (lf 14832853149)) (node (lf 114852565098911132447113276) (lf 9932767252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778263) (lf 12886237248) (lf 778263) (lf 778263)) (node (lf 1613957) (lf 7084369473998944649260) (lf 1613957) (lf 1613957)) (node (lf 7315693637) (lf 13154115652) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 7453250308979743342630) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 118760409858116) (lf 13355786375)) (node (lf 101716168335497) (lf 1080987066810892384) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 9298122883533751631926) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1062958376529264710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 3260781) (lf 891820483728162884) (lf 1187857)) (node (lf 31339772796967) (lf 9298140877041540218896) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 9298240000213807661152) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147507) (lf 101164197019656) (lf 8121147507) (lf 8121147507))) (node (node (lf 14564139169) (lf 1008895937198424092) (lf 14564139169) (lf 14564139169)) (node (lf 139100906021037) (lf 783718698971414568) (lf 139100906021037) (lf 139100906021037)) (node (lf 778327) (lf 122607492284452) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 972868784883023908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826959) (lf 1597560) (lf 1826959) (lf 1826959)) (node (lf 48933166964805) (lf 963864886311043116) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118569510) (lf 14765514844) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375377) (lf 7231970444888118886438) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907717) (lf 3244363) (lf 134153975529546) (lf 9731907717)) (node (lf 129204361732267) (lf 7600815242275805528080) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470404365078690807826) (lf 8265069192104676802624) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16040911055) (lf 120959097602128) (lf 16040911055) (lf 16040911055))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 8707836089169320017990) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 774704905868115996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510664) (lf 860290892048072712) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926621024345) (lf 7305757404690416893960) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627475) (lf 927833893154439208) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764448) (lf 1004396186532397094) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 115457138689183988937637950) (lf 14764703780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 1008908582051905594) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852041) (lf 8265105211006091182126) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500509225) (lf 122607492530226) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 111062083518506) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 118759201898546) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 117653516124195) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 138551351017536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286283) (lf 3211609) (lf 134156257230956) (lf 1286283)) (node (lf 129754989961386) (lf 117657408552976) (lf 129754989961386) (lf 129754989961386)) (node (lf 14161584277) (lf 1080987063388209224) (lf 14161584277) (lf 14161584277)) (node (lf 1990771) (lf 1099008066416705644) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 756694357259911184) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 927827290380369948) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 1062972116733624328) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8707836055084459556872) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832378013) (lf 1008900885470511148) (lf 14832378013) (lf 14832378013)) (node (lf 680003) (lf 95669054717996) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1004418177033715754) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 127550328799268) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 108864268189756) (lf 13221568645)) (node (lf 22542605918217) (lf 1135020366734786638) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 14630715482) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177963) (lf 909835982755938374) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723143) (lf 3228003) (lf 891816085681651772) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 1080943082922901520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269451923604) (lf 8265123247394833252438) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 14563860629) (lf 10940022812) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311931) (lf 9298239962830412316700) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 122605479264276) (lf 1843421) (lf 1843421)) (node (lf 139105067245757) (lf 127553281785876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 13825761358) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 837764096744439852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 14966898758) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 134153572876356) (lf 13355901063)) (node (lf 101166412513416) (lf 1135030262339436640) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 864793391090106426) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999))) (node (node (lf 1225023081257508878) (lf 3375473) (lf 972885277557784644) (lf 1225023081257508878)) (node (lf 65424633159703) (lf 9298239956233342550032) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 118760074371160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 111059801817096) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878685320429716) (lf 89620667629596) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 139101174472861) (lf 11274879016) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827031) (lf 122608834625572) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 909820588183601188) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346525) (lf 864791194952532022) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874311) (lf 1080958476622889004) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 15570108511) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 8707745999584586399782) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1138699) (lf 3440975) (lf 15570108496) (lf 1138699)) (node (lf 129204361715851) (lf 756683910288834576) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309215443) (lf 1135012667536113728) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 134155384815696) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3539321) (lf 990902974870585418) (lf 14161191059)) (node (lf 35737953558569) (lf 10469572636) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843417) (lf 891817738707189768) (lf 1843417) (lf 1843417)) (node (lf 113643749955258445950812216) (lf 7305793433487435923464) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 1008898686447255592) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 927833887450136616) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1004403883113906214) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 97861903990820) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 1135009371618508858) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 117659958689846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 1099000916571226162) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 127554758180906) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p34618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e289bc66f226d14762ae851c8a33157428c45178aba145a28dc55d0a3515de2ad85768aeb156c2ba457b8ab615ea91ec3a324bd4876104921c8b4f169c91e51f183da47c28b5c55f22d5469610591a4a2eb0dec8ba4637840e18da945c5c30da54a26338869aa50f03a402c8234856f08c411b85e3056d4a160eb8796a50700dc1d85281a3fa0ec293fc0f3177d1fa645587e9022549f62cb86d2903323ec40c527b825e49040ae483991f620e293cc05903b149de8ab82bea4eb19c434a527383e203a2938c6c924df0ec4936c86311e149ae0788bbea4d307cc1ca5267a40223c2932c05924ba08d2931c63d0c9216a2930c7970562076292fc0610bd20f4a92ec0cf019600b21d8c3990761496e2cc8021046949662a987ad0add495e1be80c722b949560be80c303b1494e2e086068fef21643fb523f83ce48fa928c1f102b5493e38b83308ae7154c2b9524d8bbe181a925c66d0cd616a2924c37b025a0bca923c8b111f323ec47c52458bbe180a921c77b0f061d5a5dfc399006e044c8fe83b096272efc58d8b1306762bda920c55f227248cc37484e4a47f154c3d6856f236644ca62fc3a50c4a16a25dfcc5f178a0cf45df523d8b32008411b433386f20cca91dc1bd038e056a411c84b104548e60e281d302b548de916923583d2071c0d4523380aa08da918c5e70bc61e5a917c27306610afe10282bea45b07a40ad4c5f86820d1c62f522b8e2e0cca8d4c7af235148a63d98392919f233c3e8c8ab0fa1489e0f88162a44b04b417c5223874617741e75151840e177c1194827a2a2209a910c0b905510cd61bc8334a43f0de438b8334a43b189404a828685730df415c521b86ee07b41c752198b6217ea90bc2b5242b19e433a85a889ef131427b43978f720e5a909c3f30b620ec2908c79d0e65483e09784e290430e74309882104e148360de81c702b909c6101808104e1482e35784b8a41316dc1d948639156218a903c1bd038e058a902c0f3006a45b4901d1650225480645587e8a3ff171c3a886d2a3fb21943f5c84b0fd547ee0f787870ef215142bd51f98b2a165c39151398bd244e2228c55b019211428fbc3770f7207ec1c951f58f7207ec1ca51f38cca0dd405c82a6a3e30d7c8f7c7b307290e1e3cf836f03ce0d241c351ed8cca18c434451eb8f420e128f4c5530f5211a42b851e783ee0e521d7c3990b6e0eba8a7c5b5229d479640f8802a3c71a940788113057e478641887e48afb1ee42be4831920220c22bec55b03f615f2875d1e10b7a16e487551e19f1616d47c641659ed608fc7e1416182c206fc0b251df82121232170c37305c1477601983af00d61f363e6885ca3630dbc8d851db80660eba8ecc3a300b6034c1e950058406081480251d785ca44e2163c02d22820b1c17b51d5909a474e4898826a3a33c8c11f8f26a39f22bc3f7c9090fdd47360f991cb825e058a388c7130e2216a28e4c1f7238f031c07451c59ee23f1c11f8ee0846b081c11a5139840e44e27d0c23f1f41470e1bb8396a383170c30151bf8362037a8dec16b0a1946ee332868aa373199410e82a8a2ab15840699154a36f1c642418518a36b154c0f391b10ae246ce42a88b5916e22d28d8c1e7071146be02080f9005946b609681f30616058a8d5c3790e3e46a63358796a34f07ec1cb51a58d76042416751898b12462431c51a381e204528d0c5b3042d467e2ea804f07854676048859b0b32165414481770059466e0369199900a1f3648187cca32f19c434c5195852608628c9c04b00dd464638b8796a31f1ebc3ab518d91aa201a8c5c7bf10b5462646889011175461e39486caa30b07cc0af47e783d2057a3e1c8610f861f9c0875183816a06440cc81d8a3030c940ec517f875e18e48bec85f11ab23d446a517b833a039c05a51798e561b2a8bbc7c311de1b2a8bac6ed02720bda439c8731202216a8b9c147027607628b8c5bb006e0eca8b7c0f3022945b62de8218a2d71bb409c84e2a2d30e7c35180f308f5459e08a91659012458e46e87e6a2c319bc34c515f838206fc15c878b05f1457633882b8906f1c0c41b891311ed456e38a8518a2b3022405a463b8ab615f231bc5df04b20bac02e82368aff18ec2bf86368d3b052409e81d88d2f1a5c3be869c81f7183c31c40f981f603e40ec51579062240447551558cf611428a5c37d056d1d862b0867b08a91d7e3af87790ec144be105912e800f001c001914aa2a71584228486d915621b28a8c91311bd219e48088728f7f1efc4334f5f8c22183c7af481f9202207a434c86910e9451e3089146a29f1cac31c483d825e07623e4c7c91079225e3e18896a29b001c00085cf078123362fd87c18f822332419c7c3106521a63e08868a297183c204514990ee23d444a514791a218e2410c4090f8a208243dc87312022342408c90310210ace1be82b28f8b1f1443d480f9202203a8a2c8b30fb723943ed5143826604dc0165141826a04c4016513f825604a4016439586ee0e5289ec0b901c144ee34c85c10d3544e60308236a26f15742078450a26b0d440f68394a2670dbc1c35131840e0aac140512f81fa1ac4167512d83d204b40b1421583fe0852895c2070b2e0b1411c51298f021de40b98332a24f1e043bf912580b201740ec5123861a04b40b043ad87320eb2890c29105263d7288fc1e70709) (ReplayFast.packedGroup 6 0x4b1e2a1857aa58b198c1dd8446a5874a4c06f52c183ea15ec2a1825491d3215c47452b983f215ea958d2b50ae5095695c8255185631245b592c11886148461f855d03d202a455280691d52354495852c1a572147c12a92bf83de15ea95ec7291dd54aee0d8831ca57309542a58f76a563065401d9213a4e201f212acc4916124ac45848c2b1892095460e836d0f42077c19c913310aa22d490948a3914603845f480b7017609cc8a5867b18654ade27f863a84ab095493052b5916a239a959c67122954a9633d914a84ab2c246248255183a0db495292b18a3e149c957cc43255b07d42bd52a58672077c17e8c490f420e1442a88b51856484e6018c4322f7484c2b84c0389fe0e2e0fa863a84ab2c24624838b04aa147c293857b1885207633482a884ab2c249528c4303c231243cf830b18060e2c17e8c2b04aa13a40ac856f116222747bb8ea909d213ec2518c391ed61b8c09383db09a109560f08c490f3e300c6158b6b1eee3dd42758c39025e4ab4754917b1e9e08745f492af04aa207445a857107d2118c7b58c47085a465a957cb6b0bea0fbc1f18c471ed63db48ae803f00ae031c03e52ad9eea01941f8815d09623daa909c46308ae484a955c5c52553177430352a7915e1fbc19c834f182205a40c752a589fe0e2c31d5241a4821a2a951c7db0fe54a8644b88608a171c24285529f839e058a94ec735253723244575299a3d24a5e8a280e0a52b091c7bc439786ee0e5a949c0bb18654a462a2857a91eb19bc89b88f522a54a3e1d8882390c61fea3fec8230ff94a3608d815ea4f72304456527180a2014c0ec52658b82180a930c1f32385497e0dd88c2a4ab037c34492418fbe23a2917c66f08a548962dd9270a443027c01648f5987e100438488f4a42f02ec07052139866311c3299160a413300c10e8be8a40b3dac2dd8f7ca3db232c34451eb8ce20ad28f1c709187d212642488b8a3bb09a418e51db82121aec16851bd8e6616d439a51b586fa49828c1c04123050b1e1bd82c6a2ff0e648bf42b7840e0ada8d4c20724f5469e1bd9224a3470df490b4205840a478a8d0c39923b9461e1039264a2f7081c92051798f3a47b28b6c5b5230d457e2de9178a23f0dbc8da49198aba495248bc0332425245638991a890430204410491386ea4882488c37d245d24261b791ea920f07fc902490387324822480c39923b523ee3db869891eb15548de48ef8386457a472c7b5234d238e01a916c91bb07fc8d048b7807645ea455c037234508460ff821087130dbc1c442a786ea0a9a206c39d0819228e0f1913c8ae3154c2b843bd87360ef21e1c39b07850b8e1b982e284430804110421f8402087a154c375055110261ce8408842f07fc10b421383fe084a10cc1ff04310b0610282c0857b081415e485986de447a1c2c36f07090e0e1b7838287030dbc1c04479806e0eb21d5c39907550ece1cc83b2873f0e7c23c43bf87360efa1e0c39b078111d61cf847488ef0e7c23b45098aaa1422286c5550a1911162ac84448fc721643f1485790b2215a424c859109120ee42c883a905f216441747df90b21f7a0ddc8b7037503de45b80f68feb22dc3fa4883916e220a425c8b711451f7645b87dc801f212c007480d909620323e9c84b0fa522a645588a8913322ac44c48cb91ca238a440c8e5110121c6472887090572394415481b91ca206a45fc8fb117d1f1e47d87c6913b23ec44e48c99212241a420c9091081209648488249183244c46047d592261f5243ec91310f920fe489883e918f237447748a791ba229a450c8dd1141229647a88a4911723d4445487791ea21da44fc903113d222648188888fff24043ff47bd92021ef2448c90111211dde48a8776918b24643bb48c3922e1dda460c9110eed175e46585d6917f231c2eb48bd9192175a2c4c8c10b1122ee45f8588900322f42c447ff917616223fec8c50b111fee461858883771ffc0dd47f98ffa06ea3f1c80103751f863fd81ba8fab1fe40dd40f78fc603da3e3c7e101ed020e3ea8082801f1f1c00747bd8f7a003a8cac1ff0b6a465218dc37106350c761b8831c8a17155428544cd8aae1332267c557099d13462ab84d08887156422144418ab21102223c559088d101e1ce840688170e742054405873a101223dc39f08f515be2a9856e8adb154c2b6525983ce4962927c379249d456e2ae915aa4530ddc914439783f60e5a919c2072465483e2af920e98bf082462f522b86f248aa8ebc5e923ad47a60f291e8a3631eb48d842718c2609c28efc6bb23bd45c61cc9170a33f0e6c8cf51b78aba46da8aec37d22b90ad61be82b485770df415d44558ac21152140c20905010a1610482848507082414145158aba145220fc3a5083d113e2b0844e889b158422644538ac2114a17ac37b05e90be61bd82f885f70dec17d433786f20cda198c37906610cbe1bc832e846f081c11b4233840e08ca11cc20704710a1e1048286a263023489842cb84160b2a167c20b059d12361d3848c8463081c11843d187460f42273c55f09cd13962af84e489c7157c27142f386f60bca17bc37b05ed44d61bc913485a7082c16942cd84160b32168c20b05a10a26104828887a70e8c1e943cf87460f3a1e5c3a307950f361d183cc89bf157c26f44e18abe13821c8c37707210e4e1bb8392871f0ddc1c745798ab6)) (q (ReplayFast.packedGroup 6 0x20c43ff82bf0dc2198446048e598922c2410692a92622311c95d87b50672194c34c91970f262fa44728c1d0f42077c964930d15492396472820ca6230834988930f06d94c4662492a916120ce49888c1d06ce02ac55292f310aa220c29f907d0a4a30fc390817f25be146c619840125a3198c96853138176111c1f3868aa6230834987c7b903f64822986c0b9261744cc984d2e701bd4c1e38d817705920cda97bc27322954aa610692a9154a4bdc62387b5260e194c95d5307a2c24bf6619845b18554bde95492fca5bf103c0bf851aa5931ed429f92b8a5770db41bb88e5861e2392954c1f9041a02ac1b687b924130c3c8e14b6b8fee243a220c16d0e1e0c7212ac18f2546037a106c441041a1ebc12a92bb0c9e2dac584835906c24b225b5c20d0882193c3d792a918862dac4eb89d325be147c2918c3f0aba1c548df92e124961a5492686070bb61e5c1be837b241235e296fd2a91886078410684410c9e4aec3d7825506724b5c60e835d06a64b265d89081232e1a64147866b05063fe295dc441041a1ebc9548c43254f4b7c61551bf8a3e1b3c3ab420da54e46fc9548c43041a30740f38c490672275c4e992e325ae215429087dd187e15740ba80a9154a37140f480af013e037c89f80b703b14a9e8df92a91886083460e81e718920ce4584852725ad46fe9548c43237e02a498151bf841a0db49548c4301564c0a107c1c1039e0572106cc4925ee46fc5b584410f6e09541ad8bb1041a083c9548c4313ae274c2a5907d0a4230fc0ba91b7254e458c43083b320a610c41da92c8a54f060c08b81211e6d46fe97b92a9188631245848527237e2a9483e92a91886312497b8b0903c21e7c293857108821edc12a92a7176222b48e992bb18664c1c5f480c10cd20a9c147843321014c1e3db8433232d4c1602a8234a5ef4aa462192f726072a9497cc46518554bde22087b72552310c95d92ed9866115c61552bb8cde03248b0842b22a546fe9548c4303ca1e7c19c85270ae222bc45987ef0fb646fc0c752a988824a463da8c029217177c11a48e18a864ab22a3c1ef0a8e15ea451c5dd08991eee33780c90d3644ec954845288832dac19c8c4712161e644518c43088230740f3913310aa1f7495d80a90f7511063dd88a31886242c3bc8799188e2dac19c87b306b60d446248bb1182218c438592f9185617d434388e711c2220c46487350a3e148461f81750a32146c23e8401081e30e461983bb0cc611028bcc1750a351eee4518c4312161de43cc8c4716d60ce458481e122f230743dd92f30e9a215442988b5119630ac2fa84630d164b5c2b986630a4613ac6198c3f1872103c23e8514a2f3228c6218b0903c2242c3cc8c470f6631242938c2b08c615c497b91789147242c3cc8b6b06721ee460e88a3252230ac0548aa503c601a489988550fba038a948c8a3188e30ac23392909147311c5b5890b0f7230743d88c490efa0ce4584836d06ce077c97988550fba4bb40558aa5185601a445152eda5fa2c2460e92f310aa212c615845918661144200840f187e4bae0b58525257f1c24286517986724bc2485cb6b0672311c485917906be153c60e92bf0f56310c0f3913310aa1f7405492bba5da2a928bccb0925d6310c19c92bb183a2dac62381df25d24b5c2918c3f25e6214c46587ab185617d434591bb0cc645e45f45301881e146a97fc75109814bae19c8c4716d6242c58492bb183a4bcc42a87dd03be150c97f92b925d62a9297fc57b03f24bf655292fb88ce30aa95dcb0925f64aea96ec1e125b94aee623833916d6242c1a98c112576310c61585f525fa147c2918c3f0e2a4b84305907ea5fb07843d48169239e15c297dc90b188e4aec62192e988c630aa95dc54303f615ea485cc47067231243ce890b23c6310c95d8c1d03ce44cc42988cb25d24b5c28f8521187e05d4965c0b318921e745d883650c621c84344851b0cc64b2a974d2f9188d4aee5b58c471892242c8f18c4306b62ec431892f9185617d434388e70fba02a455281e525d145e6619840f22a9237e38591790cca09ac46f91d3107e4aec15352f988d24a460548aa4a3c707bc948490b988e31243ce83391612242c8f18c430a4e07842b892d725e2307497bc631254e2ec28f1c90b16d6311c624879d06724bdc5d8836d0c6207ec61585f50d0e2384464857b0a3e14bc8f18734a5ef242c5848b6b188e31243ce833925ee3074979885510a6212c4658c2b0bea46ec3458be90eda198c61991550802103c61f816b0a4a143297bcb6b03f602ac5528c2b00d2470c2be81591dc14bd6473868a921b05648e1490b96122dac6238c49067230ac22c85f508c6119c6198c43154a07e42bd851f0a5e30fc0b5890b0c6202ac5d8490b8e121e7439a890d1216212c465850d0d0a100432f84508ecf05fc390851a8d1b1e2c27246878d1a1d9c34352f383be4bba978c8af1166232446587350eda1a22977c7ab22654bb623492eb98564ba603480e2a5cf1f7442a52e5818e452a971c7ad22654b8632a86d10ead4b768f491cfa39e063a960c45f08d24b7212acc2b04aa4b046218f7125bf118c22b92dd988e30cc96dc64f22c14b6606392b2a5af1eb49699132a5ab05840968310a5a746cc2b852d181761112967c0c9226d4b362e18606a597103c619526da4da1b32964d24b0d31) (ReplayFast.packedGroup 6 0x2ec201827101be495440f87dd11a2239c31c85ad0d154c8e5528b092586307410690430696312419e8c110e2e4d1499a87db11664d7c62187b1264a311c3289322a6bf0834821833d18220d2c62487ad0ae2147c2918189187e3cdc32d817f22b612843af52c3954a08348fa8c4326e207b48f8934d072a3124623877901662ec49af863120862fa48408343182205cc19a827d0cba171c841872d25854dc69b8820d188e4de63db9268a6e719bc98f53719612083455293711762410c1a69372a6ef1e1497b537583820e529b9d32d18914dc6584937317d208348fa8c432586149c624865b26e14b0e9a291e920fa22cc21487db22aa4b0a9b9c20d23ea310c3d493450172037c99e87db0c5222cc8f4932f18924dc63d99320a6df1edc8f352a782d24a9a9b6c16f02e200b29b5c17703b14a9e1a292a6a6d301cc0165367888e0f8c34551ef83ee47ba9b2c52706964122177c2ef059d1fe63ed87f8a6c705cc90f536182de04740d4488581721f7e44287df01bd4d7e3d481e50c624cf29aec0b925534aa4459535b8ef61e0c3ae53598c9e1d729abc26b1fe14d563728796a6a719a422253518e360ccc9a7c6b50f2d4d360f6934b8f6e0e529a4c669054d4d1e42a88b50ae51f163e287faa68b08340f181e5183a4d0e8fa8c42a6831c7c19a533f88fa14643c184e2a67b02e43329254a67705a419e818ea6730d2c3d09132a64b08348fa8c1d0f56077405c8665261a495419e834b0c5230449928c48a66f077499789d5868a275299ac0b901bd4cce27e8578a6631e2c15d532f8a4e1e7c2b8532d8f6649a2995d269265309cc3bc877d066a072497b53279166232c3ed88ad23a602e433291bb1226091c07053258e2e1ec4991c5430eb94c86106851f0a461d7438a8c3ea60705a4953c70b063923863da857a863719c4063869b254e03a2106c31b0152083241ec55f10790836470831b041a4c74621420da606083298fc7b70d350836470831b041a4c763da91e2a5bf44cc39a92dd9192213a96dc87111654b2e08f811900594a9e12d915c841b2a94621820d25963122106c20d183a1eb40f28339254e23843d792daa597083460e87ad03ca0ce496b851f11c20c6c4eb89d30a4230fc0ba80af254e44dc20780d1019a145c958c48500594a9e61980bb26150836470931104194a7644e84d08a8f1ec42a348e1863623848eec54503de13fc2bb48e1863602a45528339188e310c18d92e911c20d7c60e81e706c22ec4977884d107e21543ee92d70a3e0d6460892f301be2fa405b81b1017630cc949867b187e452c38791dca5271c540ba930091c32384054831aa37f4ac434448e19892311c621831b06722a940f288e1183a274428f852125de30fc429817511964b2a470c31b041a0ce44eb89d306b60d445d88c110c621c2c46f8be90cc2147c2908c3f02ea02bc90487790efa146c28c921d090a49748a546618f524a748f4431b86364a4c33092c71885198618d866111c2311c3d792a691c34ba4330c31b0cc24b741b18717183a238462387af16120784106833913ae274c32786970d3217fc92591bf25ad4b7618d88e1188e19841a98c110f5e2ec43278699232e19ac5f4828304d63fe2960c2b3057219d414348e196120784330831b06724b0460e836325ae1c5c28f852311c230fa960d31d1612078418d83390e9a1ecc60e92d70a464b7461f529386364a4c9708c42a5272a9418d9293188e1ebc9608aa506364a4c62387af0c9e458461980bb06364a4c62387af16120774106833901be1f6c42992e324123072949cb090cc2077418d833908d24aec3d4851f0a4630fc38a931f183a0d8c98592df25254c7e58483392576148c61f851f08d24b7498ed20904194c6e2df80390756085c98cc80d10c94bce05c826b01be47cc8e987d6a5bb0c6c38a8b090cc20ce43d98c1d06c6238661592df25e5198647086609873073c0ad48e1a5ba0c6c61c8c430f5e238261cc31b25ba1ebc960831b06ba30743d692dd0ca21ebc58481df06724b8c96b88550a3e148c45a87dd110630fc8b08573186602ec0708c2b07ca30e4223866917d14b1e3d881f9258d4c5e8a082f8a5bb02ac96e52f39866198c3d581df25e6215442988b51106232c2b9868b18720f8c5f493158182111a96ec31b25ba4b863d888e0a5bb0ce46238b0906360d7460e8aa525e6215445a87ab03be310c23489d10ae6147c2918c3f25ba2fa46158c398e2a13a42758c39025e11f48ad851509c607243bd878b0dca1ba49708c5f22954b763d581df2619239629392ba86373124584820d11ca310c18d8bb106da4b7462393118f6e4822978c7210a3948260f99208a5bb4ba419c85270c621e7c0f092f10ae14aee0f0846923d24b7445981b125531f6c06f431b81560c6a8bdc64d0b510296052809900590c6e18d8b0918922394621852703c22a948bd8c1d067230ac23292d6a42313ac1dd86e3024e13428bdcc470a4e1e7c0f083390f6e0d3c60889d522f630aa8dec6530d2d27560b4852703c2473a18dcb0918922394621852703c20c6c974833925ae30724e8c46925ad0c6e18d866181562a9218dc34f18221c2c0b483710a4e1e7c0f08553067227544e891e9115a22bc41f87ef11920c7418d818d0e6a48448de86110d4a03c433088eb0d911b8609682f68cc3))) (q (q (ReplayFast.packedGroup 6 0x50ae2ac80c1037545960789164a82f1a94a0b542986f60df4a13c5e900c208e2a12c595003608e2a11c5b90432463407d54218b9e0ef2a0fc4d3283b015c1e8541b8102184c205541990c60eca901d2030431505e37886c8a82b0de41bd941382121aec169482f905e2312a08c37906fa500241ac6a501e220d4181940f8226499c364540d83420d8aa05c4ab02c5502635882cca80f0cf4609540595fa2bec19f8b0aa8071bc4106540181120a028b2c11322ca23729fdc0f327f54fe601a93f8a4330f642e79218a7ff17741e853fd8d5203d41cf53fb806a16f49fcd203042d4fde10c93f58d924fce4638808906b0afc3f48834a7e31a9436453ef86f60df49f6c05504614fae3328688a7d30dc438588c0a7cf305419f8c08a6171eac55fc1e326152ade55f8ab7190a118455e4ab788d2117455b4abf957e321c22f8c9ea7cb00e41d593e3a63208529f0c209040e0ad29efcad108b632aa9a7c6b9269d4f763858734985700b492e8c2a842300d410853db8f6a4ae29ecc6cf0da248529ebc1f5025e15e43bd84e48df71b6427786faa7ab07e49e9c7b50c754d4e0609352a7a304bc0ae53cf8ef61e2c34a53cd83e60e3a9e5c031049216f49e4c06f2332085a9e3c049278b00cc03793c38f9a0eb29e0c17f0e4214629dfc0c3018a00b29dec17102de4da603b9368a5cf4b9c1c452af83f64aba9ddc79f0a4215c29dcc7ad2769449e3be912705714ede0f2845f0d694ed60f284650ae54ece371812705c54c0e1a6826b26054ec6293818ea75f09247bc53ad8b7e0ec29d5ced7206e09347b353a9820600b29ccc49309cd46be0448209235d32ee9cc8cbaa39f07840b58523239e15ba9d3d3a7275213b464d852119514ea6590852719294e9e27884eb1986148466553a58272139a9d1c6d90dfd040e083810303b14e861bc817303b14e7e0b98334a73b1de438d871f227616a2267c1c90772112426784730a2d4e6e090815c85df44ac177539988c611746444cbb9976115c65253978cf6034c2295395867611061358440a72711a46505391863a4e3c89952e384d60cec387816d25c60c749c7c841109d4e36044938b8c360a129b1c35926c54e260f392e2a52714e49495387959a2b6c65b845b19412b369c38acd08ae2b029c3c46508be3222623c1732455182e3878c468c1318242c5860aa70b02ec0ee845f25524cba991c7a903ca4c8a9c1c0cf045e0ae29c0c11b024600b23fcc7f901bd4dfe01d80b4a6fb11f4271535fa6be05e4165537b8b8e1b4a990c67b26414dc615981cf05f54d7e8d2935f05994d9e3118286a6cb1c2439a535f8d7214629a8c13105e5220644088b2a68b04e42725343825e139299dc12103514cae92e82b8a5f74bec23e87830a314c961d383a50a2d4c8606982b8988f09ac8f98c47063948860958129015e488297dc47d0a2e138c20b9142a5f3455490e8450a51b4a340b18161024644fa946c07500f244fc946802ca5af198c3eb87dd10fa239c9b3529d881e498a92ac79d03ba18c492a487fa53a21fa961c17903b14abe3dc857aa54b13ec27252638ef21df428d91ed8392454a624c30923862ec63bd877d17612dae5b5818e988f21044144c438f724ada3b6c52f0af5198631884690f3e47a433088b30eda47b261fc04122b130ce02080b4985709d48a54c1d9096211a608c1c90a352c2611182b505661e2c58447c5888e11142e787c508152ec611182b91613073c17c4aa58bd201841e848e1869e4caa228c0d32549100e3e0885c841b2c245528bb10806083422892d703de23825d8cc4724c62a94584c0a90419275e1bc935091eb00f4938802c88a3152c106cb09258630745d88c4311ea275c0fc857b0f6231241a587b5188e1df410690490806149461f8c2b08b230cc207845097634be462488f513ae2c249618c1d03be08340558bb1068e4b8c42a87f5255e311c3d7864f0eba4c8438b933b18214be69618c1d11ea2c241069364a5db072407452e9868e234247ac54916124b0c60e81df18924ce442a884b0a3e275c201853f18864abc62392ed019223d2957d2e90805275e4eb92fb154a498c62387af25f24aba980c71526014bee4eb92fb15494bf63288698a5f7100c2a192d693af312455289d725f2310c58492c3183a0d2c9318c470f6a15ec0e092fb0806149461f913725f94bee106904893af4be44eb52c3841a4d0c20192c3041a4dbc9748c46a5874b0c55252f9a5f2100a961c403258607ec96bd2f918854b0e9318c470f6e08341ca5263a5f6100a4e9c1e725ad100e20180a924c62ec44e98b09080608348f79043068e30724e9c9d31891498e055840293a7274c58449d78a7e310a4e9c403041a02ac5d8834d20852346899818f0fea215235ac0bb01bd100e10689d713a64b0c60e8403176237246e29043068e0d2419d8b09189230440b98717243e48ac04488d1050a4c9433887af232e1a6c3cb86b50bb6498a992c403258630745528c47041a2ec4821834716120cec60881730692312490f808911a20a142a38c430f5a4d145f486290856455461993238cc602ec92a4be98cea410a468c61b0ceb42041498f70880702cc584828b258630745529345041a410c1a5833d189230449918be904e63fe490f81c902fe05ec8a58c3f0cbe19c433a867b188e107c61987ab20da) (ReplayFast.packedGroup 6 0x3a347398e651c921a0421c8c86a9770f8c1ec8e2ea867080c2d6943299a352146e74b3f99a22cfa653ccd7194e32f2462c6810aca327a3fbc7f7118952e635186c899a333442918cd6a96f193c1b654b58872525aa59d4911abd52c630d8286a95f0fcc1ec83eb1c8a524468554ad9a9a48f46af54ab83ce1eb41c491b324b12ca65948523194152a62ad855f0aba333c66184eb1935529e2ae856107be10e464154a588ae39d2a51d4a30de61bc470654a39d361be470954678ab6157464d8ca10a4604845944d598b0e160ca33456982a235622b3c5050a06497a21ec55b0abe15442ae85611912328464d8c93087e10f42b485670a0a140c26484c724bd52861269192a8ef157c2ae9476a93f186c32e549d8a024532a4dc6b101fa0b42a14c5bf285152662ad855f191e11746485497809e17541e052678d46499c8b74ca788ae11746534b2d8aba158421c8501165952569238702a927069c3ac54918abe1584a39548f886612e2a46d17710c138f671e8864a91715742b09489812a189420f54878d620b4223cc01b016902fe8b1886108f102f605e80bf0f794b7696e8730a90b157c2ae9474a907157c2ae856107960f342ca801b083d342601c8d08a90308fc9e35267a4ce1b2a9a4c0c1269151fea3a84bea8fb193c34a4b318abe157429085271661227e44f885ca8f74ad4345547989de13c461b547781fe1232a3ac3a723bd51ce02b83cca5bf1e8438492dea8e3183c6bcc5b71af151be1038260a3231ebc8c845f9861a0be2201c4030bf1087e027821ea8db177ca23546b91221f92a34c7eb021d519e1cf800b0785519637884f2a8c71c5428a5457850a165411a544f82ae05140ec544785ca08daa1ec2e5059d50ee71e889aa74b1bb49d2542980720862a0fd2a107655066405886327c700e42df83b299ff057412e815e900b36d46a888050b7e33fa402cd51100a36d21c2c7a7070a23fc37f48058b7e00e4402837b06ee085c11d831091a3077c46847f1831e1c0c47c87f0a29b03d4354847a9cfb201410c4e778c2218e2738c33f174d39863d386ff071223fe42b88fe9caf1e9c1c44e538c520a7a08ac11522c621841d94e438b7600dc72188650765390e0788e3d8fd6044a712c50108f5387e2ee941e9c33203c10f4dbb8c2218d267fccff19f300e467c4cff99fe00026bcc3b322fa18d268dd2a1073d3426402821499ff08f46d54cf9900a085a672c3f3120121a637986c8900b506440540018002369ca218d788bf7084c07dd18d0c6900066a88ce50b6607fc00088690bf610942178cff0736173c67c82151006201c40288d50f8234246818e611cee183c07d87ff0e521aa473e849d1ce13426a2b886899ff21a421284310bf600046a88ce50b6635e4a148e571c8638f4340860f0c6a236c4068215047609349f78cfe99f333946a88d790476093467c4d038b9e1a041ef85f88bf717ec4344ced80da233c2fc45fb875217ec6a848699b6a21a40008d5119ca16cc676824d27c6394a676c8690002354467285b31af233b410a823b19f34fbc6774ced9aa233942d98d792852202c43183b107b236ea434c0011af236d443493ef0476354467285b31af250a46dd83d907624c6446e4869800236d46bc828b284a354467285b32852513c1d8885b10ce21a467f8ced051e346c2158d031a1202043098439081121a6432880d00023544672824d11b900066a88039000236d46a880390bf735e4218842528765172000cd51006200e467285b31af217ec000886f101a084c11d93ef086233e2000cd7919ca3544018943d00720004a1484311c3210ac70f94631c4917ee6bc8ce51aa200c4a1e80390b6650a443493ef288e08ec10988050f8251746dd8db50bf60f7c6e248699aa200c401c8ce51af250a467c8cff1a3645342128d0910d2340aa31c3df08720f02729cd510062394c1d84ce599ca37728a6c3e707be3422434c439000e21a48a645fb8b5a17ec6d586f90de637442548de8a8c3173c2fc545f90d21022729cce51af250a41f983db1ca551766da94578862378a8ccd1990421514e079811299cb0dec6bc837d22a2096c0e881c304b2056c1bd8d7906fa454412d8cef19ca35442de837b1af20df48a8823b0062085c6a8803128ae35e41bd837d0bbe08e40239151047650a440587d128a636d2a2dc25b02c551663949422a8af35e41bd837d0956070c8a8825b04b207440b14e5d83a2070c0b14ce586f635e41be915104b207440e1825b28163392725c72f284533966da8d7906f60df48a8825b19de35e4a148ce507b60fc472584ad1cb933966a885bf06f635e41be915104b633942ef8239008e08eca1b4ce5807200cc6725455895a058a3e6c03307621f34036545380de0f6c6dd47fd8c261ff413854518fa6464aa27c3d907e633faa12c37906f60df414194250501486601c9219042d5136379820ca89700d412493c8a8931674369544784ae4fbaa22c04b286f50dc1d85219900a1f0490c544386f20dec1be9441859a0b2c2cb801d047150fe0448288a87b50a41bd837d0b9a173c11c805519fd50ee3c483790f260dec1be828b28761654313823900360a02a1dc37906fa0a2c14782831b2950e63128095051150de43294358fa601baa19c6110ffd50c63098408a82f16bca0b542fa33201baa16d1990429)) (q (ReplayFast.packedGroup 6 0x31de63b845b18e1315662a845b18a10e061c091d512253c060f580c503b13bfe77f8f011e320f9c7864f019dfe3c1c78083df1e093bfe77f8f1921ae3c3277fcf071dfd435e78c83f921ad3c3678690e09e330fb478c50dd81e210ea78cc3f307b643ca786c3f907c24372783cf0d1e320f647834f0d87d60f547864cef800208fc67751cfa69e0b428b3c561019207626bbc5230add22962768d76912b229444a511f8cc602ec42a88530fba220c465931301c13a761ae91ee9d2719cc2d44e878a5e103c94e857b037a070428d878522a539f605c8469255247a273cc1e10f5a4ba2735c7ad223d389605d84610cc6111a708c1fb0f7215e2703c0391cf9369604482869b1b1df43c287569b1707c448c93690aba4b0a1c9c1ed0725361e3c8877f0d3135fe0b58d7c831b07840c64d7d83c2063a6bbc7a52745356645c88572361346e01a92669a0739bca458da499231a9415f4c878ab6157464b8b230a4e327248bc3d9250510f63a8836c821f10f424e923d085e043c21287910efe157c2b085ed08621a4c48b8e791d0e39ac74e8681087213146564917922e1e443bf85ed0d260f8c1dc855f0ac2321c262850119025264731491787c6157c2ae8917098a323248bc7910efe17b4349855b0aba3a3473986810aca3332087c10f087a10bc74984251cd212747418501247a0ee421294a71cd11c360798e24887b043c91e839b29ae17b4a5d8db90b621c3469694c90942324421e8d6d1d323a0c6fd81ff00721aa4947860d0c1e52fc734443d992217b43868d2d0942043c91e94bb299236e4696923d29760e6c21e814d1a06355c6b48917098a1aa407a8d1a9a0716c401c83b110b6219444887d32942343c6798cbb898a4ff248bc91719d1324e0d08089052e30ca648c5ed0e1a34b4250810f247a52eca648db9009a44bc172843d8b6252ec6488d6d1d32383401c824b1cea10f41d74c918f221dfc2ad855f0ac217b43498c910df2324c6508cbb098a39ca648c7910efe17b4349855f1c12384470384c50d023242386c10f0e1a3564086804d03a607146814d59a47a043c6dc94bb0b622efc0758a1f19b9340ea70815e99bb03cc0788df8943f157c2ae87c18d5e1232386c10d021e539237bc6b10da510ee01a9167042d043e08784a91b71043e21d81511a5a043c91e44f78ffe1834a5f410f806e0f642d883b110ca1f4c6aa8159299e043a23bc7a5239d10ee21d8dad0496355221dd23d07b216c421d8d2d006e0ec4432880d042e355221ec85d0f82340a21dc3d90b6210ec1d588650fa6053c6748033232510ee1ec85b100720ec443287d3029e043e8c98cf0809b10ec087804d2996362a21dc04d1b16043c6968d4d0b6648f46c981511afe092c379921909563602087c43b1b22043c2198d8c887710ec6c4923d087a36041ec94ef0b620ec442d804d1b16043c6c684a51b261a8c23b8d850736535c30787ff03fe353223bd23d0736535ca4584271aee50cc6c8410f887a10ec086851f097e48f421e8d8107b253bc2d883b110b62244433843b1b1253cc23b8d850a0211ec2c3810f080911de21e8d8129de48f41ec85b10762217c46a842b297e361c6c8860d0b1a167434086330e4a1b4a21ec43b1b1201346c584a31b1a48f46c383df29da15742b084390a02320a21dc04d1b1648f42488d810b620f642488d8129e62efa026c04d087a3602087c4391b0d013691e83e309d2535c2d894ef009a34b46a681ff021e362424d84a11b1a53aca33410f873613141d8885b0f7e22446ac83c30ffe012c35186a919d6364ca668d7c809b53bc2d8923d07c633741cd94d70ab6157c2a885610762216c43288610f7e22443f588c7114253c46c694f323be3624262839f08ee287c6408c8f07861a9c38680bd009a0f8c08784f70dee05ac0f081bb0faa230c456843b0ae1477e2af855d074e477c24c94e8a9e7157c2ae80f301e23624a3a8d7ca9e353bc91e83e30b620ec443287eb10b61efca6b855b0abe1574a788c8d191e0f0c291800b021d53c691e83e30b62157c2ae84c51b120e9c8ef926b1af92cce2928b32a9df00e46a654e99afa505c6c9443da9d210f4a76c4251b0953a691e83e309d2157c25794eb1926125c2628d88887b48f41f18cdd1b1a10f4a748d92887b0f8c378843ca9d310946c2855f0aba10bc6c6849d29d2362293bc0f10d4a49dca0b54eb9b261bc46c554e18efe071402a825705ca511c1888597059a0e54172879503ae5382a74c4c50a023232a56c55f0ac252b291ec55f0ac236fc91e8d7aa9cf0434a72c1d3038a0572a71c3590eb5538618f82b6a9bf157c2b0923d1b7d537600e82cea9af173c2e694d6a9b7054469653f3a7e6085aa6cc0350225535e6df855f0ac20f2aa6ac55f0ac2380c91e8d7ea9a7095c91954c9a9923552a68c08905095326a6484331bb5532669694d1299210ac6e154d18942373aa67c24d19e1532628094c91bc216cc2ad855f0aba1584a658c97191a320ca67923d079a524402394d11c5e39d4689845f049a1f32a68c5651c4e361c6858241278d533e28094a7098a159472254a79cea529c72754cd83a61e34897814d05f1532e2568d2ca99312d469654c78fa621ba9e4c0492791531628094a6a987131466154c180720ec2a5fc55d0ac2022c20f54bd83ae07140744c878ac2) (q (ReplayFast.packedGroup 6 0x558e30f828895972b2c78a90df07b643ba5f8c5c32aa12f6e2e2955094bb17841e5476597b61d92517c1bf2ac5288e517959f17e213b45114a2f945e29725f8c4f12b3d292627884ed17e128be52484eb145d567e52184ef144d303e07e8c0e98df13c42768c6eab3b1704aa84c0f981e4efaac7c6d11b192ffe36c8bfea1f316dc3e64c0f8b460b3a583cb07067a303a872c7930f0a1e443be958e9e4317c479090f907b64392acdc7930f225666043808503b1565e02180b4a9e31e4c3c882ad055e53c28c0c7930f225604aa1918094ef29ec22b8a76ab2b041419082caab27016c1e74f9f8db20eec7cf84d0ab23187c1424b93973213ac5c954f3a93253caac7d2310471563616882faa5db06f4976558b8972130435786d2ab1300ac01493072495561e09c89a505f556160e48336ab0714cc28a54e98c9e53a26bbc12505f51c3e2a9870f1aed560630f8282aaff006c06792c0aafb1e143be875908661d6a9b8c209040e082c9b8557b932e26542d4488188ae0eec2b98881262955e62329544aaef19b4337878b0e0a04bc27d8bdb09ca492cabac01f079d21fe060845710fd55ce103825eaae3079422f8572aadf10cc34b556d8b2e167433e556b8a9e193c6c6556995e20cf45d2556782f60a12ab2c6cf299f1e143be94ce85c30b843f05563839e03a2a67c64f299d2a3ea988a8eaac311fc271555f837a0e52aaec12509cd556e3278756aab3120c2078514aaaf185432e42f5840e082c17a55558c3e5342aa9c5d90c0555462ec86009d2719dc749470589f61c12aa7c45b10fd31265ed85a8826f138c26f8137079d2f6e1d383a309bd269610583a70d7616a2477c3091892088c47749a3934626942d44bd7aa9e2f6c2758bd6aa9f13c42778bd4aa9b17c42fb8b50aa971aec25e55498412081ca534765a2861392382c47f241d1c0638287650e01551e06a81d894d3078453452a5825e4a92aa2ca8708ae2a12aa1c08d05095506060887f824e0eec371887ea50f03cc21d4af586962bd28bcd305250d14f629e9178aa7f0c7c141553d8f4a15caa9dc64b0d2d54e609c82faa9db53b496055378f4a2e6aa9ac057089d54ce297857490ff21fc22355318a4e0d2ca72552f838e0bea969c7ad25a62162a96c7a90ae53e7e0da84469f0f3acc7c383f31f3d53c6a7881d8a8c300e41d948cf8096233ca30552b8f261e443c582fb06560762341c7a90d0615ca438c10503b10ffe43883feaa5304e417c552788c62a2aa92c039042d386670c8802aa472a8c22d8c30aa431e143be83590eb93b2e01880391d95087e2ea821e906f20dc9d950b3834e3632777d0b11dde0f6c85954ff820a53faa8fc1df069624225b5c16b16d64d923fbc5530fee4e6aa8ec4f91c210b8641c82e0aa370f3c06782b2aa3329f453b951788ba29eaa8ac05d046d53ee04394fa8897112c21a5513a3b60beaa88c17102f60daaa87c6db0f4a532aa86c17f066d542e0308234a9eb0174a7a54ed819653b2a84c77d2411541e47f8702aa0b069c05a54f1839253c4159550382fe05d41b5550180be13641e854ff86420b42a74c7850efa53a2a7ec05500a60bea23cc01108f153ee0ca80b4a9f3097430454f7861e182240ac81510da467aa7ac2eb046d53ce0ac814109c953860f394e0a5b713e41e548fda5b615ca438c87111f953c61928091258153be1928286a9db022415954eb87761342a74c5430ead539692c91b310b153863d6934710b1233e467806ca4f707dc8e1470f8e1e49eaa6ec0230169533e2a48756a99b02a41b654cb89e25256a4a8572a993088c2fc54c180ae488a923d2470ae552fe0b98332a94f031c15946839166232c3415433a8662d42a50c0c703d603a2038c03310ca1f4c038549980ae0f3aa33c8310581100e20183b096fb2df41a68ae4a2ff183c8bf543396a617c45a4542b81e232429f2c2e529ba511a9d8c01b05094ebe0b7810aa23f119c88f45fb8b7217ea3fec39d0ff930ae9f08c2aa73b1e149ce52d788b24b5a163c5a3058d45fe2db917e90d316bc434438183c60e029d1c5bf27c9459601a916485df0174177532388c24c8a9cdc1e12761237e1a188dea61b078c9864d7783c235da73ec1e51cf935fe2918d7ea71b00d410b49178b62245a8c8c37923214d161ba942aa24f033c89348e5869a2392962c459258927460f289d0a3730dd48dc53398b7e53028eac25b23a93c1e3db91c2826b04d478345f9825a17e2997c4fd27ad4c4e0ef9338988707ec621530183c24cba974c5392601238e0ff88e290b31eb442c522f85364e326c7c0c9245d01360268d8e92c34ba498989ff067a2582989c33f06962512974c9e914320d144a352c386ca4aa61b6928f82e60cda672c5b119c9381e2df8e06a50716ec1f883b0a4cf4b0414052198826033422751df8dda4d128eac5c324992b262ec85db0f2d0b8636d82e0958f0224042914a95772b1c64b8abb08be320a55bcac9156d43ce88091190a02445286cc1750a312b1e563846508b632c2563cad508ae2b1a781c1e927351af63c587850d7a492a65ac5990b22180256cc05f07992b2e56583ed07c24362565cf0907aa3c0a564cacb1592116c2338cb495932b2c564845915b1435e30e841e95971194231845715953c662f083ce9e1b016c0ec4f0784520be2782c24f275d) (ReplayFast.packedGroup 6 0x591612f85df0c01590eaf185dd0c0155d62cd9574ac832ea4a75cc15069230b24cbc6d909de53aa4cac995132e00b2b1fc5972b2558f62c585950cb958ee172810aac7301f4028805708a558de230930a9fd740dc7f58f669ce30f4402d9152974b2e947388bb2ac6b015c03e55f3860a57caa83d507071158ce1b0865b0ebd58c60ee834d16d558be1ae932cac5b1e143bc8694a8f71e8c231947aaa2704e48ef916b25f6544aa8ec5412a394d1e3d381e7236213c49a353918f0a1de434c42a7825a0bea0d5c33b04d61eac33281ab054e06b40d89390835720a48e98841109a0c740d592eeac574d249a98883105958a62fe85ff0e21589e0878de0822f03cc9fc4111822e001408856258bba1812b11cf0703824572851c0f301e2428a62ecb7115ce0cf45b94b1196223172af8cca318e20d2c59246878bea1a1aaf2d13f1b15346e2de8d1a85df040417752e383ce4b8a7d5c5bf1f55558631495e491fb1e9447e55298dca558298ac66926294a0e01992828a7b1c5429e47058dca1c12a85c6ed2a514bee2f4950a988f0d6462345678aaa159a3f4c0f30fd1314e99292fa989740dc81483d920552e4e7e7823d1ef12dbe5b78c5306060c146254b9197222e4a629cc5305fe31ca64cc68f2be12c9e2f985f7193e32642918b269fd709047df4f579fd6092c1228f569fd73e9c11e8feaac431e942b7561f8c6645f41d548d38c662224469561dab861bd437c909cac3709047e856198bb21714302561784a6206640c8850ab0f561c8b54f1980ae3c62b0ac14103b1584e7b88ef320a558467ba908f04823f2a810d0952132423481092771e79583e02a960aab9b024c2888180a4db16ec01b926cab7f3fa4825559f9ee241fc1208fc69fd33da41208fc098b30bfc1828c589f43178c11948e991d257325b7cb7317120c045b74f1b9fd23e8478d50bbab3e42ea474c8e92b7d58365b98b49068e2b9aa18d43125dd2b960f381e115c9572681b902907e63b5aa18c8e92b914c660409430a4db49b41d84fad84120a7a7c1d13f24a13d662dd8fac976f0c141818bb69ea3092475e4ef3a8524c6499c4ec1885e1d5a755c5bd213d3a967a88ebf1d723a941228eaa9d7f3afc125823d1d813afe75f8ef29ea33d44127824304923d627a8cfd51ea2091c7c14fd5849a08fc7ea4fab8b6e16c47d550e78b6616e42df90e6ac17178c11a4ebf84823afab04c0332449481690285bd0b7e417ab03c6a50d95580e7fd828f21214a5694a8ee92c063aa294ad607252a3d3ab03c24d047e3f3ab02cee904963aa2b01c24d04823af2b00c6a30d9521ce4398408abff3bac754828f1d89578eaf190532bfe3b6aaf1d5e32bfe0f5476e55e3abc63b82affc3e107da4142afed5f7159557ee7728fcb2bf308fc7ba55f7abee0fdc1f48edaabef3b841f89052abd757ac83d55f5a1020a3c7fc55f38be656e2af8c5d924c957be7ff904b051a3de2af6d05b1c0e3de2ae7d5cf1dc241fc1f99052ab9f573c1f583f91db5573e77483ed20b5564651792ed01d2459cac950cb867a573a85ecf151f3608fc7f34b9397122e142768b8097232e4c27784f117213bf685e8efd1dea0fac77c50bda17a0fe41f990b8a17b42f41f690ca855b0ab4ac855eb9dca0fb482b519b8062466c10b407180e22402ad8c20b2b6157a602580491fc53f1602580491f89579e2dc8216a84700d4a1155e58b6e43aa763cec7051e3aaaaf1c3db20c15786814902b07b63b5aaefd05d20d20f6c77555ddabba577c83383d720b5577e1f183ef20a15776831905707b2423aaead1212ba9576e77483f120b557667bc8fff051e426aaebcff3051e3daaae8cf6d051e3fd262dd5d1162e2f041a08c5aab8f575cae3905b07aa419aaebd05320c20f6483f5121a24240041468f7aabab3fc4826828f1ed1574e41f9394aba357441a3833d17795746579833b161d573e0b488d0ab731e9cadc8388a8f754b42f8947aab9b1eac1c455cba0ae4e8c7ba55c98f561a22ae3c3df07d6414295ad2b50d0d57169a391b0ab8740cc84786f3212546fe3d491beab83079c3d6857323664e220c5c7f5031556fe3d58684aacf1eac34288e925dd31ae92795672455133636c84cc962331ac19f834b162131ae635833d167956f608484bc90934c0442492a695a72b0c56983bb159d491e2e386f698931c1427d8c48914b1e942769247114956deadb8a9cab77117c63655b991fe1c02adbc457153556d6027822097df117c5f748fd8f4e23f2ad9c1e70ae5195e32b85a8ab6321c4016527984ce098403a82389fc31e4c3c88fe124f208e2a4ac7a50db213b4a4a55af86ce0a7a54bca99041a0c0454b4cb788b632da553c1e50f4a1194a654a67954e0d2c533559d8d1e5672a16d42d00dd56b622b8aceab5714cc24684bc955b315455655a998ee2ad275aceb507c23e4287ac29f072a02240de90f4ab4f17fc326869691fb1e6c63d48718f261e44080887087fb23f41fe467d8b36168433e4c5d963231741a28c7aab4b17841e94c1b8192113a583cb071835568e2df87ccaac7031403150f58f0a0a5c19995629fc301748724f1d809601247f04f09ab463c741fc83df1e113c7678e83e121e9568e78a90ef07ce442aad0cc2d184e1484612559fab3e0fbc1fd8ef4ab3f42f41f88efca177434485d83f31df5))))) (q (q (q (ReplayFast.packedGroup 6 0xfd42ac855308d6223445082bc81ef16bc1f580f6810737ac31684050b5e38dc1f580831d2e0eac42d87bf11221f6423a8e591d16134c0db848f036510163168db7085610cc6e083eb0ab2154c6f585af07562174444846b0cfe2184453885b10ce000c2aa84f3080a103430686850cba368439285288fb30f7ca1047c78aaa155c2a984d328e6103c3b7c4ff197d1a162ac85551b4a53443b39155190518b62188de48baf1efc448942108ea391a27ac88b10d513ce2d7829b09e60ec442d8867081a365a279c0391aa511b644c88f0881b15642aa80810c261032209c60f2d1e21ec31944078922391a1dfc5590aa65a3c235831d911221d2171d42110d6222c2ac855308d50af62ab855328c906e6224959280070ed40018db6801f15642a9868108d622344538d42800737ac001800e81ef226c07b41b3886a103c0d940f78ab2154c340846a8007104c2d585590aaa154c1d5885b10ba1efc4338889284211ac07b8407080a000c2c38d53263617cc91241b78aaa155c64640f79b7a16ac20980831b82374c0db81b901ee359a0dcc0391aba37320dbc5550aae134c0d9840f191906ce2ac8557190103de23a889710c20eaa041c5570aa61bc41d5889f09e5003e6f584130d0a377c2e08ce710b61f64433800f1a3a5a3c2148d04801f2174444885b10ce15642a98de52d1e11b4235800f08523582007c00f00ce4c6a007c03310ca20348ca851f10c222843f585ab0ee606cc0d787690aae154c00788e3289618c4936811109ea1fc2007c55710b61efc2ac83bf01ae219cb47803310ca20343e9800f279601bc11d823f01061a946958d2528520a2c0d1808b01123672041c8430aae1efc2ac83bf101a46540ff8831073216ac3ba87730ede06cc0db808328520a3c316831d0ffe0af42eb883b05c5020e2ab87bf0ab20efc40688672d1e16ac6ae8399285207fc3ba8773036606dc0dc828f0c5a020c3ff87bd01ee22f2007c0d70aae1efc2ac83bf03fe16ac0198d5d101a1f4c1cc87750ee606cc0db93cb00de08ec11f88bf28520a2c31687ff0d4a1f1c007807f0346349669c8d331a5e475c69241a3834630ca695c865101a0a3ca1442bd8d4a0af2673c5ab120234746738039075d1f6643088a71bca350c6ec46859bd6104c2d5868510b60eaa342c89108ea1a142d587d9029e0eac43088a71142155c2a984f51a863a4424d8e808fb3354c34296852ce600e499c8865101a465443088a70fd601942aa81b3035e06e42a980db0fb21fbc6a386311a5614a40c781109a8f4ce4432880d11c634aa342cd472d0a59cc0328775035e06e43b4868511ce1f7406d4d479a8e35ba6aec3b1254211d62aa85570d4611d26a3c5c11ae1226eb3483aa8827162c2098d5d07da0fac1f483d51a323a5472a941d09a63a242ab86a30aaa11d444d87eb029e351c01b94529abb104c2c58e3507be0fe41fa8e1b19f65a6471648958aaa155c3518d43112a11d26a1c5550aa65a72686c08b00593386044802c8827104c6db4cdf915214a2209c5ab07da0fa41ea969719c234447268d6b298200e4b4a8e810766015c2c9859110b62194433880d2d1e46547338e170892337c6a1803d01fe104c0164cdf99be164c2c8855111c60a2c01d808b116e4ea2670c5550aa6357467380392d2a343424a8ce122e22184453848f2d3a3452b4ac5550aae5a526aed69b2d3e3572b4ac6a32d2a240ab4fc0390aaa154c481885b10c2219c453968f1c7e10a4728969d8e5214a2b4dc58b2d3313eca0e56978b8216ac2c585550aae39646b88d1d1d2e507401c84d31d161a8c1d99695a54211d2b49c0852d23022c8a9568f8ab215543078404ad1b01b43e9888ea84315642ab9420ad17092c9c6568981fe00b2b43c7b50ae95a162ac8553267259a423656738ab2154cb3956338d520afa969c54f2c65102e039922685c3183c20540ef83ce4b4a076c0ef01da03c4170517b8c8245eab40c0612d015a0e0fa8576a24b449411c566b8f6e19c4b35869aad0317a41e7567f8dd213929b3c32726cd59d6338915d2cea0ad2b3ec5950b1a181ab3dd34f0599307660e92a6a7ef16f49fb566b8f6e48248fa92af0ce21edc34c875522760e5c2ad83772cd6181c98e865315920c9c1b55679993a0eec65946b38d6e1acc3cb56778dca1e5c35b84e6aceb032c1435673a67259a4235567181e2480ab37d2230bba564c030915cacdb177c11b566bacce0ad2b34c88b10bd1aae35686ab0f2d599e12c924caccb07741a6818eaab31c64aac56638e2e0cdab30c1e3069244ca706c1e3067644ca40ec0c11039382e7068e0b03b1597e334821d122557162e086008caf1eac0f384632b8919163228656abb715042ba51bb8f6a1a6a8dcc5f30f4602e48dd882723711dc63b8868a9fd73fac772908f07e6415a7f5d5db07f60fbc76d4b939fd609165c9824b048a3d3ab2ec1592bb9596e2f28796acb32b24300565787b6417ab2acaa5057219ec52e411f823e04641be925d03b205c496556539dfe25cab28d3e1005a497402a82b8ac9f17c45b45523840e0aea54ed5232c9e2a6c22c8a9cac9f119c2308c20aa47548c6145331a6620bea3e0c4c10f8212e2b26c1e32265447e0f187ab223e44ca417c55906ea19a441782a8ac9704b40ad564983c656e2b23c3a50742167c2c8865d0869) (ReplayFast.packedGroup 6 0x1f668e187b70c111dd62af856100b51dce21886988edf10e41ee84c519011da643993388e3316f49f996008aab1e443bf869a88f71a8c23d452f9c3208520d9c37d0cf21e5a0d7d24b0d35000e00184ff0365016e2ee83ca8007000c02d84af0e31016e0d785590aaa016c2978c828e335a0c0d9452f836607d40d9852f0aed003e0be800e891300ec68641b38aae154c2ac81af195632140d984fb00b506ce2a981af0ab206cc51c8a370aae32ac2aa8cb1000612a4257847d076e122462986e9038e4df22ebc35b2695016e0d7888d00b653042eb4405825e0af60f4815c8367000c2e185cb0b1606bc2ac8553190a0af4a4c81b2835f10140d78533253906be0d7847589fe1f620d7c5530aaa10140d78c9708ea222c5268a4f0aae32fc17e877d0ef6000c0979343241e0f141e384a1093a1204624815f02c2016cb3e81c100f2454c20e802c8aeb07dc1c741af835e21a229ac5c30c0106be29a84050eea15540d785570f6a1ee438c8c79198215d464685f111d11c6627e87d88aeb000c35f8773035e1da434085748a6b101438c877b000614d427e96830932483a38cc5550aae330a29ac5550aa6333a294c53f03f307e42bb4405880a1c1429a44058a5214cc2024529880a14d460180030aaa15442a98a4f149a126425784a510d60f1464b805b11163a4c2d485290f061e3c44c96588a53138c0e781d122a618843cb44058a6a300c2aa85530a52293c52684050e320f1464b8705112a1dbc445c0030b96222a44ac4fb0a691c6629a8705180614d429485550aa61c642028a4d149e000c7498453039e10442d486e9273259fa38cc0030aaa154c2e585c3057a325a202cc030aa615542948a4d149e14d40018895080a1c6422686af1d25101629a8705180614a444a85530aaa29345278e930809225600185cb112910162a985291806155429a8c97078a2934527800322a6032456a8467199a10142d488998c7e4582294c535081e11f429448958b8e10d2445c5c300b514d64458c030aa6155c5208a430aaa32fc00185352ab2103c294849d086a171c74991ed112914d62aa85530aae32fc20785550aa6155c65f80030a5214d4249849d0bba016c6474895882616a420d851a9117300c2ab85530aaa14cc65f47f1881e10d23e3c17f0e420cca37ec5dd283910162e385c30d2506ce20281b31c6915d61c4852d91fe1bf2202c3eb07f233ea15ec40507d60f7c70d405b80b638b41fa8e3480b70fac1f48e9480070af43f880032a660af43f8800300b61dec296937d037e15da02dc2bd00061fc42ac855700b614b42ba85770f6a07e46568ac508ce320202dc0031d0e1fc2007c1790059000e3f882bd000615642ab855300b632ac51b8a39001e14cc23e86e90913104c24485a9082a1452007c2bd0aa6156402d800f0aae4d0c655448989121f1a007c5530ab2016c6428a370aae32ac15e800f111622543e3c6e5026d003e3f882bd001e1ba42ee8e950f8e0fdc68c803f0a664df40e38c52912b154c2ac805b147228dc2ab8cab0fe2000c20985a91116224e20a9582911711f43f8405b8fe2222c23e805a8baf175c71683d51c99175e1ee83e91c3511ae337955080b71fc415e85570aa6323c20785d700b61f1c2ee941d1119016e2ab8553191e1fc420785d7057a003c001846b1d2a177402d45d78aae154c2eb446b8fe2103c2ab8553191e222c1fb846b092e14d2235c7f1081e155c2a98a411116003c001889300b70f4402d846a91270e9c33b85dd0792454c68c80cd007e4ac2445c7f1081e222a446c88d1c5a0fb4688488d87ee0fa467d446b88d6454a445c7f10a6614a2435c4e109be073c3c584528fe31fc4434c5550aa630f2421c1f527a520ee3d895da8fe30af43ecc53f2d051f1e15e800f1d2a0fa471a476f882216a238cc44d089e1e2c0e784e68d0b072428e462d83e256422ebc44d183619bc5688467198d14d6226844f0f0a3042294c5150a2e1e148f644f382fe4bc2241c53528c50af627d82bc88eb15542ab855309f632fa15ec5570aa613fc15e8559195645545fb8555197e003c0018c8f08d6454c22680c9019a034456883d108ce16542ee8cc70a661d9c9318c6905121a4c6d1865304d62f52235c5570aa629042ac8cab0aaa32fc52187851d26120cac144138e321c742d4440d8cde454a203c5bd0e5a580215ec5590aae101c15e840f0aa613fc6554407857a13f42a9840f0ab230ba15ec4fb0579101672a83d51c690efe064845285c71ed495642bd8aae15542a9876e836f554430085dd08a506ce1f68d1881ef176c37285a881071ebc34c400f801e37ac04180f71b6d003e00784a30365003e0d9800f01061a046f585590aa606dc2488e850d4611d44498891111223ac235886907f2383c0ac8d14836f37ac2d780830d021ca46a188a71152235c47886330b0e1b2a007c1b7036637ac04180f70d0216bc71988950e5238a42098e21001e0fe43e38cfa801f37ac0078082836f37ac04180f70d0215642a982bd05c606dc70d42e3857a06cc04186811bd615642a984910bae221c23542bd857a06cc6f5808301ee0f7c70d8e51112a101a15ec1b31bd6020c07b82bd07be128c70d42bd9bd6020c07b8681077e0af4041868105c506dea1081b710d50af670d84211c7d06de445846a836737ac04186811ba6)) (q (ReplayFast.packedGroup 6 0x49ec0fb837d005616640c081d9241253d221fca0d0d6a10cc0fd89490fda284435a8f59140e063c501816b0a460784314855907420e8c1d38457142e15b445688b31172232c477864f142a198c3d486830a7225648718e3121b6141c21f83bb11821f8c50486d52ab9256629183a307e60f6403d8f0a91df148c1d290fe8fdb4b1c0c746b587420e942a484348a7328544b885f50d1507ee054818f83f6063c2a5894084ab0bb411b418f937207ec12a89251eb2063c05d89c0831f14e447089250a3e063c2d1802b05a226c42d3c1f3061604b470b82f6831f3d642d388e1031e05a44da45a787460e9c2a985570ab228e451984fd21cd063e16a88e103ba3d64010859912b222e40c78125024e1ad42d3823711dd1ad635a89c115a2272a0c7c3730faa1fb44da818f13b525661b981dd0fc6049409389c307460e9c27d84e091df00842c885990032262403e860725291ad6093812513860e8c1d384fd09c1169e1d183a7149648243bd84e68a73060c0138019016909564dc81fb12b224942a181830b4e3d643d992690a3e0ce41a982550a724aec5298a3d276e4a8c6bf425583ba28e44fc8a59017611840b482548d0b1ecc93045a7804e167c2d38f07072207041a982872565169e3d985a30056009c2cf85a711de0b3c52782870d6a4acc3aa93748b4f1ecc013859f074a0e9c2d3839506a61d0c14391b90d0a4aca2d3c67106fa07040e291ed22ba1e5c17685a692b358bc4dc494f86a64cb23f9c63127b907ee49289b903f647c44a7830f0fe5253e3f98e9706fa168c01080270b3e16644a786710f6e175c89a82870e4659d48a5823705da4a124a7c0b32c8d1fce0f6838f0b4616441d083a70da6068425f47ef83da0d7c91446b5a4ea0964b3a41fb9372009c00c80b50fde07ec4a783a1074a1ad43f988af0cb610d2457ca5514c11fce4dc8027003202d40fd8f5912b241f235acf5912b223844aa86b48fdf47e414b920a8d6b077435a818f13f24e144f746b583ba1fcc3f787db115e4c0435a8a3883f7009c00c80b5129e257447085a3005600842c8859f074216641d191f52cd60a5c1ae807d0c0a482c0c0872303f626044ba897d1311257698788e11eb225644e5895d130a58bc5004985a60222bc3f789d5273635fc4fa495d9eb225644ae89850a46276c8ad89c6930b26144eac33919f526160b481dd1afa1fbc45785710f3248224aec9d5260125661d083a5086a194c4ac8a5908c228e24acc45f08d228f24a7cf59129e009c00c80b507420e9421a86290ca64abc4ae932312b125f64be85251e4226120fdc0210b22166400c855b072e07ec3dc807d0c0a4a5411b94f52369482e1d283a7264a14540e48785229547e61d283a7264a14540de8779072929562918a54a3db009c2cf87850e2e0a1c8a551b980560084013859f0b3259d41438181046e4acc0e081d7039e470c8dac2ed2369456e1d283a728c527d64fa81672649293e3d983532abe48aa4aac9550a4a149c527495592b214844aa50e7825e138250bc4f1142d3eae278947a941b2834241c3a5074e120a7c5c53b1d2d3d6633d83a3074a034c22a4e0d8f5a4ee48d98e0c9ea319bc2264e9782ea4c923b0c0d30ec13a56a4391db020a456a748d13926413a2e0f493a09d130d2ca024e85a80e5012740c1f30f6e0c2c8e14e67acd211ba194d503065247e272cc6990d3639562ee92529ca354c45734e4d8bca1bb4a0e4e4782b2584271fc30b249138de22e8b7e87fb13c42fb83fc9c6b13ec9074e3380ee5792716c093083d38a622b8c408c2f19bc78c46158c2a185c3cb4e21ab32551a6cbcd970729386e37695869c330aac9b594b09c2f1dec8e14e0fa42a16a430d914a9bd7148ca724de58b1a51226efd367071a1e5a6eccb8f08be2e5a6e9cd111b9b04248b5441d819a10726e0d0e71f563e2c2d68f889b7b10448a94db783d2047c0af4da38efa4b92670c20900ae0e8c01d8ce09b4349bc3654d618c3635826cec299271509de2ce82769b2f070415c4d71ab5613026b7c089053d02fe05f81129ad71dec3c5869a9acf194414f4d61a9620a0c04682b8883b10748a94d5da0f641fc37890829aa7469480e4d478cde56926a1c0c9081934e632786989a67078429185709a5f186c14d8da497f70c0c5fd4d2b83ca54f2692c64f0f5e49d268ec4ff2d05346609695149a2b4a040884d118dda54e2686c1f32c951c7e13c871f066d09de13b91a28a8315043d885789a0b165c2c7860099f70c3c9e6418f82d20d140c74b6b8a4a2daa673c66f078e114a666d20b0da5330e1bc8377053a5032660c0371c7924360f9890c995b02ec230930899571f7406f4c798abe4d52634c5970b1e181a629c7b50ca61a62608c4612861175e0f685d698071a8c079940e835b05e4242851681c700f4b4440dd81ba06b407147718f46214442988f911961dc43814bf78f4205ac29288d097ab02ecb1b43918f6e0e42568c45f26012b16b1e926494871edc93d4679818e529c8a581d90cf2545247fc469256a47a2474c4692371238e11e823f1dad22fe7a88fbe917b077497940f581ea58ca454d5d3109922862d88f58913f03fc271489b8b2a163430148998b36164c30148958b2a1634300488d8412548a445c37d0f6a19c43cb4873a4961a52435c6692a8121a617f821d1f7d) (q (ReplayFast.packedGroup 6 0x7243c2888c92d3078c5034941867e593249bc0d30cf62232492c921124a266a48dc9a927c2082410382b30382246a492c5a50b2616842cd8999131e553cabd491b8efa4ada48bc465268d238e104829f0c522daa470c20b04120d5c92748bf8b4a164c36948b986ba08246b347f384121d8e32d829e8adb1e743f9417f82fe15b239cc0190e7201cc0524739803249cc06280a48e6f1ce43b1873691630b0c19b48ad94fe29e42768a7a914b177c12d923290ff134c552482386660cbc31194d08fdf032407447e399462c942928c968f872a9472691a68e1f0d640d446fb8b7e16c47bc4667806e199a361cf4121363f447bd90250d8309048b246a7a0f2420c79b89071ee11a2601b80f30ccf1f0c1d845cf807e01f22d1c987127201a4518459f927e272429189c48b3316641f283f721e1166678b83dd1e1516462138423096d15ce1a28c1e8adf07840ef81dd156915b610582090e420cda29cc5270e69141e00c81cf019a03440b180e302bd13ce2dd83b089a311a499e44838cd221fa013c7ad004d11de14b93668887194c14f43a78176117c94b9570874b238c45f43a390ce4c621d0c7850eb506d60199436831f11a434440dd8f3e0d2492c929b26c9006610680191312270a015c5f706062a9a013cd592b6500862d889170b9e208a00cc02125c2272c0158021137a006423284630a0e24da00cc02b004e006406e828b016a00842a489f50f4a26f40c793b51172215c45888f903ca03741d086bf114a1bec17e85f10fde26e47069389136a273c19c8442831f00ac49240dd805624940108549137a00ac24180270032063c05a865b01b9063e059898c81bb25044fa87a5276a22cc3ed88b111f222740f280dd08ee271a06ec6d913ea0ce43af80df01ba1afc0da86fb07ce1342015c02125c20e8c1d2802b1836141c0c783a7140628aa1d3c45708c628f20c7ca271472116452c402b8056008497089ca805700844de818f00550e861d083a7024210fe2a684be831f27d43d295b3115a21f4458889d031e26ac7ac89c11f3e198c28389ce831f079c3d289f5074610fc44089c11b1e3eac4e7402b8f4a07c436c8021090627d40c789b91d3a00ac27991f1138e25044da89ab087e1c3a015c5a30056167c1a98c6b13f248a2279c37106ea26b2266c7b324f5110e3d7871726b10e4e1a8895483f73fbc7b3828f207100864ed89f500420a2c47085a30b221b4c015820d0f36262427f89c3139626f40fd89ab1eb2063c4e081e708ae15cc458889d242226c41c982fd060a14e44b443939eb227041dd818f03ce27d43cd84570ae622b443e88b1113a265c0da8443242226c41c9855709e627bc4608667099a22e442b88f912360a2c1d18909114a532c353833f0d8617dc4da87fd12d209cc186900683f70a2c4c489c30aae27d447089bd09fe272c27983930f3627bc36089410a4e0784440856f138222b4460866503f6273a279c3a5074e1c2c38489b509e6271a21fc3a30cca19a44e78d8f13810e4e1d183a70db21b6c4be40218042009c2cf843f031e0a144dc83390b4600ac4c68343069a26d44a08173273e0cbc3bc82cf06160e4a21fc349131900862d185910da60e841d38a230fc610fc4dc856d1446285c21f818f004216645198239004e0e841d1937f00f62e4cae38974946710fc4dc81f3031e28cc92d8e17234d28ce50b8a23004e006403d80b4944710fc4dc856d07420e8c77f89bc942f168c2c886d30d8304841d083a70d8115b62c885990c0e4c44300443f8b4616443698a17087e3e2c2b64a1d896e054425f456d93ea272c4a08527247d10fe2d185910da60e841d38a1d0a3e10fc2b64a1d93ea48fc4e54a1787420e9c27f853f096d28563cf9661236655c2508c0c724e5283603d9250910319a44404a09860a54c24c4c4fb13111bfe3da86988d83152c25f46a78d4e1b0437f49f589d2262451183a709d227d41d084b70b4616440fa85410da5281e3318c1093eb14fc4fa4a0387460e9422e8c1b143927d64fa8a2294031eac34549f986160b3a4fac4e9131127be1b78375031e26aa4eac249263526261d183a721cd2616b018f74930307343cb497d93624e944e14971807216fca0f949c92bb3dd411e8fca92b316fca92495582e60cba470c959003226f401088e112aa01f411d895d12c716fc684495d87463e441ea8f9a84430b3c16a822092ab26f447085910b3201ec303895492b30e8482b495587420e8caee49499d123a1207dc0310b7203ec10a452f8baa14ba477c4bd0ea612e2470c3a107462b2c77288e10476415c01990632786464a470c59112ea3dd4afc824d1f96493484748af8baa56d23f6c7830eb11ad6180820c8a73088c584924904e60b42283c64f0d6910fe09084be83f70e8c1d28f50831f063c0fd843f1372168c015850711c20b4406380210b32169c29c8237294e0ae43be829723cd1f8e0ac814d097914e69048cfb0efa0a5c97245078a0e4c44187807b196a099a283c53925ca031c15c850703ee00842cc82370d070c2c2d3831f071d15b64aa88af12c514e606381f70efa0e5429c94f10efa49ec0fb814101d114e63be927b018e0df401085990566542415b94470b4d141e0fb80270b3e0dac1438da3072910fe0fd818f087e120c8f78353004e167c74e828725ca1e4406392c10f66) (ReplayFast.packedGroup 6 0x3840dd89d9067e0a9415180bb04121cd44f4850d84d6402421982da854702ec4a38953128a1c24135939502da06ac4238845107e256c425882b109a14349a482a30802350c4a647f7941627cc3d090ca8e6b05ac19f89d90f422342152c33f13b2082c104817f065e23a40b982a512362234105820906621de4197817302fe276439a851f257220e429387f68e6b082c104832f02e606ec15289d90f42059c1988707067e234439a88578c52575239ac7a10e6a243c42b83830602257a446c1bb041608241978173088d20e64a9852112ad1fde2928a4c854b0a9416dc88d03750a961058209065e05cc070894713b205fc505852511d2277c0de816706621de4383833f01760dd410384330af642848048fdb141e0b6c15285398f3e1fda19fc9d903760a2c070820b04120d241a6897d12aa251a151c7a12c9a4c4c48e41bb93160a8c0dd833f28de082414f85930b36194c300433f93b202cc3d082fd04120a7c314833f127e077ca8f88e3109e23244e2817f13661c2c29c89c90156194c7438923139a2f544df433f869624fa16ec20b20310a8e07089b6837703844db82a3015602ec0dd883901c2169410585930b42081c2cd8209134e26444a187a11f8236c47b48ff1043a0a9411e898f07063444426899b27d21b644d142a3837620e407082dd134e264449089430f42078cb268db105450b7607082dd0166258216ec01f040e005c7e08f69047e01f476c41bb907202ec1ba820b040e08244c3896512da0cfc3d080ab123e3f046d88ff1203202e40f18941054a0c5c42a884d03764fa409282dd0daa0bec4b54943932e264a151c855109a02ec1ba820b040e08247e08ff12032087415282a3062e263c9f481bb0daa35da49bc9ff0a4227ca19fc987067e25b249ac0b3128920e64ec820b04120cbc0b9893f017603841058209065e05cc41c893511d224dc10e817f0696282c2928943040e25bc2198fcc92df0c4c10382091eb63eec7f684291fca09c440f8803085e50a47ef494381c20d2c4c982091ca524de4ef834b128524d64b7834b127520e607080bb126e20e410e893512c924de1058209065e05cc474817f13be246e4f18bf7128520e61058209065e05cc0bf80e1123620e449ac20b04120cbc0b9817f12de25ec49d87a103be238a41cc0e1062605fc105820906620cbc0b982071f6606f40b38779017624d44a389530f420bfc1c1885110aa213441c884b23a64ecc40e8951126e208495f49378a3e14849998956926b081c7a982091f660c4c49a8fdd126e3f6c213842d1fb23f5c13891e5285124de1058209065e06f4198877902fe147c29385250af6293249ac0e102fe082c104832f02e6394c48dc993133a2fdc49e40e181c202ac4c585930b4203849b780ab0cba2232474c20b040e0824198832f0f0654ba446c2092ba91d8e31484d081c333ec07044458726250a070c0e1088647d44e4839312ce248c05d89cd041a23a44d740e1a3ea272405d85930b42081c10480e10cba57544b289a7124226843cf81e508d24c9c8f493012776147c49e899d03da486c0ba88990352053494a43938416081c71f40e18b4a164c2d0859b01c20e4c3b1896500d255ea1c9c017003e01f42c9859b123e181c2b340e1a3ea2724222879f002e009407083930169038605d85a50b2616842cd89212af602e40f2846501c21f6c45993b509e2268a1c9c20b04120e4c00b801f00fa26cc05d8209068609ac7644445802e007c03e80bb23ea272410582091272269c51885a308ca11141c989ff04d63b4242cc23f1db1110e10484428ec70a2c0128017269a02d2371d24912d5198e4c589b3068224fa2b3c2072529131e3d4866324824eda223c28b088b00941b7c01701690a46263892e817726a448d80bb2a9226b4446845f138224d205dc9a90176552449140bb936a259c4d480bb136e54249f040bb923607942a989a9126e081c104829101760dbc9c48cad27c20acc3c5865f016e4dc44e189e086df0a441058209203a0c547fc40bb86260dfc104888d138202ec19c833f12ea1d8c53240bb81760794103820927c20acc3c5865f0f0a07240e7937113ce0dbc1808a6286df1eb41b7885901de538442a851f09d2220c223844507721004272851b148a294437181270acd0a464d4891b0522082c103820927c247ac15987852b0a27ea446c937040e08248f58a3a8523079449b820b0522274c9c48cad13da05fc51a85230a4225346238a3e852324dc1048339111a27b41488991053e18a4991429184124c8c14882931ec1246e48d89a9126e28dc4da897f1382295c33185590416081c104954927c20acc49989ad0f161df43c280b703924dc419b89e513ee270c9048a0e93870dcc105820704121eac0f1901d1ff23f1c18b82d986320b6416d925e9383081c10491ea936b26a4103820923d626d24ded66306c526e636a82fa936b26a449b9549136a26e44d6893508be28ea4dcc5930b3608ec10386052b3d26d64d495490476246c1038a57135a2264acf49ad923626a449b89b5135a24ca4dac91b135224dc2348461146d26c64e889d3135b117449649ab841608249474997867e26424c6c98d127a0cf44c8498d86760d1c4a249898416081c10481c703924cc24bec99314320d0c4f449759342284c19d89fa911b082c104832f0662)))) (q (q (ReplayFast.packedGroup 6 0x58ac9a48401105214f4420939514991cce05d80e106721eb4986444181c20ce405d8a0514320d641b089e9132609acb159349080220a429e88410882282a350c0e1067202ec3508a0f0f424c32350c0bb01c20ce43cf930d03ca281435089e902fe282c9dd88b30fb64eda350c3130e4a038405983648ba74a444e6433f817619a42ac893f03ba2764070833906ea0db41b389b705160c4c0bf87a12626271442a884d109e1c2429292df1096220c8e988c111921ccc2da92eb262a4d242e986a1067d27868ee893293bf28ec22d8a2893b7477450748df91be27da4e7c0e1067202ec4948a0b02da27a24e5c85702b90476242811d0971271e02f8f0c93871494b1849c1812a189414249b982e61c3a4dac21b2462177cb1349af81a200b24d6d2fb22aa5a024d4c0570b9d268e23481e5253126862309516933b137c8ef86e5059d266e2cd85930c0d265e2cd85df0bba018c01649918b5224543004815902a22ba4c7d43510dd2636017806e8bc31784b2d4987890e1ac40854019803238ca4c0c0191b6d25f600c8e0e8c8b0064322497b80324caa13bc01904ed038e00c80e28913006424444138032104a07bc01901ed21ce00c8872801f006400741af803206ba4bac0192ca125be00c936c92db0064b14411f8032047a4b0c019262d257e00c917a92b700647c14955803256c24a4c0191d25250e00c8d8a8d7b006435e494180324f6249bc01926d124d600c93bc923f0064615491b80324efa487c0192595241600c938091eb00648d748e980324852471c019273922fe00c92209163006447a40a580320292450c0192519227600c9186911b0064925488b8032468a388c0190e21220600c914090af006489f46b78032450a016c019005916a600c85a88a1f1adc287848c908b1ca42bf46c38d86081c94a8b93108a053442b4845840e4a545c9814d1e4d1b0e10392951726391c36180bb0416211410e8881006a09048118205213922061058f791eca49dc7be48458176082c10382091e9e3f3c7de8fb11fa600d435280f1282e1bc442288eb04d6519a361c207252a2e4c11d80e10176082445f815925c258443618f5d1e9e0874440831106a60d744ee826b131d220610582071a2220e2361c20717264a540a680e1117e1d4410586c30b7222044468fbd11163c9a446c20717264a540a6820b0482215c811888b806a59c2440c2070412576414782411f61215e79182411e7d211e01a88458d4a4fda41cc839145a28942768a20907320e427884eb148d20e652d84ef1481209e2db91a08ffb272429089c48fef1e1434d47f3839626023eac665140100ae36d802a8f570dfc4a4468383e61a0a3b1c34b17ed0c6618c8ebe899f53c4267448389d6120a163c5a5058d1cd60bb88b08ce733bc6a8466381a2339a305c5bf1141178e3db91968adb0c2c68645478b665a2a205c12b081515162ad888a88ef022423b441d8ce61072001c0031b8d14ee00c82a101764972286c2fd2c39133e30f91808887082c60743a589d6220219fc2030ff90b1e37382c6863309247ea43178bc63f82121c3a51e9e3d9c1218ea885bb082416cd5f51ee10a962db8632854702ec4d9812784d6262a070c0bb04120a8c19f935708860384054812681c3049c07091f1054905b60b6860a854b082415282a305ba133c19f80bb06ea082c1038209124226844c980b90cca078c3d592ef1fe23f046d8884d062e0c643ea82d9118204944dc898e899f0cfc15180bb04124d5a151c12701520a8a1c3c0c922a50a8e15184cf070e0cec221c44313150e1e1c389b6899f082c10480e1249e0a8c26789910c9e5752267c1270306082c10480e1249e24d2151c12701c247c4151438781c247c409342a3824e03842a389b701760a8c19fc20b0412038492789b28547082419d89c91246262c4e682a303ce1d8c14f42db83c6559a093c12725c20382152c29f0cb60382151c7a91399049e09380e10cb63eb4093c98b024e082c10480e1249e02ec13589f704160824070924f017609ac136826f0cc60824aea820b01c2493c7b4842b0862193c820903d13f6410c22e84630ed1049e070932d0546082c10480e1249e0a940938992854b1fcc07042a38516082c10480e1249e198c1c341bb8cca1ea48f98827031d049e4c68ff081c3009400b81bb0516049c05a81270546147c152833f13b206ec07080bb05b64f6c267826b13d225144fd89fd03be199431895670be227aa267c5930b4206ec145865d024e0a9419f89d901c20824805863113f6256c50992a7271e4c4a16dc12705460a944ec81bb01760b6c4a2852713ed0e1e1048ff0824f02ec0dd812705b709ac104833f1fe1049e0dd80e1054a27a44ec87a105460cfc14585930b420b6c32e931d13ee0e1c49b885110aa05d444e87dd0152249c28f80bb0416081c215930d276e145c28d856513da11f43c18785226e11344f881cf099e0bec09389dc854706ec104885701c20a9428689e905460cfc4ec90490a8a14ec4fb89f303ce4b7a286c33f037602ec104850c85470a9419f81bb01760824151935712890a8e15182a5067e27640dd80e101761cd44f4826b02d24c0c4238845107e1fd441589052cca15b44948a13259e4d245024735837602ec4ec9313109a20fc98182a513650a8e152833f13b206ec07082a30fee) (ReplayFast.packedGroup 6 0x9658285251879005e00b823b13361b0a00bc923024a037c0708025002e049c4ec816d136e0d7c05a416d82da1e9c106416d86fe038419c820b0412593442a884d0fea20fc0b6893f06c605fcb3189c502ce06f46bf88d11392147c3d8857a82db262c05d80e106b226cc9ca92931389049e09289d9024e2734070835d136e0e9423492e11391049e06f87af0ca24582092c92301be049c092816d0cde194c8b08c530f3226dc05d80e106724c344dd8465139105b6092812701be0a2c05d843701c20ce44e689b703c64bbc42a884d1096474c8f980b30e4a03841b3893f062605fc41092eb138904964b39311139a4c3c4e484690249049e4b380df01c20ce405d8127262207741a889cd131626cc151863102da06ec4e28e8713910776988872501c227344c5836b127e1e74318817f13862712093c12703ba07b4154817f0ff90aa6070872506c907b609381dd136e038419c89c913a611944dd41dd804a005c98e80b4824f1c9406f80e1067202ec10585930b4219744c5844705ba06840c181271d0e478c8fd879913560774332863103da3dec8128f4105b603c42d9843a83bb038419c80bb142629444fd81e3115244ca093c9cd08d22722092c72506b607940f181dd024e0494154435b939a272405d866513763eac106433f8f5e34e216fc20b040e0c3492442a983ca276a0fec20b040e1b8a0f6c9cf1325049e0f281dd12ad04962208a5681bf248c09280df13be248c06f812708ca117c50d412781be248c9488a3708b62892092c0df024a24b422c892a824b119c2308a1a81bf038419c80bb024e037c09280b903fa4c2c0f641fd83ca22120f6c12703da049419f80df25a238940fe80bb1cfa07942818505276e0aa43ed88b32a590aa60f280bb01721ea42a9866506ea4edc26387f90fae4b5c2f684c923a6230436182a905be20520fec125024e07b419f92d101be079405d87a903fa20b48f9835b283621e49ae88a70a5615c21adc0bb0cca20b48f992d10f52239c9f5868b0b5a0d6c1b0ce7710f6506a1adc183088d0cfe07080bb147e28141ae835f06a626644a688bd13d907f60f280bb017232aa092c1ed024e037c3d480e1017624b449c81fd12520d7c1ae8353123a248449381e102d209ac9a4882d116a220c9a2952d1a664c5409284c909d224c41dc892f052311f427041fd83da24e449680df0176049c33280e1067226c49c481e72862215442688531106474c465935326921f5420085ad06c224741488523124e506c1358867228d07b6491812701be1ea405d81e503da13440fe80bb0a4e39f20fec6310176199405c87a9067e0d6c97a80bb017207943ef80bb017219941ad882d055247cc315862f0f52154c1ba81fd25a238941ce808106de091c1f393b71cfa1f5c290872711821f1436f86dd10290dbe05d882d23e64b44040839d1c4a02e433282a90ba217b4315862f03ca1ea42a9837503fa0e9c4d183e30a421c9c361941b0f8a230c43a86d711990d6e0f28caa867f03844a68a0506b626620f6c0bb06de049a06fc0bb024e038419c81ed0172037c1c9930b141d037e19f80df024e0e4c220c0e10176297c4ab835b06a2237c4cf439381be477449f433f817607b405c812701be0a8433f867d01c20ce419f837706be0d741a987b312ae253449e89450ab605b413589532c5647cc38a8531080220b43cb8e110a2a220c26a8951258a252a19fc0bb03da02e409380e106720cfc9858a04867f07b409380df01c20ce419f8947223e252a19fc725017602e409380e106724c2c22041ed81be278448e40df9246037c0f6833f03060dac07040df824e07b419f83a5088a02ec05c8665003e166c06f83cf0ab2267c2a18e1109d20e4c99789248ab3077405d80b9117a4cd44fb89ed0fae21f4962951d13e1111605d8993117a27a206fc1dd017602e406f87d723a647cc05d844504d627aa222c029003e009400b8994867f038419f835d024e0e949708a0e874b02ec1b7c0b901c20ce4985433f824e0cfc1b7930f13910dbe33f836f188625fa1b7c8990d850cfe0f6818306ce03820f6c12703da0a4405d80b901c20ce4985833f14be310c50c433f81c20d4c4db429183060384012801712720d5c05a41ed92461c940c180bb024e199405c9255131603841a7833f137d049e2e981270522248c0f689c901c21ccc1b7834f13650dbe50289e911c20cfa148c92303da049c4e680bb01720e940f285591172037c3eb91d305220dfc05d894d06de597c2224559874a1ccc4db43a58ba627221b7c947262224ea148d33713b107b6012836f024f27342e980e101760a441ad835106be049c49c89a713fe28fc52f826b03ca4d2441687dd242e4c442d141278522174c01280bb0542007c06a8923139203841a8835b03da0ddc1058207024e27b41d289f11a22277435085590db627f2350c70913e605d441e43a581c20d441ad812713da1e7c05d81e5074a27aa2acc0bb0cd21e7c2a9837511821f5c9db4127937e02ec2ac882d024e4d222acc7dd276d0a462e980e1067202ec350892d126624a42ac86690f5a57049c489d310aa213428f888326a64c54200836112721484498817502fe145c493847d05224fa21b0c0e101760d641b0853d124e248497189308d43038405d86a108821ccc52f8a3706b20d844fb899f04d6)) (q (ReplayFast.packedGroup 6 0xeac43287eb075213a4220814d0a0b520468044418a3e157c2ae87c11a7603aca6c4393821e37843ba8393088236e41eb8dbe88830e4c6dc810f1bc237540ac87750882360c1ed8cea888337540ac84410a051326671916f1a1d110611f8cf0872701342548dd5021e37843ba804d093a156c2af855d08820e4c7248501295213bc26443939b9e156c2af855d098a14041c984c989e232fa220c7751b7e0f74110c4251cc5043e026879d044212a4087844107ea0f8ca7394911c89110673a83f907be1412087c04d0f3a0884254810d03a6071422086df021d11062ae8c24821f0134110849d09521a840878e49084a1104739410f8a0201343ce822109921ac4086810f0482174c26284251c81174e28f855b0abe07140e68c8f17021484291830d0ba62c8438782cc899312742548035021a043c2ad855f0aba33743608dfb0dc613246f98c8d191e467c291946910dd1b8e0e981c50dbf52440ae42218f3a0434026810f0a3e088436f84b9290a1b8c3e2c24126351b7e110804d021e09040ac86df1b7108863ce85b3009a043c12087c5092605643608221022e38aa110c5b3021e0904a6b855f0ac20f64a3083f310b63404679880f079a1ac4023801d04411f162d98cf90f3d14162828d128f3f52ec2af85611c5e38741fd947319f91e7602685ed1a5a12b408782410ab6157c6ea8b91029a098a3cccb2919351cce2908ae88e4f00dc68a46e39ab61b046f846dfa78e33c236ec18322b11b166898ceb1a1e1346262919e898f156c2ae87e3190e148c2908b2a86bf156c2b084d0809b0134362814d0db9013602686c506be147c2608dc902b21b7c263864f0ab61574ad046df87aa0f8467e44c783ae147c2608159038a03a426346dd9af63554678823f240a355467c8db88883156c2af8441087239a47328565098a323a220c55b0aba15846428c830aca1102362c43106bd1a2e634848c8ab31dd46df404d9b7e1dd4026435f809a157c2b0868b06be016c72f435f8d1635541af877f0f0e147c3ab804d0b7a1b7436f87751a76396c24f84ab0e52392472786a30ab21b14475886711221094720850105c30b84006847a8dbf157c2b0805b1c391b76345804d0abe158436e872900b6396a36ecd550b7a518443088c707521a2c026851f0dae28742af8561290a016c6f946d78b7a581a345cd5506be147c317868b0dae16f436f81511a6e12fca3094850dba1a9469846df8736147c1d2869f0dbe17546c88d810072049a36fc5bd03fe1b74a308e390d9623ac3ff860f0c22388ca458d9a8dbb16f4a4646d786be3554317839b03fe147c6c98d4b1d3e38ec2ea956128c2216c0a883a50d3e1b5a345c35f0dba1a2c6a546dd86be1ca46a4868b82a20d7c6aa862f073607fc28f83a50d3e1a2cab087291b2638ec2ea946110b61b5e3ff860f0c22340a345c35f1aaa18bc6c88e9f1c7216f467c823f029a347a317c77f0f0e147c3ab855b0abe1a2c6a4849f09563a3474c84c50c5e1b5c2908c8f07ba39ea345c77f0f0e147c3ab855f0aba158434584ab0922352c39486dd2cf2331236ecd410a02109469e468b8efe1e1c28f87570ab6157c3458d4b1d36127c3178e8f098a1b5c2908c8f07ba39fa36bc55b0abe157465f812116611a2e2ae85610e5218bc6a2849f0d1659e4350c42508811a2e2ad855f0ac2332465794a5192918be2ad855f0aba18bc6628cc90a4615943458b348c5f156c2ae862f194632742b2852316561a2e0908d3e8c5f156c2b084eb0c570eec65c45d38ab2156c2af8ca9199613ac66c45598abe15642b8c4f109da32522acc55b0abe33242778ca286bf15646ba8d4d1ae616d4100857106be174c6b194831abe0e6c2ea87fb10c645c42128d5a8ba735d41af82011ae618ac2e9435f8d461a941af8d688c57157c2b085cd0baa0f2c6af45d3873a15c46ba85b50ffe23ac8b645718c1e18446b1948b1a9d15662ac85b90b7a3a7a2accded021a147c2ac847301e61a8c25f94d90fca480444888f10e1a45b42128e6c8ab335ec01a810d009a147c2af855d0ae2130425f8559047608fc6348159091a33f407585308ae31dfc3c3851f0eae01342b8823b1b0e18222d1c8f1240203c4a6c4571876a00d410b8809100e231c46a85710b461ca42b485ad81e24fe22d1c79103ae1b2c2c386a50ad218e4319828b051e19fc3008595057236cc6d4953f1b3115c6086851f038a073419c81890e5a06a458545698abe15746fe94751d19156628f84bf290a33e410b8e3b1c7237c440487290d4a45da2aac2930426202440388c711aa154e3658587229d0d7ea428d56809b01346f685431bc20d7c6aa8db9048233e22a1cde10a3e1e1c3bf855508621d5c2ad85611b92379c3408729194d14c666091708a57074c0e281628a0b52447274503a8322562268cab71b9113266fc84c51be5131e2ad8561156d111e21884be888b35b42b48d22888339a42808e82874f006c03e43a5898251dc25b43938abe157428094c286eb0124025923c86df0094622435f8b5e16cc6ba41afab4e22340d786990bfa257a1aec7af25f90d6e474897a86a3597462542dd8c7e192c2d442db8122054cb0a42a986ee1edc35942a3a5f6477a0f6c0cd01a224120eec0f3073d05b62df80391b41049e2dd8729291a240a092c99d0266138206fc5c30ded) (q (ReplayFast.packedGroup 6 0x60c13686f308621b34394856885a702f40268de10956528c106410f817a01340878de119ea5134690426d817a378428f87870efe397c2188e7f0eae0f7c263424f8952057a087c0bd04da34b46f0804d021e13a4255824f1c0211141f98ce500660934a40886528a25352127c26d1a5a043c25582d3017a3784127820d0de638ec6ba83f32635043e032810e85a7019402681d3038a5152136c1c503a601940268211821a056a05ec04d03a6071405e82110956056c05e821109220b4c6b482d304da0eb4236844085a702f410883b50996124425584a90eea01341698e031cbe34ec7248d83006a09b411e871885a708441da84cb0b9a0f0c169826d08f60eb2169c035009a1e340e982f9017a084424884a91c123a3c6c48e8d0b7a08f439482170aaa202c40488071c2a480446388d50d961b5c295869f1bf2367ca6c831f01d60b4a2e6c0bd042212a41e1862e8997096c926447b88da02f410884a90efe1e1c28f86290eae11ec2128e6e88f703cc2ad85610d46346c8b6818311d6131c448847b073e148c315446d817a0844254877f0f0e147c314875709561dd42af855d0ac214046598c9d198a0eec72f8d3b0d461c34236916c888308442128d62875b0eb41e1c43104210eb613680bd042212ac2548e9f1a921a8c6b985bd2c0223ac44884250e1a39b2136c211075a09b439484311ae50eb605e8211095610c4212826d0d461ca46a48e6d01e600d4a1d870c84db084421280bd09521dd42ad855d0ac2397c73f8e6f0a0210e455d8cb10152149c596421f8062092438c4025804a149c2908b02842336e405e8211095a0f0c13683ad0476087c304844109960f6c67443ad842202f40a7826d075a33a42dd83c307b614160199444875b09b405e8211095a35d2136c5bf19f20f641248cf1043f02f40a782118786147c10884bf1b72087c1368037290a0eb46ff8505076616fc6ba450581e238f21d6d4850abe15742dd8e430a6203ac24685970b1e181c11d8cf91aad09b60e9804d0f1a521417b88a51a6a352c6988d270b760b5c13694611a4509b62af855d10b6203c41888af192208ec075868a843f074c02681c502b50846108821f1a6e00d46ad421f806e00e46914211875a356c1d68d37017a124c71580f3009a38041e1839b03fe48e4a6c91d50fca458c6c0880f1012013c11e821f2bce08443de82a104da38e4145807f2716366a1d6c3c3075a16fca308cf910ca1fac11d80bd0b86124c02681d30f1a493463482f90a0a1326a6c80eb059e33721d6c0bd092635a469180f30226458c43083ad07aa1322295c28f1ced141669a823d1a4d13261d985bf1ac90f0e3ba8d5f0eea38742df8cf9009a02f43ba8e030a3e074c2af878d0aba08f41248d831a02475445282f7029e51fa1afc5dd07a502f602681d3017a1dd40e2815f021a0f641af8e4f1ada25741e18e9b0b7a33e471784310c5d0d7e02681c503a6057c090835f0eea132432784c71b7e0f746e444c99b0e0d7a1ecc04d1b590d7e087860900f60d7a1e1c4b5074b140c71740bd809a074c0e2945b017a4932087c04d0a5502f62e183a4809b02f4a6f804c817b043c02683d9029a02f42648de1078614122a8cac70059141628f87870efe156c2ae95a1184e30943ad852303422bfa265c121098d0e9628f858f074913260268259017a043c28f924d18d20e962e283a487b3043c0e981c507b20572220c51f0f0e1dfcaad43d9821e013410d851f0f0e1dfc2ad855d04ae01542208de12c4e0f6426085cf16be02a4ad0820d0eae193c59343d98a3e0134087844107b23782220c4410982170cb334441876a599a1ecc10f07be0f8c73a43c387c60f9c6894393a856455c36b41858b2a4c12087c159009a086c0878de1247a02f428f87910f0e1dfc2ad855d0ac20614248839307ce109421886930eae131c0548ab71cfe39cc7318e7b0a021ca464e4393809a086c91e8d0f084a341ca628d0a830b013410d810f1bc248f40c28393021e013405e94db0a3e043425f94851b5237842d88ded0756218446388650fd61a9445586cb03061c942634393821e3784026821b247a061467e804b1ab637841268031044350bc46e418587ce0f6467e410f809a02f428f855f0aba158412c85df02a24934634967d24a6171425f848d0046107c21a40bd84361e543c3877f136a589c12c92cc809b3554026810f1bc21dd41c980bd030a088425684a9092634dc6c08e1d19fa38ac01a80f3047e464c3e7916329b108860c28221017a01340e981c51c5e12d40ae4185830a088605e8393021e37843ba804d09d20f0c264849d1b7e373c2ad855f0aba13146468c8f0a02159411043c389d2074c2ad855f038a15740ae8f03094212d47158e1d098a32346478523164102f61c9804d021e37842e181d3038a0ea42df83ab0072216c43287bf0fa6110405e84e90992057425086c50096464ca40823b1b12181c26285cd0785132628f855f0aba158412e814d2cfa18243e080150046007403e841f086a02a432784c6817b02f40c2c1591ba902f62208393009a043c17e8dd50d7e12b42498d7b0b7e0eac43287eb10b61efc01c839903fe156c2a8855d233e525ca408cdb19c6343c26480f30996060c0c28187017a1f8447c87010f3111061c9810f1bc21dd46c184411c9e056428244418b7e) (ReplayFast.packedGroup 6 0x102240cc09b1209145e3c385c51032182220bc4170a2d20a62b287e2904330a4610845d184d20662ec8597067e1b4a40ad5d50fff2f5c5e78bc909da2f2a3fec5270a422c8a3fdc42f013612ec081802c8ff305ec3f5c17700591dce3c087728fc32c4462d84f116250efe2e287df007e0efa3efc66f2aa51f6eb3f87868faf29dc22d846517191f56ae38f192b9d1f3eac895e28f8b10ac6a14303843a0c0c41b47c188ca009a3cfc1c118711e761bd812d021d0cc6954833087fb1e940f2806907f91e660f880c7021d094e129881923610efe1df96388f2f1e5c3cc8a75170a0efc71b479988c6116453d83bf17191e5e5c38b9714fa115c1df8b8e8f2b03dc3b2479189f6477a3c6c47d11251e1e2e286068eff1704b124775863e476a3b4c05d00b2043a1f9c1090d7650f20e9c3f303a51d6e195810e8e1f16fc93546e3847a2d8a36fc8ab23fa13ca365c191021d1b1638b83530eb51ace337915322aa550a176c37705da0bac2c286ab8122043a354c5bd006a4fc441a88f3101a4e32350c17b021d1a763c585e5070e0f3a154cb59041a0c045ae400980120aa2345c009138d178600485e085b7002416d467980122642317c0092cf518ae0048e188c2b002471045d3801218522e6c0091d1516160048dde8b0700244c045698012513a2b0c0090cf106ce00481b28abf0024b3b455d8012473a2adc0092cb1047e004811e8ab30024acc455580121aca2a8c0090d55150e004912489ef002490944c9801245ca236c0091e0110260048ac8878700248c843c180124d3a1dec00927410eae00488f4820700240814375801222c2169c00913ad0afe004927084db00248c1422180122452108c0092461076600491aa83af002434e40f9801203e20e2c0090f2d043e00481d8817f3c14b02406787c210e4025968d08dd013600489c7079d003600482070e761d1432192310b5100260e2800d009a376c08785bf007202fc24d80091bc252bc108931b275a589c1258861118e05340a78e091c26528ca5c4009817e37240e2800d0ac2530400483d507d2053c72740098ab2043c0e28039275a216c41887bf263601346ed8067017e126c00680091cca075c6c2823d09a209b20ebc04d1bb6126c0338e65001a00ec3c8820700aa22940e682d501ea37d407e85508013043c0e28039275a216c3df8dc9296a35ec6e481c5021e00e49d6885b10ce1efc21c8009106202fc006879103ae07348a5800d114a0b5402a82070076022401680eb01fa0afc6d440bf817e34b2087c1c5021e16dc0268ddb086635ca087c067017e37240e2800d009a376c1108de11a5a535ca57849b1ac60eac42d87bf05a648f421c83bd021e053c6b642d3838a37241108de1295e0eac42d87bf00ce358c00694b5296508866e481c5001a1584a60822107aa357a110c561001a5304033803b017e37240e28791044222940e682d51abe358c69184f7075610e442d883110ce03d498c8d571a9e03f404489748443158400694c11a9a357c0338dc9038a358c1d5918b296902fe0e2803705a603cc11080be85a70b4c6f6804d1bb612646e740098b0e161400442d385a633446d481c5044211ea004c40900120f02169c1c50b76088493f426d9cd205647024221838a00dc6e4800d0abe15742b083d507d251cc727826d1cbe45c472188651be61faca3a94531c9108463e281c4839b015412d890a838b36e4026842f1bb5068e2348b8c82db309c2768c22801b003417e82d280ff1a8c0b6400d801a342c0e2800d009a376c21781cd00fe37841ba8e271aca00e41f9824d044101fe6b2804d1bb610bc713877500fe0f6c6df407f8b7e054469f804d1bb649fc7398499290a39fc23d8df6801b00346e18067809a10a46ed400d8f221dfc2ad8561297a003434d8ab6801b01346ed842f1b7233c43ba8dbf297a08446aa83ed26722194406942905161fac42d87bf2636019c019804d1bb610e41e085830ed2003403f81a3022634b2108c3c3042215621e1c04d1bb610cc6f3421187da012c41341c5838a37520e9c24d2635071610884c9009a376c0e981c5078611b467e43c387520f5c1e144f7809a376c6b4849b1a45084610884c98ab6157c6118c2709da0832236c4b102b908461fd83e507ee37843ba8e44839b074c0e28211009a376c0eb81d3038a073469a846d094e382a263c031047e4f2223dc5bb24d50b4e0268ddb03a60714169923888db074c0e284e902c511160798530888318fc34c43dfab1a0c421e1c3c31bc21dd468083f11c390f66a6384d087870fbc3cf43ad80aa0e621d2c031009208fc037439984b251b2169c4a702c509b602684a51bb5043e6b484c5295902f660b8c190a42307a026c04d04da355405e8de1021e589c12082d322ca37bc2d9855d0abe51d408b8e0885a709b4026878d03a602f4087962704360be46f08d550b6607fca6b8d2d096a12848978e011c1237bc1cc946112e21aa442d84f71c0909b605e810f2c4e37846aa824104da34b425a84ad074a1be4106426d809a1e340e980bd021e589c10d82f91bc2355412085b3271a4fe440580eb2402287c66e86b10991043e05e8de11aaa0f64125810f0b6633e4a268e3a821f043c0268e13017a150a087c0bd05a634b408794911bc235542d9824b0a8e45949fc880b101203cc90088c70222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc2808cbb2292506a407c42f084a02cc01f85c505fa0284055887d0baa1ac40598425085e0a2c16687671a3a211a2eac10d097641f4145880f052e42048d285d490fb005c44082f9077a1a963bd878b0d311756802887d1eaa3e3c7d18f5f1efe17541cd85b50e521a92407c75f2102229c7c290c3101e433a453c1890e5e2c2a43ed08310f700d42dc8219100e235443d901328b2403a43dc5b90a561ca483e4847a0fa41b48408f71004a508a40ac491000a04342548814906704a4085481585161a9a409c5b927f12046a2990fa877b04b41de44e7838222821efc07b15390ef617c85db0c0108061de820104ba0f7c329860887bf080412e83bd0b8a181c63486090bb20d74369820104ba18242e286070bb223ec2ed8c69000a043428b82e12982014c2738159085e109400e84bb091a1d9c1ef480f8e52508a371d083203a211c7b843bd84020974371815308ea0564170851700a222c400d88372982014c273803f086202d41de880f130a229c55b88110d321e4c15f94fb2ba920460a98781057e53ec40a480f82b25304407839f0ffe41ea1cfc811073e2f1a408d57908b62f4a407c8a91003551454546e3840209742c44441aba241a2109cf771ffa0a3c84b420185c210c42178425042612a424894c10401084e109823b0a2e014c00d8005021a00fc819902f088201cc2b5c7e70169110617085170f0e176c8d385d9085e34740298005021a02cc055918505c2145c02888b10bda019455b835d0ad5084e2128212873f117c5e54213a05e10bc10982e1000a5304815902d1f7e10c41cf88031ece0eee2de938c873f1efca5a83dd073e1244819439f8d7e0802109c42504250e06a448c5f278246dca1c860103924572170c5df04b61e1a109d02f085e5304815903b205a40d4254849d206640c421c821284df463442242538e521c62109c76f07ba15949eb8c84800b094c03d825304ba08eca6082131ee240bc8308f37095612d424f907b210641e437a85bd098a1a8c36488eb11e62244406839f000a085a100d02b1f7e40e410085d520760b8481a4213953a1104109825304b60974a60803f22ba588c29d826f023613ec23a8f3307020eea220c563156e1b8c25484ab09463d0c79e84410f5e1a4443787291e81110612986e30956128c79e84a91e86158c55b85fd002e171422085a908621a647a095650e5221ba371c5c504a6096c00b8563156e17f4203931100ea2b3412e94c1007e200422085a90e0a1b8c2588905101e193c4378813001e2042409c563236e204655d852102da4232407c1470276566c34c48018ef61e049a186e30276051c2ac8904811f024c04784c88dc73cec79684ed09e231bc1808c4e8427094c1098475156e4c44137d4c104a6097423a826f156e17f400b825b0b8a101c288d5a9152e1ad462a44078bf21dec37384410b5109be8198f2d2056127c1ee9031098a439c647421384a6096c12e94c1095212ac25184911e863c9c79e8f231a3a12ac79c8f2d1e6608ec55b8213262256a2109c6a30b7a0e6c2ea8201077621ec43e8301115e204c4078811118e20cc4018801080e03d4109860d1e5e3cac145826f2a7e3ca21ddcc850872109479a4381a7be0eec61742538b8a17b4032851700a2015445886e30b1211d455b83810956056441084211e5a2dbc3eb825318b256a2210c7b712190e0623a838086071b6c18143818b121b8c28b805100aa22c42e285ed00ca2adc210814d0242051c45c88210c9e1a448e1838088431624a60851700a6139c371805100aa22c42e28f3b1e6614442b28f3d092e108479c876f1e691446a608f3307ba01547938d29003a2e1455e8c8f190a2fcc2628439043a3ce479a8c55104231a40a9848d0a220afa45ccab70a2e014402a88b10b8a17b4032814d0242208430385d90d321edc3d78381870215ac3eb87db92ba40ca220c66b0881139e2e287db0c0e12442ed84e68dc7145c02a805329823cdc0a7849f029a1f6c7b890611f8e41ec83c86e3205d22ce106816d20f522c68ae961905711a96352918891572ae455e84ed158122a65428a89150e2a2c1dd84eb21dd229e14592c1050210c416c4897ab6e2a82449cba9175a115c5d54821a34e176c30344599042224c22c8e28912720846188463185d144e2898621083d15ae43a856f0ad656a40f18a6c910b1cbc2bf4883955e318c22f8c6490fb32dc56d487590de1c941c087d704a656a443d8aad043a21d243dcbf508b62a5243ac7a105fe585c1c4425388ca115c5498aab04a62aca1c0c3810cd221d443b825310f329d422f8b7e90ef2aa422f8c4c84a70bfc10e825290eb2fbc5484669ab762ac21c0d5f1170a2af46288c8517e631dc10e866905fe0e02437c84d10de32e422d8adc90df1194ad6484d9586322c22f8ca29083104c28d483f8e2a0602371c4c50dc520deb3e82848ee705b410642e1a05a0b84818458980e6145a170c5b50c1e0e7428086a31176162443b889705c1145e217851682db51e40b645178c121e1c2ec833f0c121e1c2ec87730b9e1e1c2ef860924ae00fc0f88517028620dc8ce80e5021d20de30485cf0a2e056452184e927b60834054843101560db4aea87fb97662bc45d38bad14122d0a28bc03f0b9e1e1c41b859b0a2e07c407287fa906f166c40c483582f600b2416c3770f6e) (ReplayFast.packedGroup 6 0x73c8a94a2192960bda50fc1f31e0d28764a586e09437102492941b38bb6177c50d81b280130ddc0048551097d28160a78a04943711dc8f54a19839e18dc15c4a17812253ba2c2c37d0b0a004c00d80232cda25ea509c31f059a16746d24a0f83e60ddc8d692070a85282e27d86ef12bb15444ae4a0989fe0582503c6270b5128160a8825e9407150c12f4a0181220a1a4ffc48109c127f62d49307123527762e089dc93f710248e049f9936e465a4fbc93713eb246c939495b814e026c4ad49f38b7616fcab08fae93e3170c39f855a93df170c2a886d28a87177c2a149ed815252da4efc9df0d3127ae2a88555097927a62e095c52c7a1d2c3a0855a93cf534416c49e5967e149c2908b3693c737348ba49818bba59fa0ecc379038a07644c049e18c4e03da4edc3e11e3d1c6e38d8336928f1e0c4ed491d90ae247204bc0e501ce00ec49a8097128d277e3d794cc93bb174c32e42838c460a0a4edc6271295276601d808b09121adc08184e293af1c84a8649d38ba61c8a4e7c7af0d2927362e38de50cb9271e32a8643129527162a8937a938716842c9865c85070c9c14149bf86d607dca9d809b014e4bb43fb931f01d20cdcac480c5041600b24dbc7af06d926d634b892d25da193c3fb836d0612098c3db81f712a51fde3bc87f685df0bbc19b43098612099a4d9c68b07a126c63b4823093570ba40e249538422150a3a1c74312a5192631e87af0c921d044d3c94b03890cc61b282c50661268e1be82b5229601644c5499f80b208da47ac01b11e9267634583cc93332e445b98b8b1ca22e124cacb7329c22e124c9c1f1018e029c192499185160db24c5c211046d04968d2812493031c6c2d448f5802223d24bfcc790dd216a206ec52101b925f63cd89c292bf10c48ff84c092bb155425f4957a5ca1df493d49538e9a07124a8d397291125362f083ce92971bac37385a8864b0a8405d837d04f60c944a3c857021d188631081c4928b0a8405d82ab04f622ea49fcd61056924f630d85a892770c941b14939864a0244a584933854202ec1be874b0c8619542aa85a892631d043a581c4917b22f44988ef707aa3bd2498c3e107da42da497c96d0eb924b60e181d501d124ae04680d49247248c49590d50dea4342495c6f30df2434a494c0330b62233a492c43108560e1c492492789fe057a492d6811dfd248e85790ad0de242aa12ac5e704a9248610d800107820bc42e985a8923b05dc0874915846e25bc440810e91eb00744ba48eb8b6e399c4804457ab52115c55948e7839207040d448e39f0e238c75683f91f11238e1f583ed1d7122a647188a9162d238e1a48347165523865bb8b7b09da2dd20cfc19f032e043a169c0e1018e25f433892d925da0b4c697405d81120174619462b8ce22b1c01d897506fa0384697862b02ee220408088a506661de434d48df87ce233a468cd2529d523365be834706922bba27ac4f508dd0176044826d033201741d548c3818e039c919897502ee1e72460c2c90b5122f685f8ef907b642e245dc8570b9922e63a28550902b038440a48af84ae4c12454c34d18e9100e2d884029143054c0a0855885b7023416d487d82a621ee0a0810e90eb01242e88cec908f00ec02a8407a9a202242ca84070501208e3e29680874700cc03683a30f952056471833490031f14a6047e7842208e22eac1550286043a203c0e1005a08e40bb82c310450f7e4b7810e85c303f401642018e521cbc827405380a254d2002c0530baa080417083df000a21d498885c50d6a005c2fe8406800b014c03d842f1a3a005c1ef8005102a014a28cc5590059133e42b87e6800b175421882d9011210bc029820105fa0b84002810d0b8a00fc03d887d007e456410484cf00ea07a44b781a8899f0224a08820905fa00fc45b94fb057e00b445088570922133c4198519063e167416646b597461ad45d3439f873e20021efc5c50c02166c2ca8bdb0862014c11d85d504020bf41708005021a10bc21283df00f601d428c82d921023dc42dc887b27f2420c0798837893a41e228cc03f22b253446d281e9117e25bc2c1897b0352124418f8832801f003c28c4811a6861ffa2c4d63d0c0115ae2fe82dc80a710c42c480528a2f290c30440538baa145c00d82e100a222c441b805304020014086803f102215ac25484910d4f42047b88ff9051e1a9a2b5c2fd0ad520462ea85170036014c10082fd000a043401f856b102211d401f85c505c2080417e8517003621f421085108bab028405585d5108e10c410082fd05c2171401f887d08ea05544088f070a21229e55b82fd07221442423c84710eb01ec2c4484788621754408939108ea080417e82e1000a04342e285ed007e019400b88470a2e1e1c410801d00a61764416897b02be0d740ed81e910e9211e00b85d5102211d440ac20105c217142fe9311080e1442408c475156e0f7c2c445118a222a5c2328acd10ee0c04334480f882614522eac4310516080417e82e1000a53042e2803f085e109405080b30156205443e85d5093a203c4088297108e00d47ce8f551f0a3dfc0c482d715f1211e42394530fca458c4488809114e3e747bf949d1f29211e88291071f3243ec72590c49023211c01a88a71006202c4489201102241f483c949d2039229e01a82190b724202423cf9d1f1e3e547cc8f611f36)) (q (ReplayFast.packedGroup 6 0xe7404087bd0f96221c036846f047e10e47f145ab80623eec8069011047e019a238d0011d863c3c4698f12875f444478d901516ae2b9c5c2826b0a4e2dc41e18b8a800f01c404b85c5249a10bc9ed92ab1b1e1094054806b111e1e1c33f80d7000e3d7c4618f5d1e9e11042df8f6e84a3026c42b4007851e16e412883af1f723ed47db804b000d0ebe11f8b5e84a33b447668ed31d9e183c21c8b1f0f9e149c6424097875e3dec038888f25b2025c2ef847104a22342238c1f722f10946461888f25b201c404b890b008e49342d5821b075e1e1c2f6867f01ae1f3417e882711d643e4480825110ba205c40d888923a6214c238881d23622fb2413d2d9039a3aa23e6c8c3012e223c96c80711216011c97d8d8f249a170c0e683af0f0e19fc06b88271d5e3a9c75d8ec70c221f3475b84291d6210e46368b7f060a322204bc3af012e3dea469c6130b7d1f3e469846e812f01c41d78d511186223c3c3899b18d219fc9c88f5d11a23d3c308809711f607dc416866f111a170c7be87cd042610a47b785bf08825304ac847cd8b6e1ca4b0f45bf810210e4a2f94b4812f223c46883af1e9e1e1c06b80972bfe012441343af875e223c96c80711216007400d8011133627da1d7c7cf075e223c3c380d711a23f442df8049047e1f323e7c88f25b21f3c0e695fe8f9f223caff809711f6185c9c8882d111e363c3db927b0d4a1084a7993d50ee6261204bc6a5111e01c4aea80e501ce31a404b87cf0f3a04b4a7f82fa8f9f01c41884097911e1e1c03881fb012e2dbc34c878b234d0ebe44792d900e2266c1d7890b0022006c00e89f6875f19fc038967d13361e1c44792d911860ebc3e780d7051e3ec44688049047e43e23e7c88f2bfd0ebe14780d701ca07343e78fb111a200e41d7885b10ba1efc444846f086e530422094b51fee022c00c841e91870b64447c0712cfa0a2ca688da524ae031c04486710bbe223c939478780e2230c3c382d92bfe0f841f68441255623423c3c8c300e20b6403588d113b6290c3c3406b80d600124edc3e902b226123c3c8c30f9e4e443c3809708111e1e461807105b21e1c04b9161293211041ea88d0812f0a2c03887cf2baa266c3d7809706d9230e038967d05160224a688da50ce2178c92b85df249a171444794a113f22fa446183ed207a3dac149905c91873aa477582931db1223e01d88c281f3215c01680f902bd219e43390f707ee3c3a433c3dd13b5150e75a83f707ba3aba236c46d0a862c341a18b1c80d74aac1df4007887211bc443888f10ce1f4c003806a9447188c0e249df96e657045c24975984e48fc60a4929a04e3d9c1499038924340f41f88ed889072d8c5ac8b5516ce120c5b0475b86f604e43ad917485530aa4106830517f5237e27d93d091a3575c82e40a39ed2412c76c824d0145233e7b4904b049a3b62414cea91db63a843878ed48f9f36546f1828f1aa1143e28784bc8dff176c377422f845e00b2335c091050e0a140bb867112e9150e19d8349162911b61a3834d068231821d1c7af0eb101c623680710d2e01ec131821b000219ac9b780d70cfe08ec145843125da1fdcae78543066a316c1d181eb0bd256422a1d36f11a248ba1d1d5ef07460a3477f95ef1d963fd476285b3119d11b611d866b00f601c413186970cfe035c41180a287473aa47b689291ed5028e7b4904b1db240fc2d9803111bd01c6038807b0cd64dbc06b867f04760a2c2fe825924ae028c218922f25da24b440a846d136a150c62d81eb2b2210ac37f8f4f1d523d747b68f6f1ed6012421c83a28dff0a347fb8ff51d8a3b2c0334543814601ec21885fd125a1f3a236d0431ed23f0476c903d00920fb4ad140a380e2096492b85fd0bfe01ec335936f01ae19fc11d828b2baa5044aaa89c10dfe350c34c87af014653ac3168a22880f3aa41f68f6a814728bc97680e101ae410c7b48fc1209a3b6482080490062019c81f922308da028c81e842f10824124203904707ee20a2203c4a90922413c10087192089028e1f690f880e301ec335936f01c208ec133825f0bfe17f405184310d221a3c16992ed145e48bc40a8071080e248431f89de880f0a2c2a194272bc6316a038c43120863da476c903d07da16fc06b8070814701ec13385fd04be19ac9b7823b0516575404482ad0d321ebc5188a330452088c20389c10146010c6a188a92d02578a519ca310516575404482ad0d321ebc9b780d70cfe150c4548a33084a350cb408a2394463aa47b683e11ee1288e1498eeb20ea420451190688a874bb410d800103d652842a14a33843600043e7c1f10f9d28c606b90431ed2413476c85b9006228c481e83ed00e128c606b867f084a350c820968100ce40fa516d09105263dd2423cea91eda0f6c7b5462b8c56211a4fecd95051a35424f6cf67051a3fba4dacf71051a3fe24c9d08f07d6415a335c07b13264b6414589b526220a2c4f69311051653342fe85ff262201ec4c9828b0f5e4bb493986990cd602a405383632cc6082c4fe49b5815226d24dbd07b1eea415c83183d52635264e4db922f132634ba515c0371e45289e1fa905a93bf0bdc510877b0f1644ea4dbc9df24ae26dc12c8696936f277c92b828b1486289c8cb94a1136d289e12d869693bf0a2c4ef955511f5277e145955513bd28962dc8eaa944700c40334137826e) (q (ReplayFast.packedGroup 6 0x3da442c8fc087a71fac5e1431d83d6284418e823b25f607ac003869708623bfc5d4433f8ce23e8218ed29503d707c411d807300ee0c741e99257063a08ec003833f148620bc0f5878b234e059435a881510510cfe11d831d00d601cc0f881590f76488c0f5878b0cda21a20f5c33f03d50c760f587af04760c742d5869a8a331e0c4bf431d83d61ebc0038b9302b24f54b08869b0f16185c16941eb80ee01cc0f8823b063a07ac1e9c1cd2cfa59b496c80c70cd61e720f5c62b04760c749f7820700ee01cc0f5812d07a6146496c80c70f3202444a180e7126a0604a588105279e0bda28cc1eb063a081c315823b260a16542c58a1d025a07c4039807727de03943ce81050a310f4e0f5812d0c5608ec18e93ef040e01dc03981f107a64b640638799012203e21e9c23b063a07c4039807727de07ac096862b02be081c982858b0b2a287407e851883d708ec18e85ab237601cc1e9862b1486001c11b81eb10ba179c0a182d3206518ae0a0823b063a4fbc03b862b039a59f43ed462b800e0c740a0885d02b24f547408073047609541e982d3015218aa1e9c3d32d01217611d93ef00ee01cc11b82310b2a1f6e96c866b0f310c7611d800724ae0c7403587db0f1619b4337861710d2290c8d3885d075e20a2434c00702b253cc9ea83af0ffe1f8682b8ef31ee91f6e3ed93d502b221723edc7e10fb6217618e882f1486495c0038869105207ac42e816490d3050c11d831d10420be42e086a490bb08ec40a47db8fc21f6c18e8073105e488c11d967d1336001c3ff82d30ef644ec07b482f847601cc0f88d8f0f7613ec37e482d86460b323f0c00702b20c7411d81f100e61eec911806b075e2ea23ddc99b0192350c6c786fd0f761dec3c089d8863b001c18e878b0cda19bc5c9815929e6391c9ea87fe863b2e4c3e2931f06391f163c0869a863b05648dd80072c221ffc3e281592c22050403b807303e2166c37484e30902246c016810f02f60c7449a87e12b7d1f1600381592c221ffc1e98d6b29e50f4e3e28696875f0ebc1e9906307aa415a414cbb9174221a45e048278ed208d2411cf2304823c9a40ecf691037381c81e47e382ea1f8a40bc21d1745205603594c1102340a41ea902a90030db481347fd860a08323fdcaf706962f823f9c34b15e11fae57a8bdc8fc7072c3f9817313a51f3e5e8834b15e51ef63d383828c5b1e0c4f0462b8ff60832236c177126d07fe23681ff07ee0f84860446d9df2431c1f290be85ff2e9c5d9953115e10b4e2748810854726f41b641eb976e2f1417f8bba81cf0de43de40a3843608cc04bc001042101b62f089b280330a8c6884007800e193c036936f000e0064051843101ce48bc04b81eb2bc653aa0f5c00700da006405180e7245e025c49692ed26de1774ac8881503d611b2073c6910b82495c2ef82d2812f01b40518ed9000e10c481e801920860fb433f80d71fe2025c49685dd0c59028e00c806d26de038407380e50c56028c4fe80a9013611b403982478076247401640a38c564b640e68007086201b481e9043014640fc21583d500e1028e400800680e33fc48218fc1207e234c8204019800e0064038922f0f9e495c03680070cfe035c41180a280e3001c218801900da01c433f80d725b257bc12387cf800e10c400c806d26de573ca7542479dfa3da476c80a30b6600c497d82471f810066036936f01c2001c01d87f70c5610c400c80a9013622a423695c7066a015c3f54019800e18ac218806d2bde4b6407280e100e219fc6d79043207a0fac3e780552c1646ec054809b086600643e690488f9f3da43e795ee8c57039c0368007051648bc3159256812f10ac81f809720811f3e1b48fc08f9b1f8c3fe8b2b0a4632723e5cb8b170a149c57347bd8ff217523c3cafd06922c2a35ec34115f916fe19d834715f5100e1bd8881005a043c08282fa8183030441740a787f63b72036c0a7000e0a2c036864f08064c7c8e495550b7d02fe05f93aa8ba313a48e58b908b7f02a44df455f8abe59fc2d444718dd217aa099c13313fd01b6053800700e20a2c327803b01ce039404d807300da081c9f7885708e2043c49c82b680db01cc003843327b610ac6a1809b08620394073803b1ad6193ca9d828b0cfe035ca668377263e1edc93d84210cda185c3ea814d29e601b4666883909e916ae338960e8a8740a48169035202e40c44b88f6689eb255401681030d7911c603b8e81063a1e721ebcf7120a6059498d43afa0c2414c1eb907a82cb3dc47e3823d205d029e054800705160ebc201836b0d2211c48e4868f06ee27bc2189205014e49cc06280711216035c4cd92531cb2246c41695e30646046c4148fc523423dac0b2919a88e3001c0fb869124f60ddc038828b01ca494c43d8329105911be1ea88d2880702a4201443982ca3b6a036c06d20f5100e1d7899087a70fa41ee9050875f193c003c0070d2d0e7602f812f07a50da601c85d10482100a123c24710e90c7603989350ff20da2128c5431f1e3e6c1f28eb283ff3bdc1ee8efa812f10e4237831d263102063cc917880db3f2c831906f296a10e427a400780e219fc634899b0f0e223c96c809700864aac21785c500d602a421293db0c0e493444685db000e0ebc0368f631eb63e4c4698f9680db11c404d80d70b560944ab1802d01d641d401881ff2bd2) (ReplayFast.packedGroup 6 0x29120c5c33713be0ce43ec805d048605841b6818b169e2d4c5a88ae1168e29c428689d10ea6148c1b18a351699062e19b87d9002e05844ef833900ba290c121810d240e2394154879d03b6291c5cc8b7b15da2e6c53f8a130f5a4e2441688550362062a523c879130a1be4aec48e584da07ea19bc16113be1f6402e8a430486481c0f991ad02c604ac93981f323861ecc3bc8b43002e2394286912f06d62414044833691cb2e645768b9b14fe23945ce49df8486277caea8b42948b090c913812d025e29324efc0e110f3290c0b08a4704d920a643c8b848fb3017434b446fac1a277a1afc12f23be59fc11b431d87a259549d8405d8c1220a418e912d0b82290c0b0805d10410c763ec8a451052058418e812114864acc8a880070d1e10ac8a9847906be10c443a8b6f08dd0c76414868f0d22170409791cb1302070c003801705ba18fc18e48298c12290c414912d02c2017435291a690531f645228243105229365268b4f16a62d1c5a28b4b060213b48194a4d855207ea414ca4514864acc8a887d9025e260441486070b8a21d2522ca450c11292e1048a4782c2489c020808910ad29160b08a43000e09b610480410112504442b826c863b155418e47d983e61f62521c1c1253d090e12180be94831ff460a424382c2182412185df1a32058c0e081e900bb001c23c805d2566242a51fc7fd174d28f622980d1121528ee7b88ee1049240ba51cc4090b5128de4a582f88d9b542c1e58ad90bca0be2330cb8714ea2e143e5866117151b1e2e292448b031b342c086c6946b12849e04a338a4a2b52518c007153528b68b5913909be13842f395148ccb19948df4a2782020b42510c9490899284e5cc846914fd279607880f3214923ae2ce88ea88074f9c61642fb85f6100a230c9e514262b742308cb8942711742348ace8d27351c3494a1185ce0c8408742fb80460bec087450982d614222bdc42f0af5283e39f8408940f06740ca810e93ff143410649f986f604049a849478f16251a4fbc58b24f927be168956d0ab9279656f8cd708be32f23f9c6c312cd040608087f293c310d42298e2c8bd735ac16e866d0bd5276e5ae94e116cd25c638b84088a1730f46228b05181a05ac60e850a909330b4604884915fd223e447897093b32d245e785f31799274e2e385d30e76197217dc2fb02f6521a013cc27004e30522fbc20d0bee2d7c2f98c288bef17dcb27499b9ed24e8c81e49939336264a48ec91d267126feab685508c43187431049bd94e62da42348b66934f51cca0e8677070d26861208fd29337266c513905293370fa44c8c3ef20fd260e1a68347183d25fe07e95bc92f714344c1468d90762b122afc68d0abd223e2fb888f18f925c64478b788f9f1f3c5e0496186f6269a4aace91272d24e6228921d0ec124d6aa58d70861305cc184490987ea2422371c6e31e6d2496b0d8f7a923b462ca4b490987ba419a480cfcd212a09047bb48eb8b1e1972444c88920b5143628695c3206e1bc481d48c3a1be3bcc7cd41a3aa323764a8c89a1034523064a4845291274e0c48f488f8bea17c45bd488b9ed23bcc81e48899f8609047b548878a6e3d92237d02f20523efc8158fef08de40b2440d3ef00aa4fb406382b68ac7158c4f241cd839a283a02ed42500b9003632a800c905b0d1c55f4799825a5632283c1c10a0d047e0f4811e8b7f16fcab446df852e284a1fec46507f915ae440856a8a6f00dc36f452b8b7214aa08ec53702391e369f0897a84ef163413b471d8ac2222a11ec23d1b551ae635c882c882f1c743c643bf877e00120bec17d082d0df61be87988d8b1ecc36242dd85ba220600380168ac3552400b40978436025a1b9c37d0ac103b61b980ec831f1ea40c746ed8dda544a43ad5f72bd521c6516904690d31fec5e2485d81120a5ca1f802d066b05dc19a48599eda3dbc7a78f7111a63d7218dc007002e0c6a420c01509ed20a65b781fb10522d22408c811205d0e9e00983a68697311460c834b16090bd617b82f5110120be4eb836685e7288410382f2902b05ec49b451d85ea258224bc51d092e21022c2c55509c50cd6070858506691fce082810e81df1f2c5c280ef16e508f6000823d1aa11fae5738b8b06962dca3f3c12f26861e3c2af47a18f424b74484458584f22304199422d845a098a2b9c98726f514662b98c0689eb1e4c27a450f8d6e138a18ec519241d0c6e4468a068613024414442ed9dce3f3411f8f768423143c26041f795fe30541a58c2c800f02ac00387eb00f655cc93980c3018a24143cf41eb92fe0712003c1eb0436000417e800703ee07c417687eb04ae0964186927325da1a5c3fb8d6b018e1f9ca1383170f5e1ed4054892505a60c720fbc1eb0f6e07dc176821104ae0964184831b25da0c5c98f42ed8436000402a92ed0ed108460fb936f0f6e07ac103821104aa4b6433880c725120bb42c24211843600048bc890b0fee08423f7c91b107907ae3f78007262207ac5a147ef83e20bf400387f30fd6097418687ef259217b41068bad17522e9c0f38ba31126543a3f9c7eb00f6098a3f5c1eb000e2d0a3edcbb30fe62e9a3ddc87105950bfe17f8bac863b2bcc5e88bcb2a622f020f5c23b03d60c743dd85df1a321f6a040cd1903e202023edc21b000207c497680808f7707c40f587ef000e4b2444991c48c57)))) (q (q (ReplayFast.packedGroup 6 0x333238dc8ff0cb2597447f801714f6171c11d865b051601d403c86f726f62aa414c8367260e20d438d4a7b91fe196417e835111fe196c145814d02b20c3453d87e094ab066c0c982be8c1729543058f8d0b5e3e22191c2e90646071256ac9af08a5196647f81590cb12a8e56a8aa308ca310256ac46708c62a82568cf7712c64162564d05312c63dc2461c6af11fe0e2c0a6828b1186222437d8ac91c0e49fc7b948c38516230a3f0cad10fc109d613a82b28cb302ac32c4993a172258c7c24935805a26bcb48465991fe015c32d865926f627dc38283d08cb3264414588ff0cb6191c32c814d2c261f8456889932c6a005423a84bd126a2adc1e289a493270c3453d499193262642568cad1041a1bc482f8ef31ef92b4682d8f3f213a11ec8114991a0f626448294acf972241ea55ed06b2cae3bb24ced16713392ad653f942691ff23fc55a8abc959b1774ae24acb8db62ffa564cf231c0e3cc255fc25924892af6ae788fe956b1704b214a7f88a229fa1e6d655019e034c1e6471d8e3a4c1c1594a7f94fe5a042c5951a95673df47e9823f1dd901fe841905300fe41e207bc0f726852ac600a8d7093f71cec3a289fa95271cec3a2855a80c7018c01648ff9526310c47f47bba88218bc15887ba91ff0a740558a930cb618a454d80b319f6309c6168c290bee2bfc29388fe856714ec15947338e663362557ca7f25f52ab68ec82b8955702cc0fb4aa983ee266a553cf6b20b6093476d4a9d813a02b40164a95813a02b454a4a9381662a4a54ac1e9121e272a549c65b053a0a2c445c1f711150cf66048c15067a2bfa548c263061a509a4a5c94b054d2a2e6168c15184e54c457f4a89889e1134068960a950f3df49d1905e94ff1144b40871d2c7e0aca53ecf712746414a29bcea11db63b5429b8eec94f7491c8d284bc94f33dc483f824d1dc129de29d914a94eb1694246496998422a6c60a896918511eae97d82311f42016422a45198f561464a024a7194ea2e1c2348b8494cf17dc3b9910a94cb1cb438c40c1843a03024d7c0cd135d298e02c845288e325242384a61818a24121d0c77d07410a9e153831088e30f142384a5f9b6a37441f883ef1a2d296e52684e294b32a6c2348c2694af10249324a558c1616f42d990e894a745ac18841eb8ef61e0c3c581ea94a3041cae648c3937a2e444614a4d8f061e2c3c781ea947f048491649ed947e2d0a3ecc90f245918d63ec8634907f08cc04b87170436000411982311362025c00d801d107d0d061a0834d18cd20a62c386328fd722fc916426593da09923e2c01b296118ee592845f163d03be3f580ee87a70f4c31d8c7b069a2c6231dc349068e2cf2132ca510c9e29443298a511052099450f8ea5149a01743fb842b0f8a48ec28d95cf0c751f160038c33029604fcacd87c50ab929464148696949f2dcc5c58b8514ea2d2450a8b7e949b20a4ab74a4b841a30641808c00948f13ec37f4a0f941e4b321edd0591dce0f6c8324a0b94161882388c7110eb11a2e345810f009a03340164a458d16043c046802c93db07a4003801713d924be3d7892e80c7215c031483b9296469a414ca1f1052469c37385db05ba1a92414c25f055220a47b390291dae52047df434b8696119441d4a3590ae48b2355c08d0d55288e1068bfd06023052509c01529b927b609088bf02b522a609f855d8ab230ca07ec0fd0ab91f3e45487ce93bf1ca4152492f800e005c497487990f21a624e8c96d231d26068148f6703f64e8a472c88d0d31233600e80d502010cde1968336868b2bcc1a28bbc9127413c826872920910a96152890283a73b847b8907f03a6414a414d02910523b5a43cd16121ad20ee5338a98905b50445118da490530fb481748278c2235e2334c66918e120863eb88288fb345f41d842a5a2fa0a92399c525199d1c8e858931b1f011b3629387328d1b1d5497f46618d9e1b442d4463b97062b9c5b98763171516164c085a901ee1612318c5c5249917463388892887b4934410426f94822d7a0f7c5b904de0852036ce7100b5017602e806c836317d45ef405d80ba06c40f785d102c25a0c05f805d072e0694216843d1fd614345c445d180ba210c30441ef80ba07d40b1812b1486481c3ce81b102c239741cb83ab03f62614aff81ef16de0fecaec41ef80ba0e5c30487b50c7607bc41d836c866f188c3914243970e18c45c541db812e209a0d8ca43240e01740fa879d23ee038443c81db036210c47f58b6f13da409a0d8c0e10361076e070805d0362210c346418bad021b3202ec05d00db090c5a1405d8316076c0368161024210f402e89fe83b701b40ed9227025a0aa4097824304db2e4481941db82c20484036805d04860cdc07081db00da062c3a2873b0b8e1b3c13682a90c8616a44a58097234d09b60b08a43204e09b44f64337841a2b8c5ae83471245076e0b0812100da0174121836d119a076c491820c83b701b40b0812106da03840c5805d048637942e3924726f612d450e870521760aa44cc406d84862d0c0b0812103b60cdc0c593cd0e821ecc0f991cd00ba397412192070ba201b47848b5e866f07cc0b1812b0316058400389c31031076e0f981db0f66470a0edca1f031658f49e6833903e6058c09591cd00ba090c2e8866107a23c220c5c1610242062a0d8c8792ba9062e19b818b1496) (ReplayFast.packedGroup 6 0x429c2d186d6803305f403d800f097601dc0a0831114f60b541c9847f09020efc00c8d1106fa081c49b809902f60d8a1dfc1f104160b4419087ee872707c42a0872500f601ac00784bb000e11b42fb8773223a3d2c7d38393214d05fe00383be82fb01ec035800f097607c4003817d061638440bf847d2352145429084eb0f9914562fb909489d70dbc01284f12c222db20bfce1100f6001c3b985f7211d05f603d806b001e12ec03b814105fa07c41888a7b06ce0b54275858b0b2607e40bf848102fa477a275c00f09760d9c16a807b00d614a40bf848109d6166c10385a11c3513ae39c836c82ff12ec0bf800708da02f4810417f82fe0bea236c20b05f651d21ffc0e5013621ec040810303010bee0f88485123224da0bec8150d1502060728559048d003e05482fb000e172c25484b5001e058403d8187095e12741d484cd03e2057c0b0807b0a5204bc0e881c700ee019435f800713ee1b4c04091b7077e05f41ff8f5716ce1b345b643bf8ee61a7217dc0070b9612a425a800f02c201ec0c3852905f505f6097883909de05f442b42fb83e2057c096812f02c201ec00382a90bee1dcc85a4187ac4a0efa007c0a9001d03d60bd846c817b0dbc3e68a59017a158c2758656801f12a425a818701ea172c3698705095212bc24e84b50a52001c2e586d30d5a169417e86bf07520bec032807300ee003c3b983fe89df1f3429093a709de33245998cbe87ff1a743e6852106de0ffc2b142fb8b961b4c2d286e881eb02a425484b501ea061e03d820f00f649ca07ac2fb01ea07c42548541095e12740038609030e1454529908d212a2e443f285f30be91a7630485f72231061e17d80f503e212a42a0849d096a145452987730d7e001c30485f7041a31045b38b0518323d2c0c395f28a2b172c25a849d095207c42a082fb01ea1ecc00384af0d3a14523f2cc9f198e13bc66a45f58bea3282374c1f1076e272a34ec1f113921dcc71a90e7025e4f4452d86e92932015c208869c8a2b18242fb8c3d084a43ca17dc4af093a1c54212851481eb07c425485410d9e12bc24e84b5000e0edc07a830b061e53dc40980070bee08347a691171f52446407994d909da1f9444882fb27fa42a2409c007096a127425784a90d9e07c42a083b701ea53dc187830b0bee083440984f1184a148c57f48139e9644547d380f329b21f9444882fb214e5274212910085f7253c16640f583e2001c409814100e601ec035831114a60b5417d85f70ee63d2c88a8fa7214e2794a6c91e101e90bee188820b05ca0ba4072837b05f51c065c1852315cd0ffe23185f107fe1c02558c5231729204e0f8820f241a05743ce8129059e0c4411d843115622b647a48fa5223627944094ad983e24f4441c89ca956307c42cf89cb8136272a0ecc1cf021626ba07ec1d901f92aae76a8ea108f63bb2550ca5108691bee37d8f6b0b66416a54fc0230902143a092d1df0249260e11193208f0f260c3c3493d802e00b449e80b4910f221c7b58f3121ba406a443d31b110e3df2544d07721321404845499fa566267c15a4a298f5e28a2524cb2f167a117c5374a299a8e1a6a4f8d4e11759221e98d88871e4524ae495820c849741fc7b8824b205d25fe1068a4917cd0cd632982ca8513008c19a828881b7078c97380da92572a842768a9e8fa30aac495400b8fa2002c037493d92de042a30fca4d189109de2b082768a27187c54440938126144a170c20b05c12456104893c90bb005c0038a288703170c1c0473384122172123c379048d18b61038914892f1e2c31644138826125a1cdc74913e100263db800886a30d4477f402187360082290c73316762d042908b388e472adc39142ff85fe25fc3c347338e66149c2918cd2936b06a40b78175091925fe4c182fe8d4312f44bf9415282626bc350802c80ff01fc7b846bd936a410a2dfc5bf180e1af45d34aa9aa56289a544c2af2a8514ee29d88e9229529363bd8a4c94d307945344a6783aa1e4c8a94a59804a30ea4ddd153089e19dc1e841098d76042442049699546296461448ff9a3641e23d5c0550b9d1d8689c87610f550d2e1a581f68e37096412b830d22aa2a4438d48c3a2aa4bec54448afa0d60f847764841935e25248a94835a1061cb483e471b889a113c02c90e4840b081480e46e3a1063b847b88fc70b7a131a32ccd5d0dc5157e983836683db07b4229438d88620b2e47f94f901561c6c47f883506160ddc0ac81410cb2196c00b88af071a0b2c2e38de526f627dc2af94d32bba230a165c8ff02b21964aee88ff0e36054c41a8377061622bc1a782cb02b2053414587e08597565442082ca915f23fc38d865902b220d40a983950ef64d0c8fa830b115e57745af87732c2122be02a8231272e2adc5334835815620d42e3871b0cb622bc32386f7002e171c4a5c94b062122be55489bb11fe20d432d896913ee22ba4b4c299067218a42288968955323fc0ac86592bb926ee32c865b13760a6c059842b03ee01c24ddc71b11fe015401d807c906b23fc0ac86592bba23fc0ac8835029a0a2c4dd87e112fe1ce253dc37b062120d614e871b11fe056432c865b051620d4aee828b1556266a41ac159029a01541af883500fa165c558499bab7e266a41ac159029a0154a2395dd0fc11c6e18788ff00f629ec47f865b0e36171c0a681590a96)) (q (ReplayFast.packedGroup 6 0x264070895b001e13fc27d84e9013207c417e8145061e0294003802701d2032422c40a585fa201405280bd25da267445e40a5800e029444a8805238e4bb4a68899d243e16fc45e40a584c62a9477f4099801e001c04c80c30236031c039807b029e035c14b80a51102166c2c98605132205ea06bc0c3018e01ec09d814f01ca01cc04c800f03e2035c1bb84cd0a2e13241d582b706d626445c9897301e9035e003836306f202042cd85930c0a26440bb40c78156030c04c81f101ae0ddc063840b1486058c903805d075648244ab84cd04be1de4177836a818f0264007800709fe031c3048187017e2d7a0c3c0070c123bfc471913906322d9c2fb8b690a06118c87040d783e20264061811b0246003c00380c70c120aa4ae480e9017e25cc48d40c78132030c08d81232ae627d2061c0ab013207c40fd80c3030e49ec3be84cd072e01ec28b8073001e094c0af8129018e07c40af81c700f626440728077000e035c1b5832527da0f5c5c9879684a702640f881fb0186061c266807b0a2e039403b807306d60c8407341fb89f604bc0af40c3801e061c05580c300ee10ac072807306da0d8c3aa87510d1a039c25f8767005229d20c3c0990f3e49ca0bdcb9312e5026e0f8815f038e04a4129809b126d031ea0e89a70b361222061c09903e2001c1b6836325c20de4061807700f6039406385d5064a20f413640c7818601ec072807700e60d8c04c81f1000e071c49d80f502be166c2c98603055207ec0c340c3813248ec129895a8133003c0f880070186031c09e812302360534661817b25da03a4a7b91670132246a0bdc0c70186330c0f8813d0ab2046c0918007001e0b2c1b6836302f60aec1be8d9d2cc50aee063814d25d9031e003800f01860b2c0f880c706ee0aec0ac80e50d1a0bfc43d42bb8186031c31481f111be4bb40f0820f24e507861878377001e07c400384e909fe0514a7b899d06fa459c77f89b1252a2e145bf8b5715ce2e1c22e81e10cc9031e003800f01860b2c06381590575031e9768007001e030c16581f106da20143aa87510d1a12fc0a291a506fa15646ce82a2818702ac0078007077e072406180c50192039406381230886241410482a3061e226404cd5750131031e1df81d5039e07c407288df039205744ce80c9018e030c007800708da0c3ca7b89b11dfe4a545af446d83aa07241b1836d0a9210d44e082a3234a4f0425f841f21ae1d242ca8a0a877f003c0f8800724e601cc03d8141029a20142ac887b02b20c44a7b83bf06d61fcc12343bf86a6152455088ee8727309c60a8c2517522bfc2918e7886e74ffc1e68a9084db4fb430482a9172609b21a2c7870fb50d061a2834116560d0c5874345868a2f42192c1f10f3a0c941b941b1a8662764aa681b085ff001c4e182fe830f0d8c0c380e685ff03d41b542bb8d1a0db20bbc6c312e502f63b982fe81330c3c2b3965280331e0c3bc89d2801f02a4003800f00320aec03d8099017a0e4c0398819000e01ec04c807703e2026c0bb4393840e2e4c4bd417782be0c8442b40bd8156001c00c82bb00f60264190807301ca10c403b81f10136091c0168177017a4fbc0804321840e2e4c4b3417781360ed415d84fb084a01cc07289bb092212ac0a184ff094610c4003807b013201dc00c800f03e2091c016810b0642165405e8025260a169c17b81772486146422c9042817b2e4c93380bc864301ec0038da505e600945c980bc830b49240c282f285f71c042318ab115d50aee0f88019145e08ba129c20904160a8c070422f82c612ac0ad41f98ff60d241a38b40803302a400c41878d8625920bfc5cd02fe06a40e58a2682ff06543ce82cc80330064091811b03e20534074891b01c2001c8e380c90cfa02ec2cd82090186031417092ed02a212c40fc849f01ae02ac1e782a321ce0c2c18794f70ace25ac4bc897710721e5c435897282fb3ba41f2906682f70de410583211236075a00cc01902b2010c49692ed03e2471c0748491028a001c0bd823b0c124a5410389b12c76246a0bdc01902b207c427d80e90192471c27f817d06160c3c0bd417d803213ec24884ff0946003c0ac81f101d205f40038431019213a417e80ab0ebe0bfc22c817e82fb056449681f1028a4bb44ce843109d20bf40c380ab0672001c06b836d02fa36343cb418783e2056407480c9028a24b42ac8431238e001c117889501560a140c3422f861a07c407480c90862010c976800704c6081c48d810b0dbe061e22c86a682ef26241b683631b1a0c940bb822f057505fe7a38ef9219e3e1486290c9219a00bc129417d932a05f45cc8b77172e1ef42f8877082fb2b94a708b7516f6223ca4a417b89062d7a05ec5f72bb22d0a00cc1f10032083c0744019885e006204cc5c5030d009603d802481233dd480f86c11e7500969f6923311020df42ca8a008033003c25d807b00ee05040f8800700d60064070809106ee0c2c70882fb234a00943b98481077d009634e80250131024600c80e100f6003c25d814105fa0c4453d82d501220e4c05e409180f601dc0f8848123be246c49b883d02f6024453f86ec817b003c25d80e105f601ec2948007017a05fa00cc07b00d6003c25d807703e2001c0be87250a8200641bb86c523b602643b9847d090214542cf83bf923624dc043883c813317dc88e8f4b1f4e) (q (ReplayFast.packedGroup 6 0x54412e81cb1e060d02151c00104360a8c6e8815104c10a8e25a8d511b6a15541bd912f09d2157c52f81cb267221943e9800103a20de41bb8f03074a0cf467b41cba822072c1bb81a10545157e000821b029a09822aac23b051612d46da89631aa115062d4822b107514de0788189022b00dc08a45298b8e0c8454945218b8216221a6c7930efa1e2c34789dc8687414c3338f3686770d0c60f8bb30676304a1a1c725174a0d0c1a48c068577481415d8886811b02341a644eb82f60b3a095c2bd0256003c00b8a9489bf003c00b88be87f30f349cb4211abfe0b64aec83f914e107ae057893c826f4ddc48840f78f4e0c14a834093908603dc04984eb0d221a3c2e08007002e15ac31f8555042207ac09b84de842303dc04985fd0d1e01b411d8773086226da07bc5c1012613ac3478691000e005c2fe86190b5215542a885908127194c04940c18382073c0af4093886213ac348868f0b82001c00b864f0c7e1454060817b012603dc01e845d075d024e00380c1074e05ec275863f0a2a193c34780170422053401e8121028e24141ba8a1f08ba58e43e7836d00aa19ac04980708423001c060817b09d618fc28a864f08621a4434785c1002e03de4f582dd0bba1f9c4e28210818313ac31f85150c9e10c42e08e552bfa31a416e85df085610cc0038f512d0e148400b87070f0603dc0604521abf6208483d40c1ad0e3d440038017172222ac8e282ed0aca32846478ca3190a1e6c36c851714261f343b396750f322fcc0608c548a2f048445f82bc8a2b1a4450d451387ba0fdc76e44eb8862201209bc5dd00da04dc2c244cd8bfa099a264c2590d8d120e2ee853488ff0fc498d41118312044223ec609249a0992237c5bd0062092410b446d8ea22732231c01703d91176007963488870154205c03b00f90ffe0a5800f11510616096818487d700eca7d83a7116e13da1ebc1a1029204f42ae43d18ef61edc15343c18102273a08cc119275d0efe82990811e6e41b401b917e87571dec3f643a38e8e1cf42a88a3887274e441d1437d809208fc0fc4361839205bc4cb434da6ce144c0e2406995022ea40348b4286830de42df8dae84d700f40af41e583ca44f20ddc26b03750cde1a28922864b163c2c593e486431ebc2e1873b0c7a1a3c45c8a3886331a041f5863485ff46949e0935e85f7241410742efa64259ba15dc439240a14dc39391d08503289c168802301a9095612c825484db09b43d4953684db2e5c3d18b9884a72e7c40b8b42818b03141b64247a052258c7b3407d801e01f2121d0571c0e3dd210ec1a10082022414b8201801e02d20fec1c505d218ba0fcc031285907c6397863883c316a44b88da4830f509c531823882fb2f345428469179505ee00a801d00f9035602880d481233f2c048908e82ef0f1430f41678ed209520b1c54f0ebd040614282810c4652fa07acc2715fe30546f58c2481cf10c476040e583f231fc1a68b1a8193172416540c78dbe2ad2053c17d07c6029a062c2970abd02f63968201213d02a684b872b213102961e083370389026e28083608133243c0af40818efa1e143ac407b855209bc0c58efe80ef280c133407393e643aa012c42b2afa454a00fc20700c200b2007c0a9000e007c03d8609003e0394012812d03e20dec2ac808100e614a4007407380ee01cc1bd81f101f2081c04c400f801e007c0408991004a07c4072879d02ce04b41bd830b0136081c4a180ab0725026e055830b03e203943ce816700ee01cc096837b0ab2026cb0886c3005a374c3b9409b80f62d244b98ae7170a2dcc4a187011cf1020600f80e5004a04b40f8837b0ab205640408099040e007c07281f100e60094096837b0ab201dc01681010b4e250c27f879d0156059c1c9409980f60b540f889f9172607f449b4081803e056401284fb0f86003cae3401f81560204003860901020094096800f0132166c10385a10b26007c10586c305e6344417e83d106a22d7a04cc0bd010200940f8812d02ba13fc274964b05fa237c2b6837b0ab2003c04c809b05ca2a9477f91c725da515c15180c9018d026e00392952b9e11bc4cc8b8716e62e1422e94ab05f64bb49748b7e813303149394081804a04b40f8837b0ab20c3450682df120a08a412f4025800e029403d860901560294072807700e6026407081f10102022412388570049020604c80a5010215d403d807301c2003c0f8888101ce264404d8905027615645c9837918ba36ba04dc0a501ce026404085750135039e04c80a5010215d403d80e500ee01cc070800f09f6039c07a95c716de316c81340f59102269c21595d517262d0a040c0a501ca01cc04c80e103e205040408089048e02ac012c02524cd02060078099000e0204165829e810302940a68159013203840078081100a03d4a474081814a01ec0078159132222040a08073013203840f888052baa02044cd8c5b265a0d0207ac14101ca01cc0f8894307fd029605580a5013203840f88a2f24e624b40ae855914c103a610e8c0081af3da481e862b2635032662d922b0f9d031e7978f69207a1c3c80c40c39242411a052c09901c2029405ec123023627d2052c09901c2256c00380a50c12003c40284fb013207c418880bd265a471c97689b103c24a541218b48817b02940a280070c12003c40284fb03e24bb44ce8efe814b) (ReplayFast.packedGroup 6 0x12a46e884af093a15e4271816c81cf0974035400181ce372ca0a8001049e07546e881b71b56086c3c7837702b2098c15340e7800235441278ddd0482039c9fd8d28849f35440738d290b7a093a0eacd5101ce34a42de81d51bba093e12783bb08b6372ca0a85ad1b4d093e402823b00d619ca0eacd5101ce34a401a800104822374404845b118e372ca0b94151b4d06de40282fd049e37740db806b05ae14e20dbc8050b8a000410d879303aa1e0412f800502d206da29cc2fd100a07440e1806b02b5093e402824f096a14e2127c53905fa20140e881c3049d14e6a268de88a6301d403c802c8a23293428744ed89da58820efc1df1cad142e39585b50aa513d6075802c8843024c30443c9a43a27043e3895087470f24792802f1d6506ce21085ff074606ca22fc01d002a01f2005c03507764fe4005880a849309249fc445b901600d43f4408d83aa02321ffc0e707fd0f5e07383d682cf1e3c0b34459802a2a7a210c009125d04a63da9160823304a408c437180b21f42064c64d019102d602080b50332039c365436f83ce003c5344369839227821a7c36f0a150cfe39994d08607003c28842098412291215dc5610a750a16a2187ba8213082c084425381ce1572036c5dd00d906ce070871082d31a6c004869881db07d43b640e9984e308422c845f146103663558284817358b400380170f5e1d5c3678872814f029c784400385761a5c15d87b70d3219b4352937900060d3c2eb80b122c20ddc0f980b9025e1564003801709f62a7c9be93430302013205cce8126f21edc9888a1f08b6000c1a785d7052e03b42f682bb06720bf4948820d000e02e406c865f0d3103661068acb01d2155c06c40ed8ce206cc4cf40e998162c0461b83710e1605a429c40d9841a1e6c06c8b5b17f230345f184ed06050366106879b15960dc438593e90eee23dc4158703172224ac4bf84ed01d2244a05ccc4516da301461d87a509da0c0c8cb8bea80572124613400388b6083415d93110f6e4de47408a1f06ee001c0158c692cfa4a2c1b48699232e000c4f3833f05fa55541eb83eb11a257fc1f68b5f17ca2a6c5fe8ab323a202e406c80ed0a6100ae1068e811746001c5409311168607cc0348ba900562eb4b35915104a63af421093d288b74de498887b706ee283c15d87b706d7533c34c436998d21edc00380170b8a239206ac0d509e90aee3299379143e4c4422d83770a2a1d0474086b9012605442108c6923fe1edc1b48e590b8249342bd836b030610c4af182ba8af74c449bc845b06ee14543a0820d012610843db83691cb218a400391350e4215ec21895e28af730b454d8aff175225f4612445ba63e0da6347836908664aba1b4c57b1d024c4419f866f0f6e19fc2c28fc720fe3dc4218845b06d2414a2c2c007104115ee7409311067e19bc336878b143e15ec2109611108653cc3b9457b8f6e3a049889295067e1a6a26bc4d7079915d628c881c8adb5914133456ba25616a411582ce8abf17740049252899b138c27085e5079d0f2601880351d450e1e05e8677041e454a0d6c1ad0f4a1e9c63841ad99421eb463940bd8cee454c066844d078a0f242ee85e9070e166c2cb81ad0abe05340ac856b26fe00ec05e802d00fa264421784cd11cd15ae0a6815926fe10cc4af82108abf19dc8a981c1039211342ee85e9070e299c130855e86874fe42818f44835b19dc8a981c1039211341c38a67035a0d0c2afc03b09ed06b633b844d078a11d40ac8387079217742cb858b035a1b4c5148969116506b633b8387089a0f2401d807d0bd217942fc859b22a6033401683c508ea05640a6828b039e07042ee855f085e46f40d684bb28ea25a432c455f93221a843f043438bd2177413042118866239a05ec3c5079217742f4855f0cee166c2ca869701665a4ca6880af005a0d0c212842f22a602f447384cd0b9e4a542b291dd042113362c58425085e06b42cb826304c205648ee856728ea133425d83590da5159e3b980908687166c1e485dd016619dcb4980af12de00b4075855f0b2a534434b81831b8207a445f91dd121e20140878343089205f421a81a72ba9159694a82631691158eacf8a7c8abf4c842f493968aab00fc03e452791ea01f2266c30d05991186130809724f1116e34d866f0fa90026219800886f7146445e433da0a6140c7b840098ad6193c1bd86530d1e1a44218833d001225741b683451b5d0cf6329833d012510f682c85031eed0dee34786910ad60484218837a8753225c22d8465185d0dee402895c86f32e9c35a89f08683170421e433d81ce04841ff42b78f0a436486b4239a5660adc2668238836b149c51940bd802e039c0e081cf010a0344487855c8153224c05e80a881873f0476c80491db2413481e80c30b6e06d2151c72b207108f62718a530ef649a20e5c9470dc1039e6a880e71b6a140c339814d0479039e007833d0546072c2128de907521e243c981d50f02039c217945d1b8a454c6eb872908c10cf63c081c30af50b5e0e881c328150a8e3c987810d360b5c04982a285af000410d814f0956054413242a38f261e0434c41cb83960b5c1518daa85af072c1bd837705510a8e1bd912f0002086c3c78377054d072e151855528220dec897800106f2072c6d58d951b4e36bc18a82d713fa2ed2151c2a30aaa0dec89781d106ee))))) (q (q (q (ReplayFast.packedGroup 6 0x44413591ca8b1f023c07145898c1241fa2bdc05715a914b62a78d8c872b0c641ca41df8f4e14b40ef45298ea2038429445798f6253a469c4577802e284c23c8935079d15a605e941d1ea1000600088a08abb000443e4239800208e2294c0010a51023e000808e8ab7000452a455980021aaa190c00106411456000851483c300040f041fd800207f22aac001142101de00080768647000419140fd800203f22a9c0010c9115460008a568a1700044fd419f8002067a104c001041113de000868a83b700040ed44f58002289a00cc001003113ae0008a0689330004310445d800226fa22bc001126103e600080f8889f00043a1439b80020e6a204c00113650fd600089c487d700042ea43e3800227a21efc00112990f760008952872b00044c54375800226c218cc0010ed10c56000862c809b000402642e98002178216dc0010cf10b1e000862e857f000430a42b38002174a157c0010ad10a6e000855a851b00042ac42818002154213ec00109ed09de000883c84eb000420441038002040a138c00106e9091600082be8443000411041d78002075a0e2c0010389043e000810e84831ed4076423d80021ebc38a8408840700040038017231e088433041f183e2115c33441f18cd21194ad441b380ae102a0cbc2c70b51062600089ef00462332006c001001902962a990428027004c05241538f6e05a2088c00103d20f7a052c02304e901f600085fd0012001c00b87af044206ca01fc07d004202947bc95d9007e381c444403f84764a545c9803f00421174833807d1ffe3f3c0ac9611084a41ccacf890911a5029603e80211ffe3f3c11d929517260564b0880a520b600fc22e90672b3e0f74469842320e5029611d9295001e0294000829d07d502960108f7900fa57bc703402184764a540078b93007601f40c481592c220294adf811111120fbcb1a819700420a342158858804300040cb807d252a00ec11d800f02f60accb1a80a502221bec5c981592c2222241f78579006e0ec4432880d10b61efc40f95bf0312080c0a994291e9e3db4a4b843708563dbc309827100420c4c18a869f05023d920cbc00104764a545c981530076003c27b80a502221bec0ac961111120fbc2bc80370762217c46a95bf114201f40c4892522420a7c308937f03e2065c48041118862000494a803b047611740078b93114201f40a6829f26fe10bc21291dd11ce567c2278552814b4a545c981592c22054c0888431014904460009295001e2e4c450803b0af20564b088141002e222437d83ef0222060c503866700a213d2088c001252a2e4c00788a100fa06249bf829d124a184408841899f6209047ae411180024a540078b9311424dfc14e892505161bec4448579006e0c64acf40a5885e567c2bb89250d2e24041fa88c480fb000411d9295001e062403e823d1fd101f603e80a5031216bc94a8b9302b25844378803b0af2003c088888907de49b4393872b0306249414d9158822301f4052929517260564b0881890de215e421889250e5616044789201022210bc480418997261624adf8189213648bc21893212b3e0cbc23a80e8847b0a5c1f541898af23de401a807d014a0a4c8ca8809100e231c46a850a814b3df44d0909c80fb15e403e8035014904de01f845c80fb4a545c98f79026e162411d800f02b2584401d807d07c658d47b6407dab7e4a5401d823b17260564b08800f2c6a01f47b681891ed6109424e8f6f21ce3dccacf80530edd06262bc872724fe06247b98499120104de2f7820c814b000409b80a50b1256fc94a8b9305b60904122823d245e0752122c28b05264e2c84d423d8b1256fc2bc8219101648044318111120212bc2bc9295048a222499c811306a203ac6704137800202942c495bf252a2e4c16d85791e9e3f3c01a85b3047a08644059201022204dc48080f309323f2211ec28b05264e2c7e841378af253647a7411d8a3204dc1a240a58b1256fc2bc823b172609141ca84af11121bec13b858b0b8e0294106855506220a9c68887830f164f3c55682b906a207245df8727066603c40c18b070be6408a052c2770b1e162c11d9295172615e42c48395095e222437d95bf001e0914052830b09d50296257814102a6056418882e904fa02943a38499047a2ab41a8811d04e6590208ed4870a3203ac2ae40a580020714196873d290e146408e80a484fb00041578aa884ef00041ca8589172608ec007801704ee1ac437b88e9265a1d1c39e89ab062109de1ca85892b7e2e4c11d800f002e15544a5827704fa37942a685be8aab4c84007800323ea15ea1cac589252a08ec5c98153001e005c01d85910b960e5400e85548b23162411d92950af22404adf8189048a003c444817b0df633841a88726872b1e341ad878b0efa1ac41ca82a68b130a5c94a823b001e161600083ea8af72adcacf4579a52a2e4c0a688231e7d07d60fa89268abb060c333455780060c421ead043207e0f5481e4553853e57541cf453b8cde4e5c51e453989520582263c17d2a4e2a3206cc00101b1116e03a815a86ef09cc38e406d8cde01b47a8432fab9e05644c8413784e60cbc0e4813685af010c212801f089d093e03a80790ff1086e83f902f289a420a0eac5b90b66426a0e8c23b0b562e4a0e1c5bd001506de2dc84c6800300046f4880503a21e040e1878f041a) (ReplayFast.packedGroup 6 0x477437785e704c605642b34139861a050409786ff0dde179c13140cb810206540d080250e7e1d241ac81e9001e005c0c180cb038a04e4275879d04ee0574044808b158e189c23085db0b45057639f8749038a0a0442b803b0dfe099a09cc73f0e920714140823b002e1c940e780850f3e057c22d8079095200b409c815d04c2176c2d1839b0c1a124c33f8163031e140c798905d20aa16e4943418f9ef60a947b5416382c628ac7b54163807200d4798415d812e088c377828509aa20ca09cc45b02be1cfc3a482bf22c20e6c130846105e2124c41940cb810206540d080250a9e07a400780cb039e057c22d84a90272112c15f41398ce20ac45f88260819706ec040c1210a9e239c91a8591246e0bf40f4815d035205bc0128173290e05c49ad80b3001e005c46f84a90196088444a8263154a02bc4b78081020257541a88ba8819707a42a788e7246a16440d48025001e005c33080af02e225bc1b0822c811b098c0a0814d11ce16441314081844a01d41314025a5a6153c012407d81020eac03e40258272193c09c8431011a032c09c81e7004a476c21f4025811a003c9028139004a08ec8ee8183110e2a8c11d818e8273058c3af924306b204e40c991db0dc1064e9218025011a003c00b8d8d0ebe069c8ee8725030625a42d54139801e032c00b80251b1a1d7c92181a706b2058c09c9441059a34141304139811a003c00b80251b1a1d7c92181a723ba08ec11b408d813e00940b180cb011a1d7c92181ab001e005c487410385c20bd2046c00f0196058c012801702721d2c0c9819b0e82040c130826707ba0c6404b803d011a0acc32a809f032d040e09c810307c506ae0cd81930ab604d403b41398742032c0d58163004a003c13d813904f6027c10d427b8856113210dc01704c2099ca138aa500c2053c071916a83cf48bc9b141ab8206009411d818f001e477455b418f88620cf2081c025001e005c3d781032ad651f2081c00913a1032e059818f0356079c2a78163004a003c00b91f123ba032c3af8d8d0672040c22882b5229608940e7858309d22adc16c8378820700940b181ab03d2487429e81211b4a16542c6859d043607ec300848d04c244c4081421b801e058c2a781ab01961d7c09081e91b4a09fc0ca81e70dbe490c6c6882d224e10fc00b8043005a133c2488832835707a42a7800f002e05cc9b1835904f606ac0d49127121d032e0128d2f043624fc11380ca843734bc2288163001e477455b959d0435032e0f381e90a9e058c012800f002e24fc8a582250392073c065811f0fb206a403c874b14ee0b1c499883283cf07a42a78163004a003c00b812d161253245d886e70dd6156492181ab0c8a52c20d5c71729c505f6263817d08ca119c5ec41a7889e27444e7407d80fa0f020b1c16306b20a0c8ed81e70356069c6c69243031e0484012800f23ba1c940c1843f23b610942d58ab701a2113425d8e3502b20dca141c1ab031e0484012823b001e477411bc18312d23dc480e8f37144a43720f3c1630377003c00b88bf09d5058e0b181ab8862003c0c78025047647744b4833c831f193c3d78025001e005c0c789d112da524a0c7c7af078242cc34a41398c9e2b32046c00f002e271a012c1210049020e3d78608804b02cc0128083001e005c2c287ea810702340128359001e005c8f880830e961d042e08c992cfa07f4926894a810715340468d8d01061822046c02508d202343d7874b035600940ca819d23e202cc1ac808d0ef61d343d7800f23ba1c940c1921d2802369429e91270b2a167409c91db09ea0aac069803f034616aa09cc13905fa1b8415441398112067419c818f055608dc0dd84eb002a010c1758139091a150a0c7c20d007e0a9c28684e9031d06ee1558314831f26f44ed408d811a11a401283590166003c8f891dd033a069c0ca818f03760c64b0582b10f3906ee0078025011a005c0dd89c708ad06ee2348025034e1a543ab8477035717dcaec418f807e063c6c687570d2a1c1c23b82b516ba2d6c5b481ab16a9063e01f8339002e18a45ae8b6714e62d6c0c781e7127e154c5aa89bd25e62da2046c0250672003c8f891dd011a1e140dd8629033a06541ca803f031f197c5ae8b6714e64e2442a88530fba232c9db818f16c219bc5b441bb8a5a0236234802506b202cc00791f123ba1a6c0dd85b10e2a1c4c2df803f011a0ad45ae8b6716b62d949718b54811b1e0c141808d057116fe059802506b211a400791dd033a06546d2837508a22adc16c45b1a3ba003c059802506b211a434d81bb0a9e1d5a0ddc6290e82115c2d8803f127e2d9c5398b6916b606ec5aa45b18146179c11b87c5134511a6059800f23e22a048ee8bad08d211945d44469841a27b45d68ba7268e2ea2012c0b323e200944f680250166058c314800f23e247745d38a8116862eb48d888531196193c5d784690d0e2ea2012c163001e005c8ee864f117e084401285cd156e34bc35e45ad8c9e2ada2d5cf711e6e23fc84145a7882e29322d2c34903e1168e2e182810b51017e02f801d008206440cc84f687d7021404383ea85d3171c3a2864305d216a22d0c2750c0d0fbe1f785b10761145600485148b3f1ca436b4593841e114a07bc1e301ed0af696a82bc813307a40078017039e014406680988b23003c00b807900ea0442135c12f03d2)) (q (ReplayFast.packedGroup 6 0x2412043c4252bfa572a042c5ff2cce096c04280890472021c044808b010a17fc0048007002e251c959808d154a03b4b33825b0bfa07340e580fd0ef21ebc18d82c506ce146414f95d503fe2ea2043c0890bfe002400380170116251c04292b3010e03b4b33877d111a19bc3ce81bf05ee0b1435881cd07160284a67836d06760292046c0410bfe599c12d8119037e070409c808d0112022c11c91df22d645d4084818a811b01040038017005a03fc266850f011a103209cc0410012001c00b801b00c204c63528764823317fcb33825b239503b60cc81910632001c00b809f121d036e1458139187e2612062c3a901d102ee11d833c8103001c0ac84a5095a02ec04080c507d6066c9bf40c581760024040803b053e17f424984a523aa12a400380170b864e4421a862507024c84337833f051215ea040c0bb000e005c06d80810f5e1b3c0d740818b86001c24980bb00120fac04086d300ea00ec0038017005a4c4406240818076005c0ce81950102091437b81190059036e00385c3017612b4004801700760faca7d937f116e0914040802d0286261c36940bb8b8631a405d86d28197381c81440bb82aa4b342ed866d047a0f0c006800702f60e9c0c0803b04f902de4ac83ed10063b8c750889103b9026e2038f70812f16ec1d9409181124dfa012c00f0ea20092046ca4d0822133203dc63b14d5009601287490d62082c36888e4804b1ac4006802506ae284c167831f04161b4403d842525c2010c24e84a9108245ac55b907b05b21ffa041c44111a257fc02593c480f71b44358800d004a0d5c50982cf08f20d4c18f87530e921cfc105843501161224046809100f619844b08677083e03b40ae407b863e1054208861d1136020c191929500f62602048c7490e7e082c04b82f109321982046c20b09121b4435882cf0e9202341788223093215aa046c39b04c5009600686b105a2284c14b828b059a04c400e8023002a476ca4d94ff0ea6082c392808d0b961094970894702822524012888d057e02442fc830d0136096c29c409b956e3dc4836907920fa42047fc81d5013502462e580252c161474aa98157156e38d401f8ace811b003435882d114260a5c14580230ea63a5416687490e7e082c21a8879011a02440a081fd05e21bac05b91c117264ab40d184110cc102de13085c30779024635882d10ea610d474a80230416187486b86770cc1023635882d1003a008c3a98e950416023404880b721ae252433b84510b8608d42b140b78d620b343a4873f028207f417881651591023635882d1011a024611d8ac8811b05ec56495cf238a170c9224083883e0f7c44a8efe804b0a8405d88e8801b003404680b3004a003c8f891dd03d2153409089b901061cfc389817f1b4a13a4aea89ed15022e9c5d687c11751020e0128083019607a42a68121137205f40bf81410e9202348f8800d0da202e4007801723ba22fc0f482bd032a091401d8065002e0a340af84eb005a0bf418881fd02ce02dc6e9803f012209b445680db11c105fe04691f10242009415e81e90a9a26e4367800d001e005c9ad88e7246a00ec08884f502be53f4188417d8106003401284a91b8213ec249854d0da202e409080b3001e47740c1817d079a24e455b95c720f23cdc344905282fb02cca00854d001a00943688083017207a404680b3001e47740be95d505b206543a489bd03b600fa0bec1b102fa41fa0aecab70b120b640d840cb8a9a003401286d101721b3c09081e9011a02cc007801723e24774392877d2a4225044a495810312057424980cb013e0ada0aec78b024207a415e960f054e22fc0af40cb895213ec55b8a5d2b8e032a041c15d011a020a0aec0250da202342d0400d82ba07a401287510e9e0234007801723e20484367923511ce05fc2e38643001a252a0aec1e9004a171c3a8874f011a47c409086cf03f64d8491a88e7246e057c4da842b0b9a13d401d84a91a5e0aec2a181850551047e39d874506421542046c02501021d443a7808d061a04840cd408d804a02043a8874f02ba4d8c059800f002e02340cb8193044a047c0cdd237246a239c2c8411f917e047a0cbc08d004a02042e3873b0e8a003c00b81a108c102360ae80250102171c3a8873b0e8a1d3c0078017032e066c04681a186420a6a0cdc7450856193c006871b08b9065e9b1802501021d443a780b3001e005c0c98225032e48d447380af0221065e09e811e832753b4abf81cf023e239a0aec0250102171c3a887450e9e02cc0078017245e34bc30d8c470d6224540f08227011a09820a0c7490e7e071209cc1a110e1032e16c83be8103057409c808106b20094065830d281206540d081e9001e005c0c98141061a19ec18b826300f207642ae419382ba04e4065830d01020654012854f03d2003c00b86af032619ec4a483170b96098c225855c832700940ae8139019602040ca81e9001e005c0a0c941061a0c5c131807502820afa0aec139004a2fc40128081027217643c5873f0a9e080a09cc0cb061a02040d080250e7e1d240f48281038a04e40ae8a4719fd05760f48081032a009405980cb0e920a0439f81c50272043c1468359061a50240d0800f02ba064c107826309aa0c640f5419383d20a3418694090342005c03c8075005a120449e415d804a1d24140873f038a0d6418694090342) (q (ReplayFast.packedGroup 6 0x324c05981250201022e00380170012011c270849f010608ec14884a109362744619828b15a21f3403a95fc810703fc020802c80bf011c0048007002e010404581310116001c00b80410d6e011c004805f078e1a9444f802c80bf022c003801700821adc2fe81b9016a0a2c2148425008e17fc004823b29820f3c02f95290d4a57dc56882db26fa1f3203ec8fd0e05019e01286f6808f03ec0338047011a08ec08a850300fa3c8a023c493008d01f6046800900ce3dec2db807d013649fa023c08300ce08ec21e80fd0012041c046807d0476011c16c95ff07da4c6a023c0670012020c21a80fd051617fc2fe8c5f13821a7c0338107011a01f411d931b2bc60f3417784c309a60cf402380b6820f0024046807d0cfe3aa47bd8f7d0066277c2c3812681fb19fc004807d011a03f40838ea91ef63df4019884522fa025a083c0fd01063dda07ec08d0476258a046c0670012023482e40fb808e2812046c08300ce01f42ff80090bfa08ec33f90591ed63b6c2dc8031011a041c07d82150c22201c7f988d50afe1cbc81e829701f9041e11d800900ce020c82c8f6b00fa3b6c018808d0b7217fc2fe828b11a20a4c81e821701fb001c6498f311ed616e482c80170cfe200c40388311122235407e86330e4a124c37b90552036428c8a68525020d03f679885870c1a16a46d286b10d5e0c4c80d90a3058102367b585b9000e19fc82f872903de2344149903d19263cc41dd8809100e231c46a882922d9020e004806700fa03f4214853f000e3d4411d84a5094e0cf42a495e3091e147c27485330a962aec04187b70cd202341a5923e811b328c3b18b24810708ec19e8f512bc601cc003919702d20234aaa8083073d02361458a87011a258c798890720a903f607e84fb085201b208ad0550a063dca083c43b022a3daa07ec5fd020d019e25180fd00ce12ac03e800909221094021823b1dce001c33f8f3d1eee41c484285b90c1e03cc07d843b05161b74109410789f60f2a07ec4a30012425c033c23b001212ac0838119092204a403386bf01f904a6212813880cf11d408c80670e52001c00480170a3e1afc4e8886f0b6a124411d867f0252183431988db11ae203446383bb2c023e62094c5fd0bfe04640338729000e002400b851f0d7e2744437810709221094017867f0b521a7c2da872922da23c4476920111aa044c31980f30c1e43ea033c4910012001c00b851f02321afc4e88067095617fc2fe867f084a203c79b8f391e823cd439485b50c1e14043198c9d11b2119466f4119895210947be84910952041c2558009047603f4004851f0bfa17fc00380170922203c25489d1076e041c255823b0cfe41dc30780fb05160a3c80191590272052a083c4ab00fa12a42488eed1dc608ec7508ea901ab00d406a40678952002403e80671dd6041c03e80670e523bb2083c07d0922019c28f8009000e005c4e881071dc23b8c4379161253a2b5c28084251dbd041e00387b502524b840b48eeb095213e47768a5d0e522b4c76e40678922147c25585ff001217f40038017023212a44e8815d22c212a428f823b000e005c212880f0296019c3948a6f09fe041a033c0070cfe3d0c8419077151200bc0338abb25b641aa0a5c51f000e060c98e814a82bb002400380170a3e046425489d1092212ac2ff85fd0f6a109440781070272052e0a5872921062a2455d414b90de16aa09cc4fb00d9046624884ab0952002411d80fd9e82422401780fc820f06d456b852315b903f67a0909f1ef603561dd880b2402200c448871922d214948b7407d82aa01d403c80810bfe0fac08c80d502d21ed403e40d5800e005c337867101a901f603e825b0012020412e85ff0bfa03f2082ca23152e119452540fd80e60d7403c8075000e005c1f586a50bf2050c0aa814f26220a2c11d80b301fa10a40fd848f0ad2041409c824f2b5e0a5c181810682730a2c11d82bf056a0ddc14b88a7020f14644c9410580f201d400b802d01d60a2c11d8139020a0afc15a8377052e0d0c06281068273005c419824f019603141b381078a323e1207ec07900ea00b40aa814f086a12fc24281fb097e51d424381070b52317c38f95ae80fb0024352825b0bf217b400484e904ba020409c807d02324c4403a807900121a94040825b0bfe17f40038017029603143379321126a069c1b280fd086a270420893070b51052e8ee857906d901f6988800700fa052c49495d514462a5c048846523ba292a0a5c20d174e2a0435a8bb32c920a8c8134139817604660aa814f04ba00140fd84250ad103f61f5950481db42047b8828b05260f5c82140a592de0afa046cf6b1d5214147b64047810a052c988813f095617fcb33825b001208ec0038017051a03b414584a7092a12b4482804704520184052808d048d03b609f814b051a005c1ff80b500b2243a046c8472bbe0f6c55e8e070e52415410f8eda810f146481340858bfe599c12d80090476001c076808d154a0214023801b003a0894114805908f2210c1459207039a021c05295fd0bfe00242fe8007002e10bc25a8425082616644e884ee814b288c7b390391dae16e40fc40878bfe599c12d823b010e02945119032814b17fcb33825b001208ec33f95fd05ae094405280fd0c1e03ec78a83031de103f6433910c814b3c4487683e121f902160038017010a) (ReplayFast.packedGroup 6 0x25e7b8805b20f6126c83e80972102035481784a121061bd4394858111e2218c071849f20a5038e01c890281ab3dc424d80970942420c0a6849f1dc200c483e90810e52016c829887526722194430885f101a231c46a91950b3e14ac821901d0eea3fe204bcf7100b641ec2e08093012e053424f8abf1dc2414c8e2847e812f127c02d9053012617047b880bb2636003c04b40bb847649140b24097802e21d41d78057298211ac283858f22a5016e04b8491017600be0178f37092a025a017c0d5012e00bc24881d2805f038c04b80d51dc200bc0c29163022603c480e86bb041603ac02d8f71012e0354248818e80b7177426996250b52123402d841b00d9038e06a8ee1005e06148b18f7101c6044c078901d2106025c0cb849120a6064c8eb91c50a05065e7b8809701aa3b84830819720fe17140c7d0532bc6063c98d419787ce002a0c7d1a5238a0b9451d4185812e06142499082830b3dc4430880901aa3b840178097077629e48e2863120a613cc43f95e281c7124c04bc0d5012e420c25481d3012e420c25684a91e6e038c0c7409781aa025c7b8818509563cdc1dd823b14f218c48e24185812e1afc0cb81851e6d065e06a8ee11ee211bc0cb4097a0f21a8c4018891012e12ac2518f3720fa1c34212906c812f202c43180d51dc2414c01980968333108c840419782a240ba0c0c5c12ccd03560ac814f030212a40cb806b0476128c24880d520f9065e0c084a921063dc42de814f1e6e40bc83f85470de6202446394b9092241e20cac24b0679064e19e824b1c3e28ea0c8cd5320f1063e0c095e3030a170c829818f1ee1009601280de830b061483c418fa63608ec92691c48313177408a4185a1061114829418182b20cf411d844302c905fe32a80170d9e10ac510416782ce05f60a4813d001e0484329825282cf0e34b1e816302ce27340a8814d02fa0544b41800f12d2410c41a8c2c82fb10c47f54167801e0f5a0b1c5c10229057e9c98ca482bb0dbc2b78b1882970d14400413f80aa491401d890a825b177c08a40778c6e177c68c823b04b6052c03b813f1dae3d9c819903b006216f410b880b10c64a0c81485c5022901de31b85df1a3208ec0a58f2d00ee3d9c81893fb207501de2ef8d1904b618dc0b085df2a0218dc68c81c7037e096c0968077001208ec097800f09fe25a424883f91dde1c8a0a5c14b0012177c29a414b8bbe34620a3c5950b1a045209dc1e90242237a09cc12f09f64cfa099c275022901be01a919900dd013e02783e507b2263206ad07921063dc406a8f368263155427a41298cde58e2063c2e5018d03960728868824f0cdc10641258b82099a08cca8f1505045630380090c01041e21285c52556023a080c5c517b6228c300408f8fbe1132041c4ab002e1714002808f082211ac04186fd08c503fe2ac8a76807700ec33880090a4d03f61f284d081f7003c00b40e38bba030a06dc9a505e5030e29a80092599028e0519139018624e2051c0a3001a20fa061c76106a6030c22880a384660dd419480a28187189450b8327072902e6119803e816f193c4e7958f017102d60048696801716bc126800a81370024131408ba516170c3d7832111c90216007866f007658e203ac9550461017e30d8683050d01460078017025e472c907815f00ae0e9c07140479dd608fc7bd4045807658d2015c05108a90026023823b001200ac82b85031ee900ae015804500be1094206405f808e210c0048007018a41ea022c009008e0214107402d83da164a015c047000e005c12e800500ea017a004c047000e005c00481e9024222fc67f400980561ebc00485ff0bfa001c00b86a502d2559416d402b808a17fc015866f2aee2972015c09b0bfa011404583cb0bfe001c00b861f082e00b4023839d076e002442193910d4a189c271826908e615dc13c820d018a00ac278834e81371094016408b805a011403a80470bfe17f4045842500d9022e00380170c3e198c20e8411120a083c20640758bfa011c0048007002e5074002807500f2185c045893480bf19bc90c84e708a501160238009008a1a949a14045808e210c3b9402d808e210c2ff85fd008e00243b9812f00be01d403c804519fe07a400380172aee187c045802d0832028404683cf2686024424b408d800e005c49a408b800e005c099845929321dec8b0405f8ee64c442ff85fd008e002411d80452246058412c8405241a001c00b87050c3e183402f8de5011612f414591a50e3e0d9c2ba408b86da0d14061405f82c6001c00b867f0e4a152416d818f0972140c26d8fc320ba3b6cafe81b6808b011402f8773010b011c004823b000e19fc8488f7501b63b941218031096a12c484981ef2119017e0038017027601d40a3828d1209011602385ff001208ec00380170cfe017c8488f7501b617ec306860f0c2229348378ffb012a090c24f80450a1d020e01e87950a22015c071405f80be020c042801b24460334206408580be0024042849f093610d2042c0830bfa0024023805f0116138c3bd9161079e007400880852982564c2ff8007002e293424b85a70a2e097c04681bd03ad0236003801709ee060413c8c3e8117071c0df81cf081a0132041c12f00be011c2ff8009000e005c27284970112002402384e50bfe138407f86e5000e005c02f8497010a020c008835b0116)))) (q (q (ReplayFast.packedGroup 6 0x1dc22880d329621d6c1fc405f80ae13a40ac8003072e4f34486800f0e962b143bd963d074e01dc03291a7260a017c2284065801e0e5c001807700ca48cc5c9932114e608345aa8b6716be1194695914503c9015e0ac815500ae470c3dc8f07001e25a40174057801e005c0ac8057019617243d5864710760aa2065c653001e032c0408057077205640078a41055208343fe87c3153213f41fe8c188197182406580572b8e2902065c00f010300bc23a89bc80af10c40ac828b01963d9a029c4ff006a014c221800f007e26f401740538102001c0ac80530cde0744410802e80a710ac20580070ca6193c0408443095213a402b80530bd60a043db803f2b8e293a06fce610f421b6436d8c5681ab1ca484640bb8112565a04bc365001a0d8a041c5bd0b72444a03bcab7000901d617582ab021d01be04d83d080d726f49b9882080b7072413880c080ab328ca558c7480a31b549e785ed03bd013e64a8c8f1902285455c404b8ac2048c482811b01fd01263be90f4807b34149454037a08e409c37c904a806b0204304402b81ca1f3c27883d2804b015c0154023825e01442724005807a3cdc01a9083004a127483c80f3000a41fc7b885b327f200d48418025095e41f424e907900921ac401b800500b641ec1258a79007e04dc172943d00aa0d7ca23906100ea0bfc0118595098a107c61a850120d9012680e803d1e6e3dc40788037004a00d4841805b20f6127483c8049026e418465d946b29b101267b8800520fe00f479b8a7922c900de7b8823b000a41fc2d9803d1e6e00d48418025093a045c83c4005806a420c012803d1e6e012411d8009006e3b84002849d1ee241e407993f90b7206640804037806e41e401a9083093a009201bc065009200dc12f85df205e00f47b88f3701e609242dc81632101012601e802500d600dc02d8160806f009401a9083007a3cdc02d82fd01ce3dc41d1804f255600dc36380770092001c049853b203a420407885b924060094145867505b2410c1b8804309d6456201bc02501ce3b8401a9083009e4aac830804b006e016c01e8f371ee23f1c8e281b700de420414580930a162b12027c05b20f600f479b802501ce3b8401a90830b9608ec12c8fc7031241840278836806f00940738ee1006a420c2e5805b012e41ea012cf71006a420c05d85c3010600f479b9053006e016c01280e322c6044ca2980f120f240748d280d5075e393437e84dd09960be206ad053004a020c05d80352106170c7b880d5263500967b880830176003c00b80352106170c02d803d20a63cdc12e80ed0e1e584c80e802501be410c08f867481db06241d740e39012256406ac23b027e059205dc05b132200f48298f371ee202ec387901c817700f40ca8f7120a6016c83d8f37006e41fc1f78865101a020c01a90830d6202ec01f88dc8177095c22f943c8107074c02d907b007a3cdc770887520a600d48418f7129021c3c7e3901d009202ec81740498d62081c2e182590116491201ac03d1e6e016c7b885bd006a414c024808301aa21d407191c481ab020c024803520a63dc42de803d1e6e016c06a8991007e038e23d927f203a0fcc83c40d5810608ec024803520a63dc42de803d1e6e016c35f80d5267211ec93f8bbf10b6407483c80eb0f7e0eb435d8fc7036641848cf84c31ae10356041823b001e00d402d8045075d020e01a833c809300d419e902f1ee2016c83d86f5006a414c05d8ee1032a059445282d527c621943e487fd060d00d602d907b009200d4073940320fd00d60248f710b7a00f479b803500b641ec35f902f13fe1bd403585c50d52300c004825b077a0642024c03d00b6058402d907b007a3cdc7b88ee1009241fc2e286bf01061b8c04bc3e501a9020e02d907b007a3cdc7b8804920fe00d42ef82590d8e024c03f82d505ca081203fc2330bc60c42024c3fb001500f601e804900b641ec83f94032105012625a8f71007a012402d89912636414a024ca79029a092a01ec09720f23dc402d907b00fe40bc02490830d4616f437a80ed0d923b8447888f3007a003c0418863101a414c99c8959075e08ecb1a40bb87e22752024c049096641f203fc14d1dc2012483e8f7100b641ec03f823b08fe12c4829407f809241f4258804920fa02ec82181a5012e41e425990830d4605347708f7100b641ec829887508fe01fc7799609238a1c941458a2d06da15f40b640bb9ee2012483e84b32106025c83c86a3029a3b8402d80bb22be108484040bb9ee216f4018805b20f623c44798863101a4a0c10c9053085a19d2024c09720f23dc402d804920a6038c05d814d10ea4ce498d8ef3030a08ec82184210ce9061642d88910b86016c83d8025203a32ec06a40bb801e01248298f711c0e02ec33a82d91926410a05dc05b0126038c2e1804920a63dc405d850281c7016c04b80490a3e12da024c09720f23dc402d907b01c6024c25a908301061a8c770803101da40bc2648fc7238a012407e906107ca263c26840fd8bba058a076c5bd0dea4fd423740e381c612d484140e39ee242042dc809720f21ca407188f12c01038e436809720f23dc4840872901063b8410f902f00621714071867f000e03b40f796672389038e04b90791ee2016c0418ee1043e40bc2e2907b09923f1c07e80d583124182041c00f00d6001404180090201) (ReplayFast.packedGroup 6 0x8c007857d2c7a01a4187830b00ee009601889550171008e3428083004600943378152804b07cc8e1877b071e008c03a808b010601fc03595570cba1864012949f08a223ac0b1946f00f2016c46080f9283a544413b405b8182033408192788047022c04180ab00ba003c0f9801702f60e9c8e1877b0efa008c054805b08a502ae0458083015607cc8e1877b0efa008c05484530392290c060812304f902a6a0e92070811022e03f80032c79022600780768107003c2be80f080d717242e385c10c96003c2be806a80ff0a749e64075824a48243db856c80d72644002850d02be2b02034c0930a41017e007896880af25a40024049801214a401e40419ece04f47df403180d60012015c00925f6038a009c0572522004c00c8d6f053e051ca1f86a500620484020800702460534015828b05fa005c001815110ae139402496670b8a57f44454049801231a49458007009257f40ff842f093e1dcc1a580f2809307dc31589988083048c00380170012177497d800310ae052408d82a7065613da018c02b0012006414f8013028e50fc01892ab25f606cc002829f000e0314337916111f60f44188832b05ce0b0c020812b10ea0d2c06b404182ae02c41044031800a001c01880e3018900c635280190026002401883d1054e012434c4031803202cc001802b001231a49458019053e004c0a3943f000e0c441a58791058600c401dcf51018900c617e84251ae213a40ac88bd1515005606280048027004c1fc84fb00264c8402b80190012038c955919726520fe44aa88c308a21a9402086711432138c21480b314a201d40a484c08027006402b800900820a841458007002e59bc00a803b00d2004c8ae80cf00be57ec410910f1f363c547f390ef221a16d40188f1d0a5d01a6b3780570d4a19c450c801509ca00ec00c9197265202ec01596670b8a57f42018773208d0056b378069005619c450c80bb00ae00648cb93290bbe0a7c1558015001218c40ac84e905fa001c00b807f27062a741bd8a8a802b0024318815909d20bf40038017002a0074157811102f2146445e80f480d3056400c8057232e4ca400480bb008219c4015800722ba033c05980b1123e03ac0a8851900d218ac41040699e5e3e148e2808327f1015e329801880830104015c019001231a43288007002e022c1c94019800e0064049809100ae00ac3d79161073e0012015c057015200640498091001200ac7b490470d4a0b4c955881a8057024c17e8007000a0e7c8b087b70056038202bc01910850006000937e803317b402b864f00320e4a02bc157028a000c05480890012051c06c8069012204c407e84310856044c3e7805680d3002400181590152001c1a280691db1038657883d30f9e119408c40a981c200340048c69015202441a68691026e1f8c0a88211055d02a698e80a881c34774049809101534d3417e8007174e08345408bad122e2ea2044c6710012051c04482b508a204c404880a8817719c400487b70bc604c46cb40898ce2002400380171b4a02242e086910a2a06046cb832d129502260488089264202a600380050d4a4e442a2839e81130aac0038089055a177c31b8091002e3694070839904aa0f0c05480bb0bc6024408e881c8153067c89485a3015103860038011128a11e2048c007051657540a394d11b4a19c450c8091065603841558399021e07a423c40e1abaa0a2c0a38da501220cac9c894d10d4a151433883c30bc600140038009264245740e080cf03e22084205862b01c20d241a3933b14910246aea828b028e3694a688671000e001435293910d3215141999129037a072461f809122ba03941e485df11be0c72072c00722aa0312070d5d5051653449908671085e0bbc07386990f6a03a40024019803203843d793910eb903863d785c30e7a04ca020d28b001231a200cc13f003201040a8864f01c101060728041086210cc0a040e5886210cc84a875126f61a7c357908701c2054479f80e510b62244386842b20e5039682d93e31ef1038621984310b8e059c66640418b8e006432786f6803310c4165801901ca11b407080410d622734174800f02fe4b8403b4041886210cc1658141139a0034af695ef0082003c8ac4141a12a416c82590231e7e1bec29b413f818614a44fb413da05640a4408891c826f176c0b141318b82493208fc5330fe1045e06189f70bb617640a0411382b2578a07fc00f029204f412940a5802e0292079d0bd1f36431c78a9109221e440c0188a64804f25a401340f1800601da076c131059d00e601980391d51039eaef8847052622f2072c5290a4102a63af80a917650236337808c8133026452140e3801214ea029c2df00a501162cd804481971c6c46140218bda0082014c02908b101c6902888680bf13a417d405787aa01c2029c30d0a8101162c58470805f0564007814f0286020402980450f5600bc0fa8b931379014e27f8081001e0564022842313521eac7a8802f17262082022c08100ae003c0a7815900a6017c06580451895032e814903b1e5a182c23d927f202e4694818405f80ae017c154408189fe00bc92985dd0b820194215808e80cb003c062405782b20d0400780170286056402b863f0c96110c51b405780ae019400783a7001a4dfa032c00f02b201945c9808080cb015cb1e8159001e0e9c0aa930509fe)) (q (ReplayFast.packedGroup 6 0x78c00b837f04de0e2442a884b0fea32a433f885d000e32749488ca30052015473584e90ae22134097866300622cac0b5840b003a04340fb818c803b19bc0168001041e007420683b508021424239920f097a1afc028403180623c0a014d2910f9a00a409d8031802e001c00280af02522132014d2911946005c6548b8b192a15c436c802901ed00be7e88fd30e523f32014c5ed0031008e00086988037005c137401980021a5a00bc0b50003006c000842b1ea1000600c88430032000404980050ca6001c00b863f0b5a4e1c32580230a1a00a401b80670062287401740318032024c00d84312b8d00be00380050ca600640498001270e143435f85ad004600a40f8886f0f3618a402d83010f7a213c46487310e6e1c24385851f1576220c21587668033194c21982e3000e193c00d842b1ea200d401884312b8e13a400c8a4f005e000405f401980320fac003937f263a001400d842b007500d69888007000a006c2158f5100020e5c018802f017e2082018c009010100a6014886e8037006c00480348037006c0178031000210c4b408264806b00c4000968104c100c600d80350062006c0178009008100d627d8aa4806300c400cc009003100c607e801b000200c497d82650956108c3cf840c8063006c00084d7079a4c8426c83c522720bdc8de92f9058a0b7200dc6530002006c01e40298b4a0e7a00dc01b154a00c200dc001008a062c04986531306006c0148007002e00fc8b5917513c61aec01a85a90c3210340e4934105a100d6000866f02d21ebc0498d6b026a0e4400380170b8e00d409340458052194c01885e9154a5a04a138ab501a6186c20692f9012a024c6b587f7241e001c00b80010c960b744d2848b066614c4903404180020982014c093237a00a4000803d83660172014c09300622a940148d6b241d00d604c826a8063000404982608053136c26e8093000e005c00085e900c25a04337845702a600a4283826b06d900a6000864d0052190406d40298002098414c8ab4804f003c02b402589f600a2010c5c5025900763828177129236f200cc00104cd005613989d68017170c00a800f002e002c08a8609007a55442ee825d25c200b4044400b89fe0064004800f001610dc03b400b800a030c24980190012120c25685df001e005c25285c32aa234140a384a9009213a455b9219023e23041b481c1039e014c005801d02b6578c17e8026803b097408280408017002c67d80670215006601a85c30952182423e8015822e004a006c64f0f5e1a6433680c30f5e0daa005c30f0a62056a000c00b004a10ac010804500121fdc00c801d0002003400380170cde11342068121015e08444d780972586031c164809b017a0b72005c00103d200540228007002e008405788bf0016029200cc045003a18fc00a80010612550c00c4015808a000498e80450062001c00a4031803a0114228861b08561aca00ec6530089006e30d89c12a861032005c00b008a008400d8007002e00742984001808a194c0228007000200c4022c00f08ea015a01fc59704560112012c30f004311d4002804f004a00840ac864f007e109c0b384230c96562a02dc87718a100fe02d800f00c6208401f8025009e110c01040198c9e157400c4063809e009420680d10816008202dc0250c12024c0ac8020804b032400783350ca6108c55b89bd1186009401f404f88ea017a026c5c5031100c632980218c9e006600c804d0006008401887cf06da233a026c021001605f400182fd0062003c5738b7317161d8c5c1824101de20843e58b85226e52ac274820e80630064218832e80330084001836d00310086018800b0ca647740be8003001e005c3278021039248340b8816f02e605d42748431015e018c09895c70676016a010c43102fa002c018800f0006194c327804d041e02bc089806904220ce4274800523ba18a417e842b035a124c7a881f1073e20849c3838302762144427804f11f2209436c807d052a17b4010824d154e0fcc55540698422073c002864f23ba003c2a5842b1ea2111c41081170ae627dc44e803e809b003c0f48017117e043a018c00302fa002c329855f00d61fdc31f864f03d200c416e804d00d20844069954306620c42035c0050c9618fc32791dd0c52003c0e4920d02e605d450084e9155e00fc410840d0846573c2b28b7317162e1406e8b828063165c2f4855f001647740078005007e2084325818302fa01a4108844923fe152c05784470862042401840698856103202dd5a112e900c6ae780708017002c8ee800f000a10ac04d80cb0189002e327800902fa000c00780310f6a00141a5805b001600c400287b50012003cae7809b018a108c065405b80621ed43be830d001e005c2e389f71bca187c00a83f9030e026a018c009061a18a400182fd001e00c435f83f50b8e27dc3379577000a0f2c02d806910860312034c1f7001e13a427f8a9b03e24e1c0f183850ed6037a02dd5cf0952029a018c05b0ca601a2005c031209e3b648258f2f00163da2034c003068a0db400484311df9016e11d817d000607dc329836d209e3b6479781c31ed100c6329836c804b1dfc04740238006008c00780250f66196c2be830f265a0c2c0f994f700ee028c01f8030804b008c02d8335085a108c007857d00ee0404007830f0616059c1c3802480b7) (q (ReplayFast.packedGroup 5 0x4bec015800500160034000805b009e007c0308763105e00d200fd5fd10ce22bc289842f01a9006e3da802280270064009800e8013000c4218005001a005c004801b007e016c007801900160004afd83f707d210e421782ed257a2aca00dc019002e041c43a4009800a006400680170002001c00d803f16e6041c004811f15ce1d8c5c1401b801a001c00d800f0032002c0008ab3003e10bc176802f0e52011a00fc00f0032002c559800d000219fc039843900720ec4432885f0fa62354004836d05160a5c02a872928e236ec17684291fed004602784c10a660044030400798ea328c3d680068037003c00c8843004e001400680491db200040488f69208e41347e085b907ee0df2008c76300690026004800f8036007c00880a1001d004600d801f005a005c0128003001a0044021812304ca058450492fb121613ecaf080bf1331003e00d801f005a000481c8ed70006003433f80312522003c0199029085e10941179035037a0704002801900520144206805700b6013c2f6804d0a364a9439484ef2b7100ce14585b7006651c41d98827205a217c7f7842911aa0a5c81a8885204d00b651f809d015a00c2012c01b003e19c45638063003600943388ac7002e010c1da8031045e00640e0924d11610096338801f00060034132802525ee452c14b8086804b07040e7805900961e7a00fc003001a019c0a5401b8006005c00d801f00ba13ec27f802500ce00f4020802d0086023401dc065000900b600b8265154a242c77f4025802e007c02e84fb0006006c3388ac7079a009402195e2804b00b4100401f8006006c00b80050032007c08392910076015c182804e803f09940288003003602c405095e3154a009400f406789be28fa031c0ad005901567758f7b074a3f42029c12101fd014600086a4806f00042f1402d82420142013c00923ba009a004c54b0012004c00c40098012000c05980968013048400191dd005a07a40b981a906aa027c057801900a600240a38311000a4e4403280d3008a534439a400f806e0dbc0078054805b0004013400f83c600b2003c00f000d0186007807a80b7003c4374057801e4e1a02ac00f02b9014e07d88ba80a303ec51a404f801e07c2024c00f0695011607d89ae8083003c509403f801e208201ec00f08f100ee00787d6806f003c2b74035801e2aea018c0fb10ad00b60078a6c801b1524006402980024e42006c00d016d001e0038ac2803b00048b0400783c60dfc00b826f0712215445a801d1952078c0148241192a00140008007194621342769137081e147c068806d1ea24a743494029800a001c120884d226e07242998138803b) (ReplayFast.packedGroup 3 0x508ea017c948803b0002005c04240018026005c00c800f000231a4002800d0052000c013815708ea001c1b6829701620d9c39a85d100ca0074022802b01da01ba003c0170aae003a000c0010ce2002400d800680130024008800b2bf9004601080188017002400b89ad084a21d2003c001001e004c00c80090016005c00389ad2d0210942148451043a1302003c001006e004c00c8009000a038c00c8017001e013c00680070bbe002c08a8021004e01843b180350022014c1b383250029000642180030026002400b80191216003c31b805909d600f414b915105ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34618 : (runProg 6 (evenMask 217) (s34618,get4 s34618 0) p34618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R Z7409 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4512,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5517 u26 26) u90 90),Z1871,Z1871⟩,⟨(R (R Z2694 u100 100) u124 124),Z6456,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z213 1)⟩,⟨Z1070,(R (R Z4785 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u106 Z2113 106),(R Z5762 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2871,Z6655,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7809,(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5109 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2300,Z5996,Z2300,Z2300⟩,⟨Z3095,(R Z6841 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z669,Z4244,Z669,Z669⟩,⟨(R Z1627 u24 24),(R Z5271 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R (R Z7497 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z941,(R Z4566 u100 100),Z941,Z941⟩,⟨(R u102 Z1955 102),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),Z6539,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3729,Z7584,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1129,(R (R Z4822 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u106 Z2172 106),(R (R Z5784 u100 100) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2914 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3986,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1479,(R Z5151 u100 100),Z1479,Z1479⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6878,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4302,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6335,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R (R Z7514 u24 24) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z974,Z4678,Z974,Z974⟩,⟨Z1998,(R (R Z5581 u26 26) u90 90),Z1998,Z1998⟩,⟨Z2783,Z6572,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z320 15),Z3771,Z7700,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R Z4866 u100 100) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2188 106),Z5854,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2966,Z6776,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4136 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1508,(R Z5192 u124 124),Z1508,Z1508⟩,⟨(R u106 Z2386 106),Z6148,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3212,(R (R Z7093 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4392 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R Z5363 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R (R Z7309 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4720,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2040,Z5662,Z2040,Z2040⟩,⟨(R u63 Z2811 63),(R Z6602 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3827,(R Z7751 u104 104),(R Z378 u24 24)⟩,⟨Z1364,Z5057,Z1364,Z1364⟩,⟨Z2237,Z5959,Z2237,Z2237⟩,⟨(R u63 Z3036 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4186,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1546,(R (R Z5227 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,(R (R Z7195 u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z762 15),Z4438,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1825,(R Z5417 u124 124),Z1825,Z1825⟩,⟨(R u113 Z2632 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3405,Z7365,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7440,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4532,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6472,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3690,(R (R Z7555 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1075,Z4793,Z1075,Z1075⟩,⟨Z2121,(R (R Z5766 u100 100) u124 124),Z2121,Z2121⟩,⟨(R Z2883 u24 24),Z6663,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R Z7823 u104 104),(R u65 Z452 65)⟩,⟨Z1425,(R (R (R Z5113 u26 26) u90 90) u124 124),Z1425,Z1425⟩,⟨Z2317,(R Z6002 u104 104),Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z6851,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,Z4252,Z690,Z690⟩,⟨(R Z1631 u24 24),(R (R Z5275 u100 100) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R Z7254 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R (R Z7502 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z951,(R Z4578 u100 100),Z951,Z951⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2753,Z6547,Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3747,Z7627,(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1154 u24 24),(R Z4828 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2176 106),(R (R Z5788 u100 100) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4006,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1483,(R (R Z5155 u100 100) u124 124),Z1483,Z1483⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6114 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,(R (R Z7068 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z720,(R (R Z4314 u26 26) u90 90),Z720,Z720⟩,⟨Z1712,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7287 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R (R Z7518 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z984,(R Z4688 u124 124),Z984,Z984⟩,⟨Z2016,(R (R (R Z5586 u26 26) u90 90) u124 124),Z2016,Z2016⟩,⟨Z2790,Z6580,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3791,(R Z7714 u104 104),(R u79 Z335 79)⟩,⟨Z1280,Z4879,Z1280,Z1280⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,⟨(R (R Z2989 u26 26) u42 42),Z6782,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z603 76),Z4148,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1515,(R Z5198 u100 100),Z1515,Z1515⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6164,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3216,Z7163,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4406 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z5376 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2573 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,(R (R Z7314 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3644,(R (R Z7537 u24 24) u88 88),Z160⟩,⟨Z1023,Z4757,Z1023,Z1023⟩,⟨Z2050,Z5694,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6612,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3832,Z7767,(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,Z5068,Z1371,Z1371⟩,⟨Z2242,(R Z5964 u82 82),Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4200 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1550,(R (R Z5232 u26 26) u90 90),Z1550,Z1550⟩,⟨Z2467,(R Z6212 u82 82),Z2467,Z2467⟩,⟨(R u63 Z3235 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4470,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1829,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2636 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R Z7381 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7466,(R u65 Z19 65)⟩,⟨(R Z885 u26 26),Z4540,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1900 102),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z6488,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R (R Z7559 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1085,(R Z4803 u100 100),Z1085,Z1085⟩,⟨(R u106 Z2164 106),(R Z5776 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2896,Z6675,Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z3880,(R Z7828 u104 104),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5134,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2339,Z6011,Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6858,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4266,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1654 u88 88),Z5299,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2528 113),Z6288,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7260 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R (R Z7506 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z964,(R Z4586 u100 100),Z964,Z964⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5563 u26 26) u90 90),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2768,Z6553,Z2768,Z2768⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3760,(R Z7645 u104 104),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1174,(R Z4849 u100 100),Z1174,Z1174⟩,⟨(R u106 Z2180 106),Z5828,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2947 113),(R Z6756 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5178,Z1495,Z1495⟩,⟨Z2377,Z6120,Z2377,Z2377⟩,⟨Z3199,(R (R Z7085 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4372 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),(R (R (R Z5338 u26 26) u90 90) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7522 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z992 u24 24),Z4698,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5613 u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2794,Z6587,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z344 79),Z3810,Z7724,(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),Z4890,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2214,Z5867,Z2214,Z2214⟩,⟨(R u106 Z3008 106),(R Z6786 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z607 76),Z4166,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1529,Z5205,Z1529,Z1529⟩,⟨Z2401,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2401,Z2401⟩,⟨Z3221,(R Z7176 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4413 u26 26) u90 90) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5381 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R (R Z7318 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3656,(R (R Z7542 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1048,Z4768,Z1048,Z1048⟩,⟨(R Z2056 u38 38),(R Z5713 u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6630 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R Z7778 u104 104),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5074 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2259,(R (R Z5976 u24 24) u88 88),Z2259,Z2259⟩,⟨Z3085,Z6824,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4212,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5248 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,(R Z6227 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4490,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1833,(R Z5467 u100 100),Z1833,Z1833⟩,⟨Z2664,Z6412,Z2664,Z2664⟩,⟨Z3454,(R (R Z7400 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R (R Z7490 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z889 u26 26),Z4550,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1907 102),(R (R Z5538 u26 26) u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2732 113),Z6534,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3704,(R (R Z7563 u24 24) u88 88),(R u70 Z276 70)⟩,⟨Z1111,(R (R Z4815 u26 26) u90 90),Z1111,Z1111⟩,⟨(R u106 Z2168 106),(R Z5780 u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6684,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z486 76),Z3886,Z7843,(R u76 Z486 76)⟩,⟨Z1465,Z5144,Z1465,Z1465⟩,⟨Z2344,Z6019,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z6866 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4282,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5308 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R Z7272 u82 82) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7510 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨Z1978,(R (R (R Z5575 u26 26) u90 90) u124 124),Z1978,Z1978⟩,⟨(R Z2778 u38 38),Z6564,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R Z7690 u104 104),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z4862 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2184 106),Z5834,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2956 113),(R Z6761 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5185 u124 124),Z1500,Z1500⟩,⟨(R u102 Z2382 102),Z6135,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3203,(R (R Z7089 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4380 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R Z5342 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R Z7300 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R Z7527 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1005,Z4712,Z1005,Z1005⟩,⟨Z2036,(R Z5648 u124 124),Z2036,Z2036⟩,⟨(R u102 Z2798 102),Z6595,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z371,Z3816,Z7736,Z371⟩,⟨Z1355,Z4898,Z1355,Z1355⟩,⟨Z2224,(R Z5871 u124 124),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4176,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1536,(R (R Z5222 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6188 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R Z7185 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4418 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,Z5412,Z1821,Z1821⟩,⟨(R u113 Z2621 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,Z7345,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3666,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u76 Z181 76)⟩,⟨Z1058,Z4778,Z1058,Z1058⟩,⟨(R Z2107 u42 42),Z5738,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2850 127),(R Z6640 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7791,(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5102 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u106 Z2269 106),Z5990,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3091,(R Z6832 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4230,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5265,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2503,(R (R Z6238 u24 24) u88 88),Z2503,Z2503⟩,⟨(R u127 Z3248 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4500,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1837,(R (R Z5509 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,⟨Z3460,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R (R Z7410 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4516 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1885,Z1885⟩,⟨(R Z2695 u124 124),Z6460,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z218 u6 6),Z3686,(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z218 u6 6)⟩,⟨Z1071,Z4788,Z1071,Z1071⟩,⟨(R u106 Z2115 106),(R Z5763 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2880,Z6656,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7818 u104 104),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5110 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2303,Z5998,Z2303,Z2303⟩,⟨Z3096,Z6843,Z3096,Z3096⟩⟩,⟨⟨Z671,(R Z4246 u124 124),Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5272 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7235 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7498 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z948,(R Z4568 u100 100),Z948,Z948⟩,⟨(R u102 Z1956 102),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3739,Z7591,(R u70 Z284 70)⟩,⟨Z1141,(R (R Z4823 u26 26) u90 90),Z1141,Z1141⟩,⟨(R u106 Z2173 106),(R Z5785 u100 100),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2920 49),(R Z6741 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z3994 u26 26) u90 90),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1480,(R Z5152 u100 100),Z1480,Z1480⟩,⟨Z2352,(R Z6104 u82 82),Z2352,Z2352⟩,⟨Z3175,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z715 70),(R Z4306 u124 124),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5327 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6339,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3593,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4680,Z978,Z978⟩,⟨Z1999,(R (R (R Z5582 u26 26) u90 90) u124 124),Z1999,Z1999⟩,⟨(R u102 Z2787 102),(R Z6574 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7705 u104 104),(R u79 Z328 79)⟩,⟨Z1273,(R Z4867 u100 100),Z1273,Z1273⟩,⟨Z2189,(R Z5855 u124 124),Z2189,Z2189⟩,⟨Z2976,Z6777,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z600 76),Z4138,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1509,(R (R Z5194 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u102 Z2388 102),Z6151,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3213,(R (R Z7094 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4400 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,Z5369,Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R (R Z7310 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R (R Z7534 u24 24) u88 88),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4722 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2047,(R Z5664 u100 100),Z2047,Z2047⟩,⟨(R u63 Z2814 63),(R Z6604 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3829,Z7755,(R (R Z379 u6 6) u24 24)⟩,⟨Z1366,(R (R Z5059 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4188,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1547 u90 90),(R (R Z5229 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2454,(R Z6204 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z7200 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4450,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1826,(R (R Z5419 u26 26) u90 90),Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3408,Z7368,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7442,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4534,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5526 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6474,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3691,(R (R Z7556 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1076,Z4795,Z1076,Z1076⟩,⟨Z2125,(R Z5767 u100 100),Z2125,Z2125⟩,⟨(R Z2884 u24 24),Z6667,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z455,Z3877,(R Z7824 u104 104),Z455⟩,⟨(R u76 Z1426 76),(R (R Z5114 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,(R Z6004 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6852,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4258 u26 26) u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1644,(R Z5276 u100 100),Z1644,Z1644⟩,⟨(R u113 Z2525 113),Z6276,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7255 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7503 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z952,(R Z4580 u100 100),Z952,Z952⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2755,Z6548,Z2755,Z2755⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3756,Z7638,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1167,Z4830,Z1167,Z1167⟩,⟨(R u106 Z2177 106),Z5824,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2940 113),(R Z6752 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4010 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R Z5156 u100 100),Z1490,Z1490⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6115 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3195,(R (R Z7082 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4316 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5332 u26 26) u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2541,(R (R Z6354 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7290 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7519 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z985,Z4692,Z985,Z985⟩,⟨Z2019,(R Z5598 u100 100),Z2019,Z2019⟩,⟨(R u102 Z2791 102),Z6582,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3792,(R Z7715 u104 104),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),Z4880,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z5862 u124 124),Z2204,Z2204⟩,⟨(R (R Z2990 u26 26) u42 42),Z6783,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4150 u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1516,Z5202,Z1516,Z1516⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6168,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3218,Z7164,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4408 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5378 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R (R Z7315 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3645,(R (R Z7538 u24 24) u88 88),(R Z163 u12 12)⟩,⟨Z1025,(R Z4758 u100 100),Z1025,Z1025⟩,⟨(R Z2051 u38 38),Z5704,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z2834 127),Z6616,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3842,Z7768,Z406⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨(R u127 Z3062 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4202,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u90 90),(R (R (R Z5233 u26 26) u90 90) u124 124),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2472,(R Z6215 u82 82),Z2472,Z2472⟩,⟨(R u63 Z3237 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4474 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1830,(R (R Z5430 u26 26) u90 90),Z1830,Z1830⟩,⟨Z2645,(R (R Z6399 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3420,Z7389,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R Z7470 u104 104),(R u65 Z20 65)⟩,⟨(R Z886 u26 26),Z4542,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1901 102),(R (R Z5531 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6492,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R (R Z7560 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1094,Z4805,Z1094,Z1094⟩,⟨(R u106 Z2165 106),(R (R Z5777 u100 100) u124 124),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2906 u104 104),Z6676,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3881,(R Z7832 u104 104),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1447,(R Z5136 u124 124),Z1447,Z1447⟩,⟨Z2341,Z6012,Z2341,Z2341⟩,⟨(R u127 Z3152 127),Z6861,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4270,Z703,Z703⟩,⟨Z1655,(R Z5301 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2529 113),Z6292,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z7263 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R (R Z7507 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z965,Z4628,Z965,Z965⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z2774 u38 38),Z6555,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3761,(R Z7653 u104 104),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1176 u88 88),Z4851,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2181 106),Z5831,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2952 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4034,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z5179,Z1496,Z1496⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6123,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3200,(R (R Z7086 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4374 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5339 u26 26) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2545 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),Z7296,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z4700,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5615 u100 100) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2795 102),Z6590,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,Z7726,(R u79 Z346 79)⟩,⟨Z1287,Z4893,Z1287,Z1287⟩,⟨Z2217,(R Z5868 u124 124),Z2217,Z2217⟩,⟨(R (R Z3013 u90 90) u124 124),Z6789,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z608 76),Z4170,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1530,(R Z5206 u124 124),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3222,(R Z7177 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4414 u26 26) u90 90) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5393,Z1817,Z1817⟩,⟨(R u49 Z2608 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3359,(R (R Z7319 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3661,(R (R Z7543 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1051,(R (R Z4770 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2083,(R (R Z5715 u100 100) u124 124),Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6632 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R Z7779 u104 104),(R u1 Z415 1)⟩,⟨Z1388,(R Z5078 u100 100),Z1388,Z1388⟩,⟨(R Z2263 u42 42),Z5980,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3086,Z6826,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4214 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5258 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z6228 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3242 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4494,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1834,(R Z5469 u100 100),Z1834,Z1834⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3455,(R (R Z7401 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R Z7491 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z917,(R Z4558 u100 100),Z917,Z917⟩,⟨Z1911,(R (R Z5539 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3706,(R (R Z7564 u24 24) u88 88),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u70 Z1112 70),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u106 Z2169 106),(R (R Z5781 u100 100) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6688,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z3918 u26 26) u90 90),Z7844,(R u106 (R u76 Z489 76) 106)⟩,⟨Z1470,(R Z5146 u124 124),Z1470,Z1470⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z6867 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,Z4290,Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6312,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3579,(R (R Z7511 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z970,Z4638,Z970,Z970⟩,⟨Z1983,(R (R Z5576 u26 26) u90 90),Z1983,Z1983⟩,⟨(R Z2779 u38 38),Z6568,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7692,(R u15 Z309 15)⟩,⟨Z1181,(R Z4863 u100 100),Z1181,Z1181⟩,⟨(R u106 Z2185 106),(R Z5835 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4122,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1502,(R Z5188 u124 124),Z1502,Z1502⟩,⟨(R u102 Z2383 102),Z6136,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R (R Z7090 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,(R Z5350 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u124 124),Z7305,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7528 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1006,(R Z4714 u124 124),Z1006,Z1006⟩,⟨Z2037,(R Z5653 u100 100),Z2037,Z2037⟩,⟨(R u102 Z2799 102),Z6596,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3817,Z7737,(R (R Z374 u6 6) u24 24)⟩,⟨Z1356,(R Z4899 u124 124),Z1356,Z1356⟩,⟨Z2229,Z5874,Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4178,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1540,(R (R Z5223 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3226,(R Z7186 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z758,(R (R Z4420 u26 26) u90 90),Z758,Z758⟩,⟨Z1822,(R Z5413 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,Z7349,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3668,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u76 Z184 76)⟩,⟨Z1063,Z4780,Z1063,Z1063⟩,⟨(R Z2108 u42 42),Z5749,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2852 127),(R Z6648 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R Z7797 u104 104),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z5103 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u106 (R u76 Z2272 76) 106),Z5991,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3092,Z6834,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4234,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5266 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6240 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4502,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1838,(R (R Z5510 u26 26) u90 90),Z1838,Z1838⟩,⟨Z2671,Z6432,Z2671,Z2671⟩,⟨Z3463,(R (R Z7406 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7416 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4522,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5520 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),Z6464,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3688,(R (R Z7553 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1072,(R Z4789 u100 100),Z1072,Z1072⟩,⟨(R u106 Z2116 106),(R Z5764 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2881 u24 24),Z6659,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R Z7819 u104 104),(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5111 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2304,Z5999,Z2304,Z2304⟩,⟨Z3097,Z6845,Z3097,Z3097⟩⟩,⟨⟨Z678,(R Z4248 u124 124),Z678,Z678⟩,⟨Z1629,(R Z5273 u100 100),Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R (R Z7499 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z949,(R Z4574 u100 100),Z949,Z949⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2745 113),(R Z6542 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3745,Z7618,(R u70 Z285 70)⟩,⟨Z1142,(R (R (R Z4824 u26 26) u90 90) u124 124),Z1142,Z1142⟩,⟨(R u106 Z2174 106),(R (R Z5786 u100 100) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2921 49),(R Z6748 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,(R (R Z3996 u26 26) u90 90),Z512,Z512⟩,⟨Z1481,(R Z5153 u100 100),Z1481,Z1481⟩,⟨Z2358,Z6107,Z2358,Z2358⟩,⟨Z3177,(R (R Z7046 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z716,(R Z4308 u124 124),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5328 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6348,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z7283 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R (R Z7516 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z979,Z4682,Z979,Z979⟩,⟨Z2001,(R (R Z5583 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2788,(R Z6576 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7712 u104 104),(R u79 Z331 79)⟩,⟨Z1274,Z4877,Z1274,Z1274⟩,⟨Z2191,Z5856,Z2191,Z2191⟩,⟨(R Z2986 u42 42),(R (R Z6779 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u76 Z601 76),Z4142,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1510,Z5195,Z1510,Z1510⟩,⟨(R u102 Z2389 102),Z6152,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3214,Z7108,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4402 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5371 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R (R Z7311 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R (R Z7535 u24 24) u88 88),Z141⟩,⟨(R Z1021 u88 88),Z4726,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2048,(R Z5668 u100 100),Z2048,Z2048⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z380 70),Z3830,Z7763,(R u70 Z380 70)⟩,⟨Z1369,Z5062,Z1369,Z1369⟩,⟨Z2240,(R Z5962 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3056 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4190,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1548 u90 90),(R (R Z5230 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2465,(R (R Z6208 u82 82) u104 104),Z2465,Z2465⟩,⟨(R u63 Z3233 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4454,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1827,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7375,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7459,(R u1 Z12 1)⟩,⟨Z876,Z4536,Z876,Z876⟩,⟨Z1897,(R (R Z5528 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2700,Z6476,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3692,(R (R Z7557 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1081,Z4796,Z1081,Z1081⟩,⟨Z2135,(R Z5774 u100 100),Z2135,Z2135⟩,⟨(R Z2885 u24 24),Z6668,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z459,Z3878,(R Z7825 u104 104),Z459⟩,⟨(R u76 Z1428 76),Z5127,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2319,Z6007,Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6853,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z694,(R (R Z4260 u26 26) u90 90),Z694,Z694⟩,⟨Z1645,Z5288,Z1645,Z1645⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7256 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R (R Z7504 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z953,(R (R Z4582 u100 100) u124 124),Z953,Z953⟩,⟨(R u102 Z1967 102),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2757,Z6551,Z2757,Z2757⟩⟩,⟨⟨(R u70 Z290 70),Z3758,Z7640,(R u70 Z290 70)⟩,⟨Z1168,Z4834,Z1168,Z1168⟩,⟨(R u106 Z2178 106),Z5825,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4018,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,Z5167,Z1491,Z1491⟩,⟨(R u106 Z2375 106),(R (R Z6116 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3196,(R (R Z7083 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4324,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5336 u26 26) u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2542 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z7291 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R Z7520 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z986,Z4694,Z986,Z986⟩,⟨(R Z2024 u104 104),(R Z5609 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2792,Z6583,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R Z7716 u104 104),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z4881 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2210,Z5863,Z2210,Z2210⟩,⟨(R (R Z2991 u26 26) u42 42),Z6784,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z605 76),Z4158,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1520,Z5203,Z1520,Z1520⟩,⟨(R u106 Z2393 106),(R Z6172 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3219,Z7167,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4410 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5379 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,(R (R Z6379 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3352,(R (R Z7316 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z164,Z3649,(R (R (R Z7539 u24 24) u88 88) u104 104),Z164⟩,⟨Z1026,Z4764,Z1026,Z1026⟩,⟨(R Z2052 u38 38),(R Z5709 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z2837 127),Z6624,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3845,Z7771,(R u1 Z408 1)⟩,⟨Z1376,(R Z5071 u124 124),Z1376,Z1376⟩,⟨Z2248,Z5970,Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4206,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1552 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2476,(R Z6216 u82 82),Z2476,Z2476⟩,⟨(R u63 Z3238 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4482,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1831,(R Z5454 u100 100),Z1831,Z1831⟩,⟨Z2647,(R (R Z6400 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3451,Z7393,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7472 u104 104),(R u65 Z21 65)⟩,⟨Z887,Z4544,Z887,Z887⟩,⟨(R u102 Z1905 102),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6512,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R (R Z7561 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4809,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u106 Z2166 106),(R Z5778 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2907 u88 88),Z6679,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3884,Z7834,(R (R Z484 u26 26) u42 42)⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨Z2342,Z6015,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z6864 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4274 u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1656 u88 88),Z5304,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R (R Z7508 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z966,Z4630,Z966,Z966⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5572 u26 26) u90 90),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2776 u38 38),Z6559,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 Z294 70),Z3762,Z7679,(R u70 Z294 70)⟩,⟨(R Z1177 u88 88),Z4855,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2182 106),Z5832,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2953 113),(R Z6759 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z5182,Z1497,Z1497⟩,⟨(R u106 Z2380 106),Z6124,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R (R Z7087 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4376 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5340,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2546 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7298,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7525 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z996 u24 24),Z4708,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2029,Z5628,Z2029,Z2029⟩,⟨(R u102 Z2796 102),Z6591,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z349,Z3813,Z7731,Z349⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,⟨Z2218,(R Z5869 u124 124),Z2218,Z2218⟩,⟨Z3018,(R (R Z6793 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z609 76),Z4172,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1534,(R (R Z5208 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R (R Z7181 u82 82) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1819,Z5404,Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3365,Z7340,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3663,(R (R Z7544 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1052,(R Z4774 u100 100),Z1052,Z1052⟩,⟨(R Z2104 u42 42),(R Z5716 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2847 127),(R Z6636 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7788,(R u1 Z426 1)⟩,⟨Z1389,Z5084,Z1389,Z1389⟩,⟨(R (R Z2264 u12 12) u42 42),Z5984,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3087,Z6829,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4216 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5262,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2501 u104 104),(R Z6232 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3244 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4496,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1835,Z5484,Z1835,Z1835⟩,⟨Z2666,Z6420,Z2666,Z2666⟩,⟨Z3456,(R (R Z7402 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z922,(R Z4560 u100 100),Z922,Z922⟩,⟨Z1913,(R (R (R Z5540 u26 26) u90 90) u124 124),Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3719,(R (R Z7565 u24 24) u88 88),(R u70 Z281 70)⟩,⟨(R u70 Z1122 70),(R (R Z4818 u26 26) u90 90),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R u106 Z2170 106),(R Z5782 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6696,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z492 106),Z3978,Z7847,(R u106 Z492 106)⟩,⟨Z1471,Z5147,Z1471,Z1471⟩,⟨Z2347,Z6023,Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z6875,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4294,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5312 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6319,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3587,(R (R Z7512 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z972,Z4640,Z972,Z972⟩,⟨Z1989,(R (R Z5577 u26 26) u90 90),Z1989,Z1989⟩,⟨Z2781,Z6570,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3767,Z7694,(R u15 Z315 15)⟩,⟨(R Z1257 u26 26),(R Z4864 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u106 Z2186 106),Z5836,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2961,(R (R Z6765 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z594 76),Z4126,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1503,Z5189,Z1503,Z1503⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨Z3209,(R (R Z7091 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R Z5353 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2550 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R Z7307 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R (R Z7529 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1016,(R Z4716 u124 124),Z1016,Z1016⟩,⟨Z2038,Z5659,Z2038,Z2038⟩,⟨Z2801,Z6598,Z2801,Z2801⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3823,Z7738,(R (R Z376 u6 6) u24 24)⟩,⟨Z1357,Z4900,Z1357,Z1357⟩,⟨Z2230,Z5890,Z2230,Z2230⟩,⟨(R u63 Z3030 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4180,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1541,(R (R Z5224 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z760 15),Z4422,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1823,Z5414,Z1823,Z1823⟩,⟨(R u113 Z2623 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z7351,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3680,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z190 u100 100)⟩,⟨Z1064,Z4781,Z1064,Z1064⟩,⟨(R u106 Z2110 106),(R Z5750 u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2855,(R Z6650 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3862,(R Z7798 u104 104),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5104 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u76 Z2275 76),Z5992,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3093,Z6836,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5267,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u104 104),Z6244,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3250 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,(R Z4506 u124 124),Z811,Z811⟩,⟨Z1843,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1843,Z1843⟩,⟨Z2680,Z6444,Z2680,Z2680⟩,⟨Z3464,(R (R Z7407 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7425,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4524,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5521 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6468 u104 104),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3689,(R (R Z7554 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1074,Z4791,Z1074,Z1074⟩,⟨(R u106 Z2119 106),(R Z5765 u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2882 u24 24),Z6660,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7821 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z5112 u26 26) u90 90),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2312,Z6000,Z2312,Z2312⟩,⟨Z3124,(R Z6849 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z684,Z4250,Z684,Z684⟩,⟨(R Z1630 u24 24),(R Z5274 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6268 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R (R Z7501 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z950,(R Z4576 u100 100),Z950,Z950⟩,⟨(R u102 Z1958 102),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2750,(R Z6544 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3746,Z7624,(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1153 u24 24),(R (R Z4825 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2175 106),(R Z5787 u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u49 Z2926 49),(R Z6749 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4002,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5154 u100 100),Z1482,Z1482⟩,⟨Z2364,Z6108,Z2364,Z2364⟩,⟨Z3185,(R (R Z7054 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u70 Z717 70),Z4310,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5329 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),(R Z7284 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R (R Z7517 u24 24) u88 88),Z88⟩,⟨Z980,(R Z4686 u124 124),Z980,Z980⟩,⟨Z2002,(R (R (R Z5584 u26 26) u90 90) u124 124),Z2002,Z2002⟩,⟨(R u102 Z2789 102),Z6579,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3787,(R Z7713 u104 104),(R u79 Z334 79)⟩,⟨Z1277,Z4878,Z1277,Z1277⟩,⟨Z2197,Z5857,Z2197,Z2197⟩,⟨(R (R Z2988 u26 26) u42 42),Z6781,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z602 76),Z4146,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1514,Z5197,Z1514,Z1514⟩,⟨Z2390,Z6159,Z2390,Z2390⟩,⟨Z3215,(R Z7121 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4404 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5374 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2572 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z147,Z3642,(R (R Z7536 u24 24) u88 88),Z147⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4754 u26 26) u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2049,(R Z5671 u100 100),Z2049,Z2049⟩,⟨(R u63 Z2823 63),Z6611,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u70 Z390 70),Z3831,Z7766,(R u70 Z390 70)⟩,⟨Z1370,(R Z5063 u100 100),Z1370,Z1370⟩,⟨Z2241,(R Z5963 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R (R Z4198 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1549 u90 90),(R (R Z5231 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2466,(R Z6211 u82 82),Z2466,Z2466⟩,⟨(R u63 Z3234 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4458,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1828,(R (R Z5427 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7378 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7461 u104 104),(R u1 Z18 1)⟩,⟨Z877,Z4538,Z877,Z877⟩,⟨(R u102 Z1899 102),(R (R Z5529 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6479,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3696,(R (R Z7558 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1083,Z4798,Z1083,Z1083⟩,⟨(R u106 Z2163 106),(R Z5775 u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2886,Z6672,Z2886,Z2886⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3879,(R Z7826 u104 104),(R (R Z481 u12 12) u42 42)⟩,⟨(R u76 Z1437 76),(R Z5128 u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2327,Z6008,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6854,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4262,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1653 u88 88),Z5289,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2527 113),Z6284,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z960,(R (R Z4584 u100 100) u124 124),Z960,Z960⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z5562 u26 26) u90 90),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2764,Z6552,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3759,Z7642,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1171,(R Z4839 u100 100),Z1171,Z1171⟩,⟨(R u106 Z2179 106),Z5827,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2946 113),(R Z6755 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4026,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1494,Z5171,Z1494,Z1494⟩,⟨(R u102 Z2376 102),Z6119,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3197,(R (R Z7084 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4370 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),(R (R Z5337 u26 26) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7292 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7521 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z990,Z4696,Z990,Z990⟩,⟨(R Z2025 u104 104),(R Z5611 u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2793 102),Z6584,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R Z7717 u104 104),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),Z4882,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2211,(R Z5864 u124 124),Z2211,Z2211⟩,⟨(R u106 Z2997 106),Z6785,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z606 76),Z4160,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1528,Z5204,Z1528,Z1528⟩,⟨(R u102 Z2394 102),(R Z6176 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3220,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4412 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R (R Z5380 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R (R Z7317 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3651,(R (R Z7541 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1027,Z4767,Z1027,Z1027⟩,⟨(R Z2053 u38 38),(R Z5711 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R Z7777 u104 104),(R u1 Z411 1)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨Z2250,(R (R Z5974 u24 24) u88 88),Z2250,Z2250⟩,⟨(R Z3068 u124 124),(R Z6822 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5237 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R Z6223 u82 82),Z2477,Z2477⟩,⟨(R u63 Z3239 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4484,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1832,(R Z5465 u100 100),Z1832,Z1832⟩,⟨Z2662,Z6404,Z2662,Z2662⟩,⟨Z3452,(R (R Z7399 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R (R Z7489 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R Z4548 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1906 102),(R (R Z5537 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6515,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3703,(R (R Z7562 u24 24) u88 88),(R u70 Z275 70)⟩,⟨(R u70 Z1110 70),(R (R Z4813 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u106 Z2167 106),(R Z5779 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6683,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z3885,Z7837,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1464,(R Z5138 u100 100),Z1464,Z1464⟩,⟨Z2343,Z6018,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z6865 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4276 u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1657 u88 88),Z5307,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2531 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z7270 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R Z7509 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z967,Z4634,Z967,Z967⟩,⟨Z1977,(R (R Z5573 u26 26) u90 90),Z1977,Z1977⟩,⟨(R Z2777 u38 38),Z6563,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3763,Z7688,Z300⟩,⟨(R Z1179 u88 88),(R Z4860 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2183 106),(R Z5833 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2955 113),(R Z6760 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4040,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5184,Z1499,Z1499⟩,⟨(R u106 Z2381 106),Z6132,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3202,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4378 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5341,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2547 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),Z7299,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R Z7526 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1004,Z4710,Z1004,Z1004⟩,⟨Z2035,Z5642,Z2035,Z2035⟩,⟨Z2797,Z6594,Z2797,Z2797⟩⟩,⟨⟨Z353,Z3814,(R Z7734 u104 104),Z353⟩,⟨Z1343,Z4897,Z1343,Z1343⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨(R u63 Z3019 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4174,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1535,(R Z5212 u100 100),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z7183 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4416 u26 26) u90 90) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1820,(R Z5406 u124 124),Z1820,Z1820⟩,⟨Z2619,(R (R Z6386 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3392,Z7343,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3665,(R (R Z7545 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1053,Z4776,Z1053,Z1053⟩,⟨(R Z2105 u42 42),Z5728,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2849 127),(R Z6638 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z429,Z3858,Z7789,Z429⟩,⟨Z1390,(R Z5086 u124 124),Z1390,Z1390⟩,⟨(R (R Z2266 u12 12) u42 42),Z5986,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3088,Z6830,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z656 79),Z4222,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5264,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2502 u104 104),Z6236,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3247 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4498,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1836,Z5495,Z1836,Z1836⟩,⟨Z2667,(R Z6424 u104 104),Z2667,Z2667⟩,⟨Z3458,(R (R Z7403 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R (R Z7496 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z940,(R Z4565 u100 100),Z940,Z940⟩,⟨Z1923,(R (R Z5541 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3726,(R (R Z7566 u24 24) u88 88),(R u102 (R u70 Z282 70) 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4820 u26 26) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2171 106),(R Z5783 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2912,Z6712,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z496 76),Z3982,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1478,(R Z5149 u100 100),Z1478,Z1478⟩,⟨Z2348,Z6024,Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z6876,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4298,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5313 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6328,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R Z7513 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z973,Z4646,Z973,Z973⟩,⟨Z1990,(R (R (R Z5579 u26 26) u90 90) u124 124),Z1990,Z1990⟩,⟨(R u102 Z2782 102),Z6571,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R Z7698 u104 104),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z4865 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2187 106),Z5853,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2965,Z6767,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4134 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1504,Z5191,Z1504,Z1504⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6144 u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3210,(R (R Z7092 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4390 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R Z5361 u124 124),Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R Z7308 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7530 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4718,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2039,(R Z5661 u124 124),Z2039,Z2039⟩,⟨Z2806,Z6600,Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3826,(R Z7749 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1361,Z4902,Z1361,Z1361⟩,⟨Z2236,Z5935,Z2236,Z2236⟩,⟨(R u63 Z3031 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4182 u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1542,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,(R Z7194 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z761 15),Z4426,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1824,(R Z5415 u124 124),Z1824,Z1824⟩,⟨(R u113 Z2624 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,Z7360,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z194,Z3683,(R (R (R Z7549 u24 24) u88 88) u104 104),Z194⟩,⟨Z1065,(R Z4782 u124 124),Z1065,Z1065⟩,⟨(R u106 Z2112 106),(R Z5752 u124 124),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2859,(R Z6652 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R Z7799 u104 104),(R u65 Z441 65)⟩,⟨Z1399,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1399,Z1399⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5994,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3094,Z6839,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),Z4238,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5269 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6248,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4510,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1844,(R (R Z5515 u26 26) u90 90),Z1844,Z1844⟩,⟨Z2686,Z6448,Z2686,Z2686⟩,⟨Z3465,(R (R Z7408 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34618 ok34618)
