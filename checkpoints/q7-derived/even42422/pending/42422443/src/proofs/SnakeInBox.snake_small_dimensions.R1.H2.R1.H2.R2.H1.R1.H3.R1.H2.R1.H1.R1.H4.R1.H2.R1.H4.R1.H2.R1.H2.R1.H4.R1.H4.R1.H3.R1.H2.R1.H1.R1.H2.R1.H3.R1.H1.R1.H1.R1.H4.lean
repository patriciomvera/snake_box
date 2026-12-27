import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864783492532666408) (lf 57349) (lf 57349)) (node (lf 135801968320663) (lf 909834883244310596) (lf 135801968320663) (lf 135801968320663)) (lf 141302345474257) (lf 3375425)) (node (node (lf 7453250302387237781643) (lf 837769591349788726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 14228693186) (lf 8707745985290935238668) (lf 14228693186) (lf 14228693186)) (lf 59930564993069) (lf 3539325)) (node (node (lf 31337759285257) (lf 116562057658446) (lf 31337759285257) (lf 31337759285257)) (node (lf 53331750412365) (lf 15570108476) (lf 53331750412365) (lf 53331750412365)) (lf 16712130791) (lf 819740897712504856)) (node (node (lf 12953329821) (lf 9298167936022699835476) (lf 12953329821) (lf 12953329821)) (lf 6510256153) (lf 8658067569) (lf 138546787221528))) (node (node (node (lf 4630618117) (lf 8265096200508301541416) (lf 4630618117) (lf 4630618117)) (node (lf 1531963) (lf 990907373118521426) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3293511)) (node (node (lf 3154255887) (lf 9150666024534118629430) (lf 3154255887) (lf 3154255887)) (node (lf 50033081294923) (lf 115454224302100) (lf 50033081294923) (lf 50033081294923)) (lf 7449731119) (lf 878307492667850806)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (node (lf 123159329751184) (lf 120960238452816) (lf 123159329751184) (lf 123159329751184)) (lf 2056315) (lf 100059182366744)) (node (node (lf 127005875314855) (lf 909801897895477256) (lf 127005875314855) (lf 127005875314855)) (lf 9224371956933029675162) (lf 17248952545) (lf 7084306414808068325404))) (node (node (node (lf 11208302727) (lf 12885426220) (lf 11208302727) (lf 11208302727)) (node (lf 68723839311901) (lf 129751499767816) (lf 68723839311901) (lf 68723839311901)) (lf 16040911015) (lf 3244381)) (node (node (lf 79724190736521) (lf 119859653066816) (lf 79724190736521) (lf 79724190736521)) (node (lf 59929625469003) (lf 91263492096038) (lf 59929625469003) (lf 59929625469003)) (lf 13577380161132323209296) (lf 1008922877850550356)) (node (node (lf 120956816408716) (lf 963886874261880908) (lf 120956816408716) (lf 120956816408716)) (node (lf 8929188018558074372242) (lf 1062960569982206008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14020102025499227553852) (lf 963870381587218456)) (node (node (lf 127554691580040) (lf 108858027065364) (lf 127554691580040) (lf 127554691580040)) (lf 53332555702301) (lf 3490065) (lf 9298023790048298139676))) (node (node (node (lf 79174032212100) (lf 138546787221548) (lf 79174032212100) (lf 79174032212100)) (node (lf 140750441922720) (lf 114358605185036) (lf 140750441922720) (lf 140750441922720)) (lf 136355080093864) (lf 3285391)) (node (node (lf 14161207443) (lf 8265105220901695832128) (lf 14161207443) (lf 14161207443)) (node (lf 44535523139655) (lf 15838576690) (lf 44535523139655) (lf 44535523139655)) (lf 2023667) (lf 9664299024)) (node (node (lf 1237135) (lf 1117024657037197388) (lf 1237135) (lf 1237135)) (node (lf 120960574963908) (lf 8707773038774536716358) (lf 120960574963908) (lf 120960574963908)) (lf 1007727) (lf 1135012667535654936)) (node (node (lf 1433647) (lf 13289119814) (lf 1433647) (lf 1433647)) (lf 1135030266232520916) (lf 3391789) (lf 8043708243428550230044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298023796645367906344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220062870) (lf 945863680263340100) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1013431976714698912) (lf 3522881)) (node (node (lf 42334217707533) (lf 8855301946572114755638) (lf 42334217707533) (lf 42334217707533)) (node (lf 12027736550504854511682) (lf 8707773006888699510796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 68726792233005) (lf 3539327)) (node (node (lf 3959660571) (lf 131955220676686) (lf 3959660571) (lf 3959660571)) (node (lf 53331750412305) (lf 114362363281476) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 981870486713761816)) (node (node (lf 15101075617) (lf 9298167937122211463254) (lf 15101075617) (lf 15101075617)) (lf 1549304248285167640) (lf 8658034785) (lf 1117009263874179096))) (node (node (node (lf 13221568645) (lf 9298239969427482083368) (lf 13221568645) (lf 13221568645)) (node (lf 104466155389082) (lf 1062977062656868447) (lf 104466155389082) (lf 104466155389082)) (lf 7315726437) (lf 3391821)) (node (node (lf 9731956871) (lf 12482871354) (lf 9731956871) (lf 9731956871)) (node (lf 129207314800843) (lf 990899676335603732) (lf 129207314800843) (lf 129207314800843)) (lf 16175194287) (lf 1116999922857476160)) (node (node (lf 51131384569877) (lf 136354072559706) (lf 51131384569877) (lf 51131384569877)) (node (lf 131956429430928) (lf 129757136912476) (lf 131956429430928) (lf 131956429430928)) (lf 16980599027) (lf 5100634136)) (node (node (lf 1035923583082487942) (lf 1062924286098661384) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 53332555817045) (lf 3219847) (lf 9297942725255005323292))) (node (node (node (lf 11208417415) (lf 1135012667535654956) (lf 11208417415) (lf 11208417415)) (node (lf 516143) (lf 1062924286098374664) (lf 516143) (lf 516143)) (lf 9076870068535266164902) (lf 3473761)) (node (node (lf 114909770817677) (lf 138551351017536) (lf 114909770817677) (lf 114909770817677)) (node (lf 59928820162629) (lf 11408965674) (lf 59928820162629) (lf 59928820162629)) (lf 132507192074449) (lf 1117010368419266646)) (node (node (lf 778273) (lf 1135023662652096588) (lf 778273) (lf 778273)) (node (lf 6241820755) (lf 909834881834975292) (lf 6241820755) (lf 6241820755)) (lf 14020102025498287898684) (lf 1135007169977434136)) (node (node (lf 129205167055019) (lf 120952655151124) (lf 129205167055019) (lf 129205167055019)) (lf 68725718556701) (lf 3227925) (lf 117658213859356))) (node (node (node (lf 2885787659) (lf 1117015860944044076) (lf 2885787659) (lf 2885787659)) (node (lf 614467) (lf 76969840934924) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3482023)) (node (node (lf 83418980732527781374738436) (lf 9298167925027583557696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 114912858300559) (lf 13556596792) (lf 114912858300559) (lf 114912858300559)) (lf 16846315731) (lf 119856431841296)) (node (node (lf 8191210140627507527822) (lf 8043735292514105196622) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1108007568553951430) (lf 115457138689183988937637950) (lf 14362001432)) (node (node (lf 96218744414351) (lf 13959422032) (lf 96218744414351) (lf 96218744414351)) (lf 1826911) (lf 3457327) (lf 8855401011470265925660)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (node (lf 31339772715033) (lf 1062972120760156228) (lf 31339772715033) (lf 31339772715033)) (lf 843877) (lf 3227973)) (node (node (lf 86321394720907) (lf 116560447045686) (lf 86321394720907) (lf 86321394720907)) (node (lf 98531217821735768159698950) (lf 13153894420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 138554573168874) (lf 1597464)) (node (node (lf 10537361547) (lf 119860995244116) (lf 10537361547) (lf 10537361547)) (node (lf 62127843418129) (lf 129755526299716) (lf 62127843418129) (lf 62127843418129)) (lf 9150697582724241866934) (lf 819747494782369816)) (node (node (lf 1376388) (lf 9298276029010826690656) (lf 1376388) (lf 1376388)) (lf 121510733439179) (lf 8657838145) (lf 1008926169741606936))) (node (node (node (lf 1105927) (lf 12214255660) (lf 1105927) (lf 1105927)) (node (lf 35738222026797) (lf 74770817384456) (lf 35738222026797) (lf 35738222026797)) (lf 7047274567) (lf 3195219)) (node (node (lf 13892706443) (lf 1135009369000869946) (lf 13892706443) (lf 13892706443)) (node (lf 1053962173196812426) (lf 1062964968028782612) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16040911023) (lf 14362894422)) (node (node (lf 85837127663780156267462668) (lf 138553498501216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102158438002440724053245970) (lf 127550328635448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315739) (lf 138546786959384)) (node (node (lf 31338833174537) (lf 1004413776973873164) (lf 31338833174537) (lf 31338833174537)) (lf 68725718605909) (lf 3211529) (lf 7084387479601361141788))) (node (node (node (lf 1122313) (lf 14362001452) (lf 1122313) (lf 1122313)) (node (lf 1564847) (lf 76969840640012) (lf 1564847) (lf 1564847)) (lf 13282196222757368004648) (lf 3309923)) (node (node (lf 936828446616682632) (lf 1008911876090331200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 59928820162573) (lf 120957688315946) (lf 59928820162573) (lf 59928820162573)) (lf 9445818464107210014928) (lf 954842291477086224)) (node (node (lf 86441664369572614215221262) (lf 1117010363385823308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241820741) (lf 990902974870536252) (lf 6241820741) (lf 6241820741)) (lf 17249050861) (lf 1116994970222805016)) (node (node (lf 128655344099466) (lf 882796792805621798) (lf 128655344099466) (lf 128655344099466)) (lf 139103322218715) (lf 3391773) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 105564793733166) (lf 10403029131) (lf 10403029131)) (node (lf 1663171) (lf 990868890009927692) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3539321)) (node (node (lf 10182981046451145187332) (lf 13825065036) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 113813078204559) (lf 15570108472) (lf 113813078204559) (lf 113813078204559)) (lf 1990869) (lf 138548129792016)) (node (node (lf 6509830173) (lf 9298122896727891165262) (lf 6509830173) (lf 6509830173)) (lf 9076798001593970114710) (lf 2105535) (lf 16643981336)) (node (node (lf 1071961176664260750) (lf 15570108511) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778319) (lf 3309875) (lf 11274649640)))) (node (node (node (node (lf 1597579) (lf 1080956277062467624) (lf 1597579) (lf 1597579)) (node (lf 66524816023593) (lf 1062960569982378058) (lf 66524816023593) (lf 66524816023593)) (lf 106994141370981130044981282) (lf 3162439)) (node (node (lf 85771571798154) (lf 1116992771199696950) (lf 85771571798154) (lf 85771571798154)) (node (lf 1035941177349128326) (lf 14764703764) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16913400045) (lf 136352529055768)) (node (node (lf 14698111123) (lf 138552693194836) (lf 14698111123) (lf 14698111123)) (node (lf 123709085573265) (lf 114362765934666) (lf 123709085573265) (lf 123709085573265)) (lf 13872528070710259417144) (lf 954855485616750616)) (node (node (lf 100617059377319) (lf 9127583752) (lf 100617059377319) (lf 100617059377319)) (lf 121510733373595) (lf 17249050817) (lf 1135030259721961496))) (node (node (node (lf 4764803079) (lf 1135007169977434156) (lf 4764803079) (lf 4764803079)) (node (lf 68723570860077) (lf 9127264264) (lf 68723570860077) (lf 68723570860077)) (lf 16577798375) (lf 3211609)) (node (node (lf 1187857) (lf 12885524544) (lf 1187857) (lf 1187857)) (node (lf 44535388921869) (lf 108862791794726) (lf 44535388921869) (lf 44535388921869)) (lf 62129722695761) (lf 16644595832)) (node (node (lf 87971467575436) (lf 954876376337989708) (lf 87971467575436) (lf 87971467575436)) (node (lf 133605092925651) (lf 945863679390810168) (lf 133605092925651) (lf 133605092925651)) (lf 16846119099) (lf 864791188308672536)) (node (node (lf 11342766217) (lf 1564692) (lf 11342766217) (lf 11342766217)) (lf 53332555767885) (lf 3326221) (lf 864776895462899740))) (node (node (node (lf 9740061028098481635332) (lf 16912449580) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11806492703664705601568) (lf 9395732492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905372803241) (lf 3309929)) (node (node (lf 1204243) (lf 7896134310629814681664) (lf 1204243) (lf 1204243)) (node (lf 59929625468941) (lf 458802) (lf 59929625468941) (lf 59929625468941)) (lf 1153054011731804368) (lf 92368640737296)) (node (node (lf 1564833) (lf 1135026961187029068) (lf 1564833) (lf 1564833)) (node (lf 121510330785989) (lf 7453376426261984362564) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609606910172) (lf 963875879145439256)) (node (node (lf 59926403964941) (lf 1564732) (lf 59926403964941) (lf 59926403964941)) (lf 139103053766813) (lf 3162407) (lf 963856087936237596))) (node (node (node (lf 13624270987) (lf 116559910174766) (lf 13624270987) (lf 13624270987)) (node (lf 11953868503918561476612) (lf 945832893065166860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16846250155) (lf 3391869)) (node (node (lf 12282159239) (lf 15033172044) (lf 12282159239) (lf 12282159239)) (node (lf 8781650092566125297806) (lf 13556596796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2072789) (lf 9298122862643030704144)) (node (node (lf 4362346513) (lf 8043744303011894837332) (lf 4362346513) (lf 4362346513)) (lf 8120967255) (lf 1958111) (lf 117653516156952)) (node (node (lf 11289920813158002606098) (lf 107758515421240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1827023) (lf 3359035) (lf 819747496258879528))))) (node (node (node (node (node (lf 90117) (lf 7822284270745919422504) (lf 90117) (lf 90117)) (node (lf 104465886920854) (lf 1004413780731969604) (lf 104465886920854) (lf 104465886920854)) (lf 123709890896033) (lf 3408193)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 13222035588) (lf 7453376395475658784780) (lf 13222035588) (lf 13222035588)) (lf 68727060930637) (lf 3359103)) (node (node (lf 1677893641) (lf 117661569302606) (lf 1677893641) (lf 1677893641)) (node (lf 62127843434573) (lf 15838576700) (lf 62127843434573) (lf 62127843434573)) (lf 16712130775) (lf 864776894657298456)) (node (node (lf 15100813469) (lf 8265123247394833252438) (lf 15100813469) (lf 15100813469)) (lf 8120868889) (lf 8658067553) (lf 963883575726948376))) (node (node (node (lf 4630683653) (lf 9150539916047970631720) (lf 4630683653) (lf 4630683653)) (node (lf 33539064487979) (lf 1062964968028889170) (lf 33539064487979) (lf 33539064487979)) (lf 1925315) (lf 3342663)) (node (node (lf 5301739535) (lf 9298239977124063477814) (lf 5301739535) (lf 5301739535)) (node (lf 99740291233317385855918146) (lf 129749620293652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16175194347) (lf 1116999922186387510)) (node (node (lf 33537051025429) (lf 138552827412566) (lf 33537051025429) (lf 33537051025429)) (node (lf 131955422773392) (lf 127557308317776) (lf 131955422773392) (lf 131955422773392)) (lf 8389615707) (lf 102258474057752)) (node (node (lf 127004935774343) (lf 936823495659749384) (lf 127004935774343) (lf 127004935774343)) (lf 9224371956933029609626) (lf 17248952513) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 105558217064492) (lf 13355786375) (lf 13355786375)) (node (lf 68723570745373) (lf 74770817679368) (lf 68723570745373) (lf 68723570745373)) (lf 16577781959) (lf 3277149)) (node (node (lf 114908697059469) (lf 123158187999296) (lf 114908697059469) (lf 114908697059469)) (node (lf 51132458688525) (lf 882796790993584166) (lf 51132458688525) (lf 51132458688525)) (lf 13577380161132188991568) (lf 1117009268907638868)) (node (node (lf 120957017759884) (lf 981901273039798348) (lf 120957017759884) (lf 120957017759884)) (node (lf 8929206032956583854226) (lf 1062963868517138488) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025499227422780) (lf 1008906378532012056)) (node (node (lf 1400875) (lf 111057050353684) (lf 1400875) (lf 1400875)) (lf 68725987057693) (lf 3522833) (lf 10469605404))) (node (node (node (lf 756683911430455428) (lf 1008923970718318636) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 140750441922720) (lf 120955675049996) (lf 140750441922720) (lf 140750441922720)) (lf 136355549880488) (lf 3375473)) (node (node (lf 14161240211) (lf 8855401031261475225664) (lf 14161240211) (lf 14161240211)) (node (lf 100949364644900102929465358) (lf 491576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056435) (lf 113259361976336)) (node (node (lf 1564823) (lf 1135039055815114828) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 8707809069770579001418) (lf 1761367) (lf 1761367)) (lf 1007711) (lf 622616)) (node (node (lf 11142328850567594852390) (lf 13288333382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1008927827197329564) (lf 3457325) (lf 8855364982673246896156)))) (node (node (node (node (lf 1106053) (lf 11274911784) (lf 1106053) (lf 1106053)) (node (lf 35737953558569) (lf 990899676537126980) (lf 35737953558569) (lf 35737953558569)) (lf 1153045214564941984) (lf 3547567)) (node (node (lf 42334217674757) (lf 9150449851752004452406) (lf 42334217674757) (lf 42334217674757)) (node (lf 12027664488512300269574) (lf 8707854071681992327180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 110016824881924623630630988) (lf 13087408144)) (node (node (lf 6107144219) (lf 136353267253326) (lf 6107144219) (lf 6107144219)) (node (lf 62127843434513) (lf 115461874925636) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975) (lf 1008892084880637976)) (node (node (lf 319523) (lf 9298239994716249522262) (lf 319523) (lf 319523)) (lf 1549304248956256280) (lf 8658034753) (lf 1008923970718318616))) (node (node (node (lf 1155205) (lf 1135002771930857516) (lf 1155205) (lf 1155205)) (node (lf 137451705688234) (lf 630578715964833800) (lf 137451705688234) (lf 137451705688234)) (lf 7047258181) (lf 3359055)) (node (node (lf 11745239183) (lf 131953878499386) (lf 11745239183) (lf 11745239183)) (node (lf 1053962173398212802) (lf 1062957271447273492) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040943823) (lf 1597516)) (node (node (lf 51131384569869) (lf 138553095848026) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033618231379) (lf 129757942218856) (lf 50033618231379) (lf 50033618231379)) (lf 16980599019) (lf 117653515894808)) (node (node (lf 1035927981128999046) (lf 12818939916) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 53332555817037) (lf 3285391) (lf 7084369465202851627036))) (node (node (node (lf 13355901063) (lf 622636) (lf 13355901063) (lf 13355901063)) (node (lf 1581247) (lf 8707908112678497615880) (lf 1581247) (lf 1581247)) (lf 1908841) (lf 3490145)) (node (node (lf 114909770817673) (lf 927847081589702720) (lf 114909770817673) (lf 114909770817673)) (node (lf 44535388872717) (lf 11408998442) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721) (lf 1117015865977405536)) (node (node (lf 221199) (lf 981902372551442508) (lf 221199) (lf 221199)) (node (lf 5704933445) (lf 990899676335603772) (lf 5704933445) (lf 5704933445)) (lf 16980599021) (lf 864793387331960856)) (node (node (lf 102266259726474) (lf 127550328922132) (lf 102266259726474) (lf 102266259726474)) (lf 68725718491165) (lf 3277077) (lf 119857237147676))) (node (node (node (lf 5033271307) (lf 1135030259721961516) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 882782497342423052) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3506545)) (node (node (lf 10182981046451145187346) (lf 9150666030031676768320) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 131405666967751) (lf 13959299128) (lf 131405666967751) (lf 131405666967751)) (lf 16980582643) (lf 123154966773776)) (node (node (lf 2214830105) (lf 8265105228598277226574) (lf 2214830105) (lf 2214830105)) (lf 999917328870719638) (lf 2105595) (lf 14630469656)) (node (node (lf 131403384971431) (lf 14093639762) (lf 131403384971431) (lf 131403384971431)) (lf 794719) (lf 3522863) (lf 8855446047466539712540)))) (node (node (node (node (lf 1138823) (lf 123156577386536) (lf 1138823) (lf 1138823)) (node (lf 66524279136297) (lf 990900776048754758) (lf 66524279136297) (lf 66524279136297)) (lf 942181) (lf 3260741)) (node (node (lf 86321394720901) (lf 131953610063926) (lf 86321394720901) (lf 86321394720901)) (node (lf 127008023109831) (lf 13556596756) (lf 127008023109831) (lf 127008023109831)) (lf 138554573168874) (lf 116561319460888)) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (node (lf 62128917192721) (lf 114362497499206) (lf 62128917192721) (lf 62128917192721)) (lf 2039929) (lf 864783491727163416)) (node (node (lf 1368103) (lf 9298276037806919712880) (lf 1368103) (lf 1368103)) (lf 138003542139091) (lf 17249050873) (lf 1135026961187029016))) (node (node (node (lf 1006706695) (lf 100060658843692) (lf 1006706695) (lf 1006706695)) (node (lf 35738222026781) (lf 1062924286098046984) (lf 35738222026781) (lf 35738222026781)) (lf 7047274535) (lf 3277139)) (node (node (lf 11745222791) (lf 8265105217603160948794) (lf 11745222791) (lf 11745222791)) (node (lf 44535388921925) (lf 11140530214) (lf 44535388921925) (lf 44535388921925)) (lf 16040714415) (lf 14631329882)) (node (node (lf 85837127663781805736230924) (lf 136355548954736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102158438020455122562727954) (lf 129749620326456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315707) (lf 864786790262095896)) (node (node (lf 57728185999399) (lf 1004417075508805644) (lf 57728185999399) (lf 57728185999399)) (lf 68725718605901) (lf 3260681) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 15033172012) (lf 22541666230281) (lf 22541666230281)) (node (lf 1581121) (lf 91268860657676) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 3178857)) (node (node (lf 936836693155233932) (lf 1080969471202000960) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 59929625468997) (lf 127554758180906) (lf 59929625468997) (lf 59929625468997)) (lf 1153054011731837160) (lf 1116971880478343184)) (node (node (lf 1319067) (lf 1135024762163740748) (lf 1319067) (lf 1319067)) (node (lf 6241820693) (lf 1062964968028782652) (lf 6241820693) (lf 6241820693)) (lf 17249050845) (lf 1135009369000722456)) (node (node (lf 1053944579064422538) (lf 12819185706) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 123709890977949) (lf 3490077) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 8265006131814288850990) (lf 11476770955) (lf 11476770955)) (node (lf 1728707) (lf 1044912086343680012) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3187075)) (node (node (lf 5838675991) (lf 14227767372) (lf 5838675991) (lf 5838675991)) (node (lf 131405532684431) (lf 15838576696) (lf 131405532684431) (lf 131405532684431)) (lf 16980582613) (lf 1116971880478769168)) (node (node (lf 2214797329) (lf 8855419053356566134862) (lf 2214797329) (lf 2214797329)) (lf 6510272597) (lf 2056439) (lf 16912449560)) (node (node (lf 1071961176664227982) (lf 15838576703) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843423) (lf 3178809) (lf 1080956277062205480)))) (node (node (node (node (lf 873778601320824964) (lf 1116985074618302504) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 66524816023577) (lf 1062972121162809418) (lf 66524816023577) (lf 66524816023577)) (lf 1925351) (lf 3211591)) (node (node (lf 85771370446980) (lf 1135007169977614390) (lf 85771370446980) (lf 85771370446980)) (node (lf 1035945575395639430) (lf 15838576660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999) (lf 13087506460)) (node (node (lf 12550627467) (lf 119861129461846) (lf 12550627467) (lf 12550627467)) (node (lf 132505178595473) (lf 120959835799626) (lf 132505178595473) (lf 132505178595473)) (lf 16712130793) (lf 963862685005709336)) (node (node (lf 96218610196615) (lf 74773166489608) (lf 96218610196615) (lf 96218610196615)) (lf 138003407855819) (lf 17249018097) (lf 1117024657037197336))) (node (node (node (lf 4765048839) (lf 12482723884) (lf 4765048839) (lf 4765048839)) (node (lf 68723570860061) (lf 9127297032) (lf 68723570860061) (lf 68723570860061)) (lf 15638257863) (lf 3277145)) (node (node (lf 44531361882121) (lf 113262583201856) (lf 44531361882121) (lf 44531361882121)) (node (lf 51132458688581) (lf 114360350015526) (lf 51132458688581) (lf 51132458688581)) (lf 13577380161132323242088) (lf 16913031292)) (node (node (lf 990879889489084556) (lf 963883575726948428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211795902611) (lf 990899676335603768) (lf 118211795902611) (lf 118211795902611)) (lf 2072701) (lf 12214255640)) (node (node (lf 15637749927) (lf 778260) (lf 15637749927) (lf 15637749927)) (lf 68725987057749) (lf 3375377) (lf 8265006121918684200988))) (node (node (node (lf 9740061028098951421956) (lf 116553870311468) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11806492703664705568800) (lf 107761535320076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136355549880550) (lf 3342697)) (node (node (lf 3422724115) (lf 8043708263219759530048) (lf 3422724115) (lf 3422724115)) (node (lf 100344827939109294114947084) (lf 491570) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153054011597586640) (lf 9664036880)) (node (node (lf 1826977) (lf 1080987063388209228) (lf 1826977) (lf 1826977)) (node (lf 14832804051) (lf 7748542345840383574084) (lf 14832804051) (lf 14832804051)) (lf 1056891) (lf 1008911876090232856)) (node (node (lf 59927477723149) (lf 13154902084) (lf 59927477723149) (lf 59927477723149)) (lf 139103322218709) (lf 3211559) (lf 981870486714155036))) (node (node (node (lf 11476885643) (lf 123156980039726) (lf 11476885643) (lf 11476885643)) (node (lf 11953940561512599404548) (lf 1062926485121630220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15772246187) (lf 3416479)) (node (node (lf 14429642887) (lf 16107044940) (lf 14429642887) (lf 14429642887)) (node (lf 8781650092566125265038) (lf 13959299132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 138555110080724) (lf 9150593946049359642640)) (node (node (lf 6509830161) (lf 8265105231896812109908) (lf 6509830161) (lf 6509830161)) (lf 6510272537) (lf 1958079) (lf 123151745384472)) (node (node (lf 11289920815357025861650) (lf 127550328922168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1843297) (lf 3391803) (lf 7822239234749645635624))))) (node (node (node (node (node (lf 155653) (lf 8265006128515753967656) (lf 155653) (lf 155653)) (node (lf 135252682399910) (lf 936856481008582724) (lf 135252682399910) (lf 135252682399910)) (lf 141302345474209) (lf 3473729)) (node (node (lf 24740957921293) (lf 864791189114060854) (lf 24740957921293) (lf 24740957921293)) (node (lf 116561454579844) (lf 7748542315054057996300) (lf 116561454579844) (lf 116561454579844)) (lf 68727060930605) (lf 3383707)) (node (node (lf 3825410069) (lf 119860592590926) (lf 3825410069) (lf 3825410069)) (node (lf 44535523155985) (lf 108864805060676) (lf 44535523155985) (lf 44535523155985)) (lf 16712130743) (lf 10469212184)) (node (node (lf 12953329809) (lf 8855446079352376918102) (lf 12953329809) (lf 12953329809)) (lf 8120967193) (lf 8658067521) (lf 981897974504865816))) (node (node (node (lf 9463472261) (lf 8265105207707556298792) (lf 9463472261) (lf 9463472261)) (node (lf 94905178124558541550600218) (lf 1044956066809110620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990851) (lf 3162443)) (node (node (lf 5301985295) (lf 105565599039546) (lf 5301985295) (lf 5301985295)) (node (lf 99739700883462732043010058) (lf 129749620326420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194343) (lf 981891933633462330)) (node (node (lf 33537050976269) (lf 123159932829786) (lf 33537050976269) (lf 33537050976269)) (node (lf 1080987069898670224) (lf 129756331606096) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8389615675) (lf 105557411594264)) (node (node (lf 819750800968704134) (lf 945830694914506760) (lf 819750800968704134) (lf 819750800968704134)) (lf 9224371956382669815962) (lf 17248821441) (lf 9297915703657241051164))) (node (node (node (lf 11208351879) (lf 1008911876090232876) (lf 11208351879) (lf 11208351879)) (node (lf 532543) (lf 882780298319167496) (lf 532543) (lf 532543)) (lf 16577781927) (lf 3318163)) (node (node (lf 88520417976457) (lf 131954281152576) (lf 88520417976457) (lf 88520417976457)) (node (lf 59928551710733) (lf 891803990382542886) (lf 59928551710733) (lf 59928551710733)) (lf 132507192107241) (lf 981902379597906006)) (node (node (lf 270363) (lf 1008922871206674508) (lf 270363) (lf 270363)) (node (lf 8929206034056095482002) (lf 1062970465587003448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672121417788) (lf 1080963973643681816)) (node (node (lf 32438747504683) (lf 114355585286164) (lf 32438747504683) (lf 32438747504683)) (lf 68725718556749) (lf 3178773) (lf 113260167282716))) (node (node (node (lf 92368641532038) (lf 1117010363385823276) (lf 92368641532038) (lf 92368641532038)) (node (lf 565315) (lf 127552744914956) (lf 565315) (lf 565315)) (lf 1925227) (lf 3408241)) (node (node (lf 115459056910483) (lf 8855446067257749012544) (lf 115459056910483) (lf 115459056910483)) (node (lf 114912858300615) (lf 13153894456) (lf 114912858300615) (lf 114912858300615)) (lf 1990867) (lf 116557896908816)) (node (node (lf 1564815) (lf 1135043453861691468) (lf 1564815) (lf 1564815)) (lf 5839151175) (lf 974943) (lf 13825064984)) (node (node (lf 11142328850567594852366) (lf 13557555274) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1135030266232520860) (lf 3359023) (lf 9298113862040845713436)))) (node (node (node (node (lf 1138821) (lf 113260972589096) (lf 1138821) (lf 1138821)) (node (lf 35737953558553) (lf 1044942872669577284) (lf 35737953558553) (lf 35737953558553)) (lf 9445746397716005126304) (lf 3178821)) (node (node (lf 42334217805837) (lf 9298023804341949300790) (lf 42334217805837) (lf 42334217805837)) (node (lf 12027736546106338197510) (lf 458772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 110016824868412175078228012) (lf 107214597963800)) (node (node (lf 6107389979) (lf 138552290541646) (lf 6107389979) (lf 6107389979)) (node (lf 62128917192781) (lf 120959433146436) (lf 62128917192781) (lf 62128917192781)) (lf 16577781943) (lf 1116978477548142616)) (node (node (lf 417827) (lf 9150666047623862812768) (lf 417827) (lf 417827)) (lf 51133398278219) (lf 8657969249) (lf 1080981565829988376))) (node (node (node (lf 13221601413) (lf 837769590141796396) (lf 13221601413) (lf 13221601413)) (node (lf 137451705688218) (lf 630578718380752904) (lf 137451705688218) (lf 137451705688218)) (lf 7315693637) (lf 3211601)) (node (node (lf 13892722831) (lf 136351925076026) (lf 13892722831) (lf 13892722831)) (node (lf 981897982089117834) (lf 945866977925742612) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040943791) (lf 13826023502)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102158438020456222141603906) (lf 107756703416376) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599003) (lf 123151745122328)) (node (node (lf 1035927981531652230) (lf 9396019212) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68725987057755) (lf 3326211) (lf 9150404801462079504412))) (node (node (node (lf 13356032135) (lf 13825065004) (lf 13356032135) (lf 13356032135)) (node (lf 1564859) (lf 9395404812) (lf 1564859) (lf 1564859)) (lf 66528037642281) (lf 3514795)) (node (node (lf 720655664502898824) (lf 963875879145537600) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59929625501773) (lf 107763548586026) (lf 59929625501773) (lf 59929625501773)) (lf 141303419347153) (lf 819734300642705424)) (node (node (lf 778267) (lf 1008923970718318668) (lf 778267) (lf 778267)) (node (lf 5704933397) (lf 1062957271447273532) (lf 5704933397) (lf 5704933397)) (lf 16980599005) (lf 12482723864)) (node (node (lf 128655344124075) (lf 129749620613140) (lf 128655344124075) (lf 128655344124075)) (lf 105180088500219139439820828) (lf 3293461) (lf 123155772080156))) (node (node (node (lf 5033517067) (lf 1117024657037197356) (lf 5033517067) (lf 5033517067)) (node (lf 1614019) (lf 909804095509299212) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3539313)) (node (node (lf 10182981044251920580612) (lf 9298239982621621616704) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 114912858267791) (lf 14093533240) (lf 114912858267791) (lf 114912858267791)) (lf 2040051) (lf 131951059927056)) (node (node (lf 2214830097) (lf 8855401038958056620110) (lf 2214830097) (lf 2214830097)) (lf 1108007568553951382) (lf 2105591) (lf 15033171992)) (node (node (lf 855780147877691534) (lf 14967079004) (lf 855780147877691534) (lf 855780147877691534)) (lf 778331) (lf 3162419) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (node (lf 66524279136281) (lf 1004417079669555274) (lf 66524279136281) (lf 66524279136281)) (lf 876647) (lf 3293509)) (node (node (lf 702640716170477700) (lf 136351656640566) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1035945575865442498) (lf 13959299092) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16108069098) (lf 117660831105048)) (node (node (lf 14698127515) (lf 131955623329876) (lf 14698127515) (lf 14698127515)) (node (lf 12396644407632502292496) (lf 115462009143366) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 66528440295481) (lf 11274616856)) (node (node (lf 88859811084653856798556166) (lf 74773166194696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 121510733439131) (lf 17249050865) (lf 1080987063388209176))) (node (node (node (lf 1543577607) (lf 1008906378532012076) (lf 1543577607) (lf 1543577607)) (node (lf 68723839311931) (lf 91268592222216) (lf 68723839311931) (lf 68723839311931)) (lf 6912794663) (lf 3293523)) (node (node (lf 13892706439) (lf 9150593969139103825978) (lf 13892706439) (lf 13892706439)) (node (lf 51132727140427) (lf 11140562982) (lf 51132727140427) (lf 51132727140427)) (lf 8855513644349823500462) (lf 15033983072)) (node (node (lf 121506572230797) (lf 138554572243056) (lf 121506572230797) (lf 121506572230797)) (node (lf 102158438020456222074355730) (lf 909834881834975288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250203) (lf 11677319192)) (node (node (lf 57727112241161) (lf 1062972117002059788) (lf 57727112241161) (lf 57727112241161)) (lf 51133398229021) (lf 3293449) (lf 9297996768450533867548))) (node (node (node (lf 79790579942186610048679940) (lf 16107044908) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11806492703664705601592) (lf 93467883945996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 132506789404841) (lf 3211625)) (node (node (lf 936836693155233928) (lf 1116998268757835840) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 51132458639373) (lf 129753781469226) (lf 51132458639373) (lf 51132458639373)) (lf 1085498367919587536) (lf 85771570872336)) (node (node (lf 1319063) (lf 1008926169741606988) (lf 1319063) (lf 1319063)) (node (lf 5704818709) (lf 1062970465587003452) (lf 5704818709) (lf 5704818709)) (lf 141304224653533) (lf 12885426200)) (node (node (lf 33538124898317) (lf 1564722) (lf 33538124898317) (lf 33538124898317)) (lf 139103053766869) (lf 3522845) (lf 927827290380402716))) (node (node (node (lf 13624254603) (lf 11677564974) (lf 13624254603) (lf 13624254603)) (node (lf 1613893) (lf 1062926485121597452) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3219847)) (node (node (lf 12282159251) (lf 14362001484) (lf 12282159251) (lf 12282159251)) (node (lf 8781650092566125297862) (lf 13153894460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2072825) (lf 7896161305839299887120)) (node (node (lf 4362346521) (lf 9150566958536455831630) (lf 4362346521) (lf 4362346521)) (lf 8120885333) (lf 2056431) (lf 113254932774936)) (node (node (lf 8781505959233624260750) (lf 15839256684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827035) (lf 3277113) (lf 7084369471799921393704)))) (node (node (node (node (lf 1409359877) (lf 1134999473396219944) (lf 1409359877) (lf 1409359877)) (node (lf 66524279021593) (lf 990906273606893648) (lf 66524279021593) (lf 66524279021593)) (lf 1990887) (lf 3227975)) (node (node (lf 85771571798148) (lf 8265105215404137693238) (lf 85771571798148) (lf 85771571798148)) (node (lf 8486466157489704943750) (lf 4026990612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211023) (lf 963877533110681628)) (node (node (lf 14698111115) (lf 123159664394326) (lf 14698111115) (lf 14698111115)) (node (lf 132506252353681) (lf 127556905664586) (lf 132506252353681) (lf 132506252353681)) (lf 17249018089) (lf 1008898681950502936)) (node (node (lf 127005338443943) (lf 74773166522376) (lf 127005338443943) (lf 127005338443943)) (lf 9224371956933029675210) (lf 17249018081) (lf 1135039055815114776))) (node (node (node (lf 9597689991) (lf 102259682132012) (lf 9597689991) (lf 9597689991)) (node (lf 35738221912093) (lf 114358336749576) (lf 35738221912093) (lf 35738221912093)) (lf 15638257831) (lf 3391835)) (node (node (lf 10035389081661512728588) (lf 116561118134336) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 59928551710789) (lf 127554489745446) (lf 59928551710789) (lf 59928551710789)) (lf 13577312605488510992464) (lf 117660831105100)) (node (node (lf 120957017759898) (lf 981897974504865868) (lf 120957017759898) (lf 120957017759898)) (node (lf 133605361377491) (lf 1044942872669356088) (lf 133605361377491) (lf 133605361377491)) (lf 68726792364093) (lf 100060658843672)) (node (node (lf 128104447402121) (lf 6375751700) (lf 128104447402121) (lf 128104447402121)) (lf 53332555767837) (lf 3408145) (lf 8855301932278463594524))) (node (node (node (lf 92918464454791) (lf 123151745384492) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953567392) (lf 108861046964236) (lf 12953567392) (lf 12953567392)) (lf 1117024664621465768) (lf 3244397)) (node (node (lf 5570207763) (lf 7896161332227578953792) (lf 5570207763) (lf 5570207763)) (node (lf 100344827939109294114897932) (lf 13153894450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1990771) (lf 102264245534736)) (node (node (lf 1269911) (lf 1117015860944044108) (lf 1269911) (lf 1269911)) (node (lf 14295916741) (lf 8117513256112264724548) (lf 14295916741) (lf 14295916741)) (lf 1056879) (lf 1080969471201902616)) (node (node (lf 11068532865973856059404) (lf 13154115652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 123709890928797) (lf 3309863) (lf 1134992876326453276))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (node (lf 11953940565910645915652) (lf 7453367388276404027404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9224444023324234301610) (lf 3473789)) (node (node (lf 14429905047) (lf 16643981388) (lf 14429905047) (lf 14429905047)) (node (lf 8781650092016033906830) (lf 14093533244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147479) (lf 9150666003643397701648)) (node (node (lf 6510092321) (lf 8855401042256591503444) (lf 6510092321) (lf 6510092321)) (lf 8120885273) (lf 9445859000902036996286) (lf 131948912148504)) (node (node (lf 1499191) (lf 129749620613176) (lf 1499191) (lf 1499191)) (lf 6510321745) (lf 3473723) (lf 9150404808059149271080))))) (node (node (node (node (node (lf 155655) (lf 9150449844055423057960) (lf 155655) (lf 155655)) (node (lf 135252682399894) (lf 1004417079266902084) (lf 135252682399894) (lf 135252682399894)) (lf 1153045214564942032) (lf 3506497)) (node (node (lf 42333143965709) (lf 7822284278442500816950) (lf 42333143965709) (lf 42333143965709)) (node (lf 116561454579844) (lf 8117477196528920117260) (lf 116561454579844) (lf 116561454579844)) (lf 62129722466349) (lf 3408255)) (node (node (lf 3825410057) (lf 123159127523406) (lf 3825410057) (lf 3825410057)) (node (lf 62128917192783) (lf 111063828348996) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 954848888546885656)) (node (node (lf 15100813457) (lf 9150593984532266614870) (lf 15100813457) (lf 15100813457)) (lf 1549291054145634328) (lf 8658034801) (lf 1080980466318344216))) (node (node (node (lf 1122437) (lf 9150593959243499175976) (lf 1122437) (lf 1122437)) (node (lf 138001260044443) (lf 1062970465587028060) (lf 138001260044443) (lf 138001260044443)) (lf 133056612319426) (lf 3244363)) (node (node (lf 9731956875) (lf 9298023806540972556346) (lf 9731956875) (lf 9731956875)) (node (lf 99740291179273090748661770) (lf 945863679390810132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194319) (lf 13087801408)) (node (node (lf 51129237020685) (lf 131956025983066) (lf 51129237020685) (lf 51129237020685)) (node (lf 1080987069898670224) (lf 129756465823826) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8255135803) (lf 360472)) (node (node (lf 1035927981531660455) (lf 990866691188293640) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1810525) (lf 3187075) (lf 10469343260))) (node (node (node (lf 13355835527) (lf 1116998268757737516) (lf 13355835527) (lf 13355835527)) (node (lf 516155) (lf 1062924286098341896) (lf 516155) (lf 516155)) (lf 15503777959) (lf 3408225)) (node (node (lf 114908697043081) (lf 136352327729216) (lf 114908697043081) (lf 114908697043081)) (node (lf 51132727140421) (lf 8707908129171172032550) (lf 51132727140421) (lf 51132727140421)) (lf 132507192107217) (lf 1008923977362178134)) (node (node (lf 270351) (lf 1080980466318344268) (lf 270351) (lf 270351)) (node (lf 1744981) (lf 1062977062656868408) (lf 1744981) (lf 1744981)) (lf 14020088513050138345532) (lf 1116992771199516696)) (node (node (lf 102816082649227) (lf 115455096930324) (lf 102816082649227) (lf 102816082649227)) (lf 51132995575837) (lf 3195157) (lf 116558702215196))) (node (node (node (lf 92368641532036) (lf 1080987063388209196) (lf 92368641532036) (lf 92368641532036)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 7315742795) (lf 3457393)) (node (node (lf 46731190542357) (lf 9150593972437638709312) (lf 46731190542357) (lf 46731190542357)) (node (lf 131405666967755) (lf 13288128568) (lf 131405666967755) (lf 131405666967755)) (lf 16577880275) (lf 117657408552976)) (node (node (lf 1826959) (lf 7896161339924160348238) (lf 1826959) (lf 1826959)) (lf 135804116164807) (lf 909407) (lf 14227767320)) (node (node (lf 11142328850567594819598) (lf 14966931530) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1135030266232471708) (lf 3408175) (lf 8265105201110486532124)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (node (lf 66524816023607) (lf 1062957271447494724) (lf 66524816023607) (lf 66524816023607)) (lf 1153045214564843680) (lf 3195205)) (node (node (lf 81000834017453136196747268) (lf 12214435894) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12027736550504384708614) (lf 491540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104396091627) (lf 107215269134360)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (node (lf 53331750395921) (lf 127556503011396) (lf 53331750395921) (lf 53331750395921)) (lf 16577650871) (lf 1134992876326060056)) (node (node (lf 1384581) (lf 9298240000213807661152) (lf 1384581) (lf 1384581)) (lf 104576584825608357357895706) (lf 8657969217) (lf 1117010363385823256))) (node (node (node (lf 1613957) (lf 864791188308672556) (lf 1613957) (lf 1613957)) (node (lf 1126004372998013082) (lf 9126969352) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892455) (lf 3162451)) (node (node (lf 11745222795) (lf 138550948364346) (lf 11745222795) (lf 11745222795)) (node (lf 1053955576127045770) (lf 990907372917112852) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040911055) (lf 14228676692)) (node (node (lf 85837127663781805736280076) (lf 136354475212896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102157552558725185994768402) (lf 111055640952888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971) (lf 136347495268376)) (node (node (lf 1384489) (lf 1004410478438940684) (lf 1384489) (lf 1384489)) (lf 53332555816989) (lf 3178761) (lf 9297978754052024352796))) (node (node (node (lf 7305658333200028598407) (lf 14227767340) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564855) (lf 76969572204556) (lf 1564855) (lf 1564855)) (lf 13282160193960349040680) (lf 3162467)) (node (node (lf 7674566190327676371080) (lf 981890277923455040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 51132727140365) (lf 111062083518506) (lf 51132727140365) (lf 51132727140365)) (lf 141303419314385) (lf 9663873040)) (node (node (lf 778255) (lf 1080981565829988428) (lf 778255) (lf 778255)) (node (lf 46734814781461) (lf 1062958370958917692) (lf 46734814781461) (lf 46734814781461)) (lf 139105067180253) (lf 1008908577555300376)) (node (node (lf 128654538793098) (lf 12819152934) (lf 128654538793098) (lf 128654538793098)) (lf 123709890978005) (lf 3326229) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 1135043453861691436) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 936825693676175372) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 3252619)) (node (node (lf 10182981046450943836164) (lf 9298276011418640646208) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131405532717255) (lf 14764703800) (lf 131405532717255) (lf 131405532717255)) (lf 2072819) (lf 136349106503696)) (node (node (lf 4362346525) (lf 9150548944137946316878) (lf 4362346525) (lf 4362346525)) (lf 1108007568553853078) (lf 2105583) (lf 16107044888)) (node (node (lf 1071961176664260774) (lf 15570821224) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778327) (lf 3195187) (lf 9298239962830412316700)))) (node (node (node (node (lf 1204363) (lf 136350717116456) (lf 1204363) (lf 1204363)) (node (lf 35737953443865) (lf 990902975072010314) (lf 35737953443865) (lf 35737953443865)) (lf 942183) (lf 3342661)) (node (node (lf 79174300680324) (lf 138550679928886) (lf 79174300680324) (lf 79174300680324)) (node (lf 963883583311200390) (lf 14093533204) (lf 963883583311200390) (lf 963883583311200390)) (lf 16913375466) (lf 123158389325848)) (node (node (lf 12550627475) (lf 136353669906516) (lf 12550627475) (lf 12550627475)) (node (lf 132506252353743) (lf 129755660517446) (lf 132506252353743) (lf 132506252353743)) (lf 8121032761) (lf 92364077334552)) (node (node (lf 88859811120682653817520134) (lf 12818907144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 138003542139083) (lf 17249050849) (lf 1117015860944044056))) (node (node (node (lf 2617319431) (lf 1116992771199516716) (lf 2617319431) (lf 2617319431)) (node (lf 33539064438813) (lf 8707610875103090622472) (lf 33539064438813) (lf 33539064438813)) (lf 16040927463) (lf 3178841)) (node (node (lf 13892968591) (lf 9298276008120105762874) (lf 13892968591) (lf 13892968591)) (node (lf 59928820162635) (lf 107763280150566) (lf 59928820162635) (lf 59928820162635)) (lf 1974385) (lf 16107724912)) (node (node (lf 121506840682637) (lf 138555109113976) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410953392339) (lf 936856480001851448) (lf 120410953392339) (lf 120410953392339)) (lf 16846250171) (lf 837769590141796376)) (node (node (lf 57728185999369) (lf 91265840758804) (lf 57728185999369) (lf 57728185999369)) (lf 68725718605853) (lf 3326217) (lf 105563585773596))) (node (node (node (lf 9740061023700435124228) (lf 16643981356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96718788228421268288241696) (lf 9395699724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835915945) (lf 3260777)) (node (node (lf 936836693155217544) (lf 1135012667535753280) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 59928551661581) (lf 1044928579018096682) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731837136) (lf 7600761199080276983824)) (node (node (lf 1319055) (lf 1117012562409111628) (lf 1319055) (lf 1319055)) (node (lf 51132995510293) (lf 1062977062656868412) (lf 51132995510293) (lf 51132995510293)) (lf 16980484317) (lf 105558217064472)) (node (node (lf 59927477723179) (lf 1564728) (lf 59927477723179) (lf 59927477723179)) (lf 121510733455517) (lf 3473695) (lf 954848888547278876))) (node (node (node (lf 11476787339) (lf 113261375242286) (lf 11476787339) (lf 11476787339)) (node (lf 11953940565911115702338) (lf 882782497342455820) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16846250187) (lf 3375485)) (node (node (lf 14429642899) (lf 14630469708) (lf 14429642899) (lf 14429642899)) (node (lf 8191291231262545068174) (lf 13288128572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2040021) (lf 8855401004873196158992)) (node (node (lf 6509830169) (lf 9298140911126400680014) (lf 6509830169) (lf 6509830169)) (lf 5839167513) (lf 2023663) (lf 116553870311448)) (node (node (lf 11289668611578869858322) (lf 15838576735) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1827031) (lf 3309881) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 7896161319033439420456) (lf 4630585349) (lf 4630585349)) (node (lf 11511308765289750265880) (lf 1062963868517261392) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892547) (lf 3260743)) (node (node (lf 1171471) (lf 9150593966940080570422) (lf 1171471) (lf 1171471)) (node (lf 1663051) (lf 107756703383572) (lf 1663051) (lf 1663051)) (lf 7584210991) (lf 13087653934)) (node (node (lf 14698373275) (lf 131955757547606) (lf 14698373275) (lf 14698373275)) (node (lf 131956429430990) (lf 129755928952906) (lf 131956429430990) (lf 131956429430990)) (lf 140754200477928) (lf 1116985074618007576)) (node (node (lf 100616656707719) (lf 882780300131205128) (lf 100616656707719) (lf 100616656707719)) (lf 8191345281055680184474) (lf 17249018049) (lf 1135043453861691416))) (node (node (node (lf 10134560903) (lf 954865381221548076) (lf 10134560903) (lf 10134560903)) (node (lf 68723839311917) (lf 127552476479496) (lf 68723839311917) (lf 68723839311917)) (lf 16040911047) (lf 3490139)) (node (node (lf 10035389081661512728584) (lf 117660629778496) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 42336231399437) (lf 129753513033766) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161132323242064) (lf 963886881576763476)) (node (node (lf 990879889489084556) (lf 1135020364117164108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8929206034056162730178) (lf 1062957271447273528) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 14020102025499227553884) (lf 954863182198259736)) (node (node (lf 15637749897) (lf 107758515421204) (lf 15637749897) (lf 15637749897)) (lf 68725987057741) (lf 3457297) (lf 9150449837458353291292))) (node (node (node (lf 92918464454789) (lf 136347495530540) (lf 92918464454789) (lf 92918464454789)) (node (lf 17181450430) (lf 111060070252556) (lf 17181450430) (lf 17181450430)) (lf 131957033582760) (lf 3342701)) (node (node (lf 5570453523) (lf 8265096213702441074752) (lf 5570453523) (lf 5570453523)) (node (lf 1695823) (lf 13959299122) (lf 1695823) (lf 1695823)) (lf 7718199347) (lf 105562780467216)) (node (node (lf 1269903) (lf 1135030259721961548) (lf 1269903) (lf 1269903)) (node (lf 14832804037) (lf 8707809066472044118084) (lf 14832804037) (lf 14832804037)) (lf 1056863) (lf 1116998268757737496)) (node (node (lf 1351139265865949196) (lf 14966882372) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 139103322218653) (lf 3375405) (lf 7896134290838605381660))) (node (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (node (lf 97926681115943859833552900) (lf 8117450174931155845132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941613) (lf 3506557)) (node (node (lf 963870385950048390) (lf 16912449612) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1712209) (lf 14764703804) (lf 1712209) (lf 1712209)) (lf 16712130803) (lf 85764859985944)) (node (node (lf 10805813393) (lf 8855446078252865290324) (lf 10805813393) (lf 10805813393)) (lf 8120967253) (lf 8658067577) (lf 136347495530520)) (node (node (lf 31339772796967) (lf 107758515421244) (lf 31339772796967) (lf 31339772796967)) (lf 106390194929471084095471648) (lf 3350935) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p18678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa461338290865b09ac196433584d60cd2197c26b065d0e3e1f6838e85c70fc417146098c1618222f5c60b0bd5170e30585c28ba719342e945ff8c9a18fa2e0c64d0b8100262ff80088b7317fc2dc45b78bfe16da31ac6450c69198633486668bd319a42f445e38cd2178a328c67b0cf118f633d863c8c5319ec31445fb8cf617ea2f0c67b0bc1175e34285d68c571a1431545f98d0a17e2321c6610c8518ee330863a8beb19842fa46418cde1902313c66f0c4d18e633a86388c5b19d431644198ce61062317c6730c5d15a634485688c9f1a1c2b445d78d0615a220cc64f083116b6328841882a3175c0a840098b5a0022112c24704490a9613482a4854709a4151433384d60cca557c355155d30360dc8a7894a30934528428584da0a12033c3f500cd2da61368b6897e709345f94bc982f62f225cfc591173d2ee61388bb8977709c45dd4ba584e22e925cdc18317352ebe1388bae972f099c5cb4b8984a22e2232ac24d0ca907d612881f485fb0fe417e4c0b84e22da21cec3f507390a1e1368286850309b414042ad84e20ab2155c27105550bde1fc82f685eb0fe417a42fb87f20bea102c24f040908261278208867f09cc19f422b849a08aa114c24d04510d161398344853709bc14d437187ee0dc21b7c3f706dd0db61fb836c8407093c1014207849e081a14ec26f05390a661378298852b09bc14a429784de0a5a157c271055d0ac613882b0868709cc1a1436987ee0da21b5c3f706d5097e125825e84bb092c12e440b87e6102a1d2c3f507490e861fa83a0873f0fd41cf43a387ea0e8a204c3f30811101e1f98406881b0fcc2064bfb84de2fea604c181179d2e3e1fb8b8e9723093c5c84c07805a2df2602c02304f903be0778c0397ae09f2600c4a909a52ffe0c0826097fb123c2134bfb809a111c14e4bf9816602bc00d427d84ca09f25f8c3db08152a6654c8aff024a298a3fbcbf917e21c5410687f697e3085c5f84bf98eaa220c10887fe97ef09440558b8894f3009c0c84a778322002c0d545d58c161752528c52f04550a1601482848feb10f4230473987060dfc1ba878a8e27129425184268e231ce43fa8713041e1c423fac21b042a1fd239cc21d0426086439c47fd84ca008c0768bd704f91d1e3fe87468ebf1dc402986ee8ea31d7c3a882310e5d222e53c8a51069e29da403c27108f6109a116c24d04591ff64038217041a1ff2403c8070422222a3a3c7470e3e082c3af4bf5888a11042be41f9831a07e25f9c52f04590d06139834097e31cec10587548b6b196432285b496ff10f40d345e596fe1792117c24d045d2fbe126852f045d2fb623d807f03a107ce12881f297d7092c0c0825c94ab295452c81d714cd2fa6215845083df07bc5f3c4b1095a109a13cc26504f12f9637087c3010a212a543ca8717ca23d4373808910a12f961be8be38fa2215c04688fc950f1d8c36780890e4d2a061be837b125d29fe38686d3010a1cba527c1070206293a53eca7d150229fc15e8a8a950329f454382bb15012a26215827c950f0b0453eca89150e0b4c53e4be1947202ec52b4bdf951a040c51c4bdd8ae615ac28f4bdb8b02150a5ecc02104ff10b413f46158c8a18522e6c6450b992f5e30b85cf8bfe173a5eac02f03212dd62238b7485f30fcc18c80ad05f12f4e2d2818904c12f4633c867b0cc92f3e2cc8260979b127c24284be9797161412b4bc987d6163418983fe978f0614130486b830e0272207c5a5081d17b633985ec81af035c242848712bd035e42e848310d5034606b815701a1103e1f98189081d2f1605680ce9787109c2758490978316c4307477786e60dec3bb4b9f848a2e7a5dfc01f04f52ef60158190977701d41564bb9822a04441564bb787ee2de400d810f02d12ed634285e49767191c2e8c67b0ba12ec62958529084d027605580d481330264006809c975f01d41574bad964a0af458c42638496167c1314bab88ee0aac29884269753052c05e43d98a5a0f642ac4ba782160e3a5c2c3f9016e2e125d2c07505612e8e1f5817d173e0ffc5d0c6070c9719343254b9f82fa096a5cec24d0a6e128c2be4b9b87e60f7420541438312098a0a0c14102a6050a5ccc217042222125cbc43500760a3a2d8c6750b61018e0638062972b14bc2be4b938b4e183232ec66f0cb92e4628780fd040d189631286730c190a0e00c800d05052e3e28780fd06d9172e33085ca971b146c28e857c9717129c26b4b89895207ca033c52d07410196033800b00c92e1e1f9840e89b709c45c34049809206aa26ac4d50ade136a5c3c47b00fe0aba32ac5370455176632a85d8970b12cc17c41f184a207c25c1c3f909660bf25c0c3f905f11886322862096ff1a1433146198ce618922d3c5a70c31195633986528c670b0458645ab8b5618ca2d4c5a90ca9186e2d4861a8bb719d42ed41ed84a207b25bec26d05052dee33985d88c9319242dfc6690b7d2de607b80fb00352dde07c80f500350986125826096eb01340d54259848a09625a0c05d00be006a3c7c38106fe0dcc3c749518efe25741bd8950966b2dd45a082d716692dd616282bf167d2dce58184b916012dbe5b78b6b16e323e418986e096df23ec5b6c92d061e1bb25b5c30d0606241a022c045009205a25b4c02d050d2abe1a58351155d2d9e132835504f12d960ed81d714a9) (ReplayFast.packedGroup 6 0x25a02ac037020201525bfc35504f9278602b85b5089d273e28b8450910710c4227473389ca0d020c6c9cf049e09440c681bb16fd196e4418215118d069623784cb0929063601789cf13de276c4eb8cc7031a069432d81af0e65254610a821b105d1cce00f89e1199e04044dc465b996a265a0c6c9d7034a06bc2db865b0b5e17b46618cb512a22fa44e98997137227644ea81010446036c399820f0319337620d8496834b093c12881a500160642661c24d049e09440e68cc3039532d60dc8cb499b7106c2484cd989f6335e210849099ab106c24a4cd388de2eba668c55709f5333e01c805892a3331c4f041d388f601fc0e940e392a22534071877888d325443bc8385129909a623482688eff1dfc46ac8d5113125461b1895106f20df43bd4ccd88360aba46ac20d042a2352017c02f16f9332e2d5861e9993040c02c46fd8dfa241c18286ea998f093c1288cc5888e01340d64cc38836004c0d64cc1820e016265fc431051132f61c88ba49977010c14d4cb9820a03b25b4c4e509f523ae1af8b68911311bc24845eb91d6085444445698bd615a2399c24d04a2092c3a58733038a1c92423c24d04a232da41bc847041a20da65bc07303950a3e2188039051d2fa62188be88663137c06f8330805300a45be4cb5849e094402081a48cf30c6c33c4247848e14942eb4c2782f2309a659c59b08b2134a658c08702da04ba657c56f170d32b60c3831d18b932ae238849085c702941714ca98ada15dc2694ca7806e007c02c8bc104f1329605380a90035328e1ee8ca18b3a1d1a607cc0f04b5098e0c28262993301cc64e4957875a255a551cb77040d291e5bc836e90cf291c0818aa281af326406b8866993f061412e4c9d8056026a64dc3070f9d326606b898f0912256a540c76d150224723f2c7e50ee1325e2428548992b03f41b84c93875a1c3a648cc9112420e143b44c9186f20dec3b840e3870a2542070c0e301c205a2437c487090621ba3cec33706d11df63be879d090e1e023bec489090a1df2647c381122d1f961bf876687730efc1e083b90fc929f66248a7c991b002c009809a9917060c1ee84089913161429183b3186d321e126811302d132161e9840c9907044c1174bcb896602dc17d4527844a320c12c410d838a08c4293810d17960894641c5fb0c0532060398c7f88e2073a2efc49f046207140ee85df0bc62ed430281e5028e3042622c92f0df71bec49946fd86020c3c37146fb861a23f2379cc450df61bf418686f2988b3114187831312c131164c6831112b92ea60b68581010e3112331c5d70cc517060b685c10ba62ea263ec08702da0c3c61f86498c9202f22dfc5bf017931ee19b836c98f300dc0cb4c6f896631ba63bc5a5081531d6291854481eb03d41014c7381fa0dba341c5830d0531c65fc81f2873f09cc138839e98df02dc0f94c6d970a2fb43424c6b8ad615bc1d1815f170117562ea812e98d317542a14685816e1a12633c5a90c1d30f60c18c3c98cb057c06a413f822a0f4c09f4ba182fa2e825d6cbad1611318e0c38597170d0e3e2ff838e98c3096409785d30c0d317e05180bc988b120c6224c1b8b2e306a62ec5a1170d316e2d18bc697b3165c5ec4c59821e04445a04bb781262eda62bc10f0222006a5e7c185179d16fe2df81508cc7198c25f465f8ada15cc2ac45b98b72197a619c585047e30ca62aca6314b60aec52f4c53857e2c42628c5070af9313e15082e389420b8a626c533045906060c085a304c1312e25081e4811f00840474c4998920b541618b0698932c3415f8b1a988f14b41e88558988b028424f867a988709042c282589883028405e4c3f8786160c1534c3d8b42103261dc471039930e62c28c3784b2151461ac6510c0530ce0bc8089184d30862c78c20986307b40f984ad03a130be1e8840a985b2ddc1044c2b85fe101a2e1c5c3017930a60508c2784b2303c05e4c2581520352611c49f1843304c60fc66d097d17562ea8680983b043429382248d071a0c1534ba9975204ba60dc18307be103260cc183170d305e08a83a2982b111c14d40cf82be033a388c10b076e148c1c746758a4a19d424f81c50bf3198c5da85f90e2207922aec11f0a720e8a096c0e70259130e2bb836e897b130c2ae84bc982705bc608c58f04b1303e2e0860697e302ac0f84bd987be1d1a5e6c25903be178c3024bcb8b220962343c0ab0d0d2e862c8825917420a9a330c66109812efe58682cb14c52ece0128bab80ea026a5d3c2c914b52e8e0978bb3054d19b6304866c96cf061c2054a89830e2e1a3a3c18308151c460a582248cd70a9c325c64b0cd51a2631585ba8d0f12a40f84685896607c2341c5450ca2191a2d6c6150b5919ee05e84bf0b87170c3364679894e0bea268c4a709a10ffe29183fe815f02bc0f641ef84a207ba33ac581179919ce1228ba28cdf0fcc5f8466985ae2f62333c01f1511193638887468c8b09145e5427f84ca09fa31fc265177d0ffe1f68ba6828716840a141f784e22eaa031c02500c506360c681f684b7091412d41e584920792153c3eb07fd0a261338288851f099c14741978316065a0cac18b0329079e12481e684d309a415341e38492078a0fdc18d03f5095e122825684ab091412a427b84ca09ea305c02316cd09de1328276866309ac198428b84ce0a2a146c2670519)) (q (ReplayFast.packedGroup 6 0xec0cb412d879204b26f9c3d3182d2cbe5968b33057a2cba6f8c6fd0dc136f66de822c852300ec1484def804a018261ec3dd1879323e3f28c8f0706244a6c9c5750aee364a6f6c2410ba91c06381820f0e011aa63a5820f0e6d1a36347820f0d191a8e354820d0d4535b608d8d6c9bd7162c12b4de9846a1eca6f3c0ad05ed3606054804e8ebb1d14107875c8bd736042f54177918a24cc10d876e82e305f40b881770e0537961b78a809bc70e0c1be890e9bc31d9c3b483750ee1377e6398a809bbb10fc14a4d5382aa354a6edc04d1a2d37663b6821b125d375e10d890a9923291c540cc911501291e4a88a469b5b05546d64dd58eb605ac3dd4dd3870a230a6e8c58b0b1e24ca6e7c8bf118e0dd445e4dcd86f222fa6e5c8c511860c1c18688ca9b930af46e3c42d1a953716056831e8af315ec2bc8dc380e201bc0b44047808e0a626cbc0711b2d370623a81ce9b7f01ec0b44c6582a631926dec15d040d323e647892e9b5705546d54dbb88ea0732350c4a91a191a3e34782150d4136e61c0884e9b6f155c24b43df87be156225ac41d084212d26dac15506d936ce5de8191004e03426d8c22b1a6734cc1164daf8236073a6d6c16101a936ae0b080d29b5305740334da788d6124a6d2c4751a09368e21b845a9a1b11ac24a4ab1895e3432555cab106962aaa6d0c0110032026a41cc20d1071367e42b87270706213a6cec11317e5366e0cc820486730ce46ccc36d06d203ec14c483190820834418495184e609bc1b4483792a220da6cbc135013503de1b780f706d1365603b81ce9b270e940ae83709b23214c42683011095363e1c287289b1b039c0984d8b810e1e9a6c4c04305ed361e1c286ea9b0b054c1d04d83870624526c0c21b041a22826bfc17f169503de07b83429afb231c46183850ea935ee1e883a29af3214c393838510ad35de3228c3518e925f61bd897c8b6b00e42da8882966b0c645444a6d966a29d453582bd14d90a4621a829084ff0af413f4d7581fa08226b9cbd3065135c600a806090d321a44324d5b82de09043224caf819a356c068463d8c7a180a2eac10b0baa31d2099c187195d04c60988145026535be17f8b8697832f0402684b31a2d17763b188b9043623f20cac435007617740ca4893918a224c106876e9adb045c5a04d6b879e06226b4c075012d359e24288d69acb121424388fe9ac70dec48f4d61926a122447d4bc1809a06a202dcbc100b5207624284871039357e3b78933070a24b23f2cc8f0fc935760bf831f01a9356e0c3831e9ab315bc2bb851e9aaf1cb41bc872a90d30e141be886290cb1cbc434837b10c9355618c840e9a7f003469f4d51857a3542390c85704362102310c20f0e4117762ee8621172d02be17384db015d354e0b080cc8b6b16d402b4d518072352e00f8d4a9a9f010c67c4d4d90aa2164241884a9a97015c5e0863e9a93044c1164d47815607b26a2c0ab1a8705fc06a4d4180e6025a69fc01300c134f60a9815f019902be25a80af055d20a61178c830236026a40cc17f02711fce3f98819091220a269dc2e7175d34e60218298901333ec13d47a19012090c3d04d37815634d60bf80cc9a6701ec0e7438f8b0a0e3a66fc42b19bd1e4e010879280ab06c402a4d31804233a264bc581192d2ea61888ba89847163c6114675847219d2614c1791851346621b8d18980b10ac6024b95849a2e52246c42d0919323e1c28c8e989f02946274d2f847a304a642c1831909310e0b78c42827f060c09f4c3f82e230fa337c5970cdd19a613286688ccf099433341438496050a5a8c02716a119e605686789a5b054c0af80d29a5710ac31f4d29805a2eaa618cc31039531ce2878c729a4f10dc21c857c9a4b01cc03781f09a47005c00780c9026e0252690c1150741347e0c184089a3b012c14b4d1b82ba055409d4d1988d6109a68bc43f0531345602381689a270c3c18988fa9a2305fc054816896a306fc0c84b4b87f202b40b446958d2a109a234c51308d12d265a482d3057a2d425a4cb4b05822d22687c3eb07de261a3c7c78f0f2e1e3c1bb89869a1b12ac2134c778aea2e02339c5910ce506260c48c76856301f41cc82b09a1701cc0e8438f8766148c63a8c890cfe05141c74d098082018265cc00104f9197606e8cb88917184432e848a9a0f108424b4d0580e6073a503c31f140d340e18f8a14989711c40e84793857e09ea146c03b086a0a323c8c0ed0b96184c13c4709986a15021d7c709075e1e441e18792875f0ebc1db879897af029462540e997ae03a20b3c3870c72183a0adc16702b600a460380cc8cc3096c302c6610c09340661a854299ff0fd41fc8c9b88de0aaa62ac043052d047e29c811f045d3126208827c986f16142918c369527312462a4a91949a2a4c15f8a90982b013460a4c9399361f12384c70919261c2a67ec59b0a3d2e562ca8b9499f7319c22744518a2e06cc22840cf82a6033a67cc43b053118d631785c48be318d42f84cf788e2125a67ac471092933ce23782ae99e311ec1584cef87c20f9c08a83a499db0c6414c4ceb89062452674c2d704f532562878c9499cf004c1574c6182de3182199c0df09be0cca246c2bd08ce1232672c46f092d19c6304867099c7108427d4ce1882e07e266fc1010ff932e61a68cb8999f005c0078096998f00940308cb58026) (ReplayFast.packedGroup 6 0x25ac713c59d080d189e1208c388c3b11bc21342a587a6347a001c61d0b4e189c30682a5000609ea711c3f107da388a317c0750035119e1f783eb02060d341c380dd0c5e18da037c06f00ea2e02151c3f107da119c1514cbf87e20fbc65f4e258c760e1a711c06b054903761f683ef01ba0cba710c5a109a1387e01c828a9be3137c0fc43099be21bf447c830911e1387612785050af933c603f8cf097130c6c0558b891c2f013470b4e1b88a6109a70cc56f05f5011602281ac9b1702246c54e17888e0a6270ac50b06dd13a620d846089cf13a4273857c9a570b54695480b8ec61b84029880a9c27138c270857c9c2308fc12c48b3931208d445944ff8a0213fc2134e0f8ac215025ffc59f17fd02fe0bc80be981f0f6c20340bf981e02fa706c317094e168426c4e0b80960a6a704c35d050d37de281836e9bcf110c2be4dab9a4e116a6cdcc1503e612cc6ee45e58b3a102a020c01b17f201040f941e7893e12fc2f281e68ad30fc412484a10ad2079a6bdcc0f017935d620e845a9abb10740234c118a4a051223bc4770555149e2ba856b09a508962ba856b09ad051611881c50b1e127c0a281e5028e052c29341458bce2ed42fd8601044a05146084d5788aa2ec260fc59d170d09562c78c1f04a903c622c859b09b103ae078800501d534ee093812b82562a3a698c21704161d0a58ec931118609043e64b0f961e299415f8b1c96ff00745bf479388561e4a02ac01d00a905f62168d30821b05f408644b58b2e12d268bc52d1af516662cc825e983714241034bc18a12366a4bfc5331a9121a62878d748f1f11cc69d437986f225fc3c741a7804a031c4344195834e065453c4b6b85d6345a5a1c4c51ab921a660d809a90cb21944348d56966f2bcc57282d714ad206e5b5881a94df2d0c53782c905a229aa537ca6f05ae2cda5a1cb43167e0b2c53a4ac7830e1032525c2c715c928de06384d492ff1ce41bcc913122e0de4487497d8086345a484cbd9191d1fb611b87ec8cd719ac4bf41a9808206a23fcc15d07411846320861087bf0b3c16a8b08834f06542bb8df707be1fe427a8cad18b6354c0d382090c9a20065788a39156606d426141a789ea12a42528bc11bbe069a3fcc4c901a11e1e10c8796888302ac06641a78882069a335c66b0f0e1e361b9878c8cd70e044be458d8b1a19ac25f435986b20a02336c7ff102e086c38a426984d236aa2acc37710490f7e6fb8195179e357427a8559030e0f7c2bb8d53019a081c05480ab0c9a06a424dca3915e206d455943df9a1a15641ef8195179e37dc24d80d105fe19b22accd0d032a13d45e785591bee0e9c2bb80d11aa60bfc103864d17be379a336c66d12111c5e38b8801041a1fe23d1c7a3149606cc51b47a3836e06c4563466d8ffe1fc411e87a28c9709a46084307860e23ea134c66d0c9501b6036826890371c5c40d821b1001381e06e834f0ff906a622081a89bf30b246e34df7832a2ef26f3c76d0ce61d526e6cc73124130866e688c2921324246104c9d80ea32726e6cdcd118d30863ff881518421e8a6aec43708bd2d2e6d68c6501aa2d2c0234b6b91fa086445c4a4796d623e2484c80b102a121c3f8463f89562e946f3430186022422261c81710260e1438a44b587b610320f5c1eb1b81016e31f801f00b5078601c8037157106560ca8cad09ea37fa0cac4f509f2130c6ae84b5096637e418f80c7019637dc490805f096612c469c80ab03c206bc2bb836306de291c0ae808103d6367c0ca8b17090e38164798d838ec60e0c47e4b179b0624ca0cacb17032a2afa6fcc56f1512323a6aec4f51bf212d405584b30aee3574657831f191a36b468b8de49bf312d405584b309860f7c6578da11bf1378e15e85dc896b13d425a4ddb856e0b2458344b59bfe12d402e856f0aee13e42778b6715120f4418c8dda8f671ecc3db8841046e22926edcd171c0912d627a84b496cb2b2c0ec8b028e1707545b28ad4896b12d46ff41718e1605c225acde309f20c642b78b6707a2368c25a85770382376c702c0f71241378e2b78a891bfd375610d877a8ab315d42b78558982720dc392483b918a22e418688c28c0b163c3028c128f671ecc11e823310751ece3d382310f651eb60c7801a8e5f13e41f14621906e188439747018e021eb26c7cd8f10bd05c60b88dd48e03086c3804de1838a2f5a490cde11bc6245c1bb892087bf15d42b783de9c0715dc21f8d991bb937fe27c8c8e96d72dac49647218e421c9a351c17502de1c12346c68d0d4536ae2c7825a860f0c1c478468f841e086c39e468d8d1a086c3474d839b061dba325c58f097d15e635c83850d69130e2618d0d098e306c27a84a7094a15dc2bc8d390c9636ac6f2464b9a1a13d426384c31836129c0488579094a34e402f8577192115e60bf84c7094e12942bb8dad01a203542bc8093008e3242261cd0d09ea131c25384a50c9634e46ff8e031b56130a701cd0d1b42380627787129bff32b4686464b9a1a13d426384a71b5a03440c7809b002615e468b81870987130c54044bd8c9612f20f1c1c503c52a760818a9c9bfb19b46084daf94a236bc5f94c8f8fca323c3b64dfb8e4e039c427470b82e205d40b7870a8f5b1eb4106870c9bf313bc5f346a38d461a626fbc56f170e102c1e88df588e60b9c1554ba382f6021c1e08ba28077))) (q (q (ReplayFast.packedGroup 6 0xfc40a681490abe0fbc08e84e309ca0adc46c87df059a0f3c17742cd92e2150c4b342b7825a38fa08ec2ff07de157c0a4814d07e2158c096839b00ce09cc08e815307d214c421382b7079e0cdc17882cd12750fa62cb83d1080d0ade17f83ef0abe05240a683f10ac604b41cd8067023a056420783e909f616742038391080a14d415b846b0afa140c4b388d912e2150e28c87828a6b232c49f87750a3224e2202c39b0b3a060c0c38159025a0fc41f483ef0fbe1b5c3ea8503062215f425187e280cf04740c18153081e019c1e383cf09f636d44b388d912e21e0c28c87de878f0e842b5840680cf0f44033411d970e102460f8553079e13ea08cc11d02310e8e012862e87370fac1f8812d120d0dc62cf851e85e718441e642f18a6239141d141638b4e0a22096c12d0ada0e6c4a882ff06e20bcc0b1856f07d63904178842705522e040568c6885e30bfc096856d073625441798e4102c615bc2b583c7066e38f417843c78b36165427d439b92de0dc61f78371073623d212dc25b0e1237aa1cdc2f3025a165c2d0856b05fe0e6c1e78c6b08120aa40a9849107420d74166439b825a165c2ce816309f50dc6179812d0b2e16740b1856d05fe390c27d42f3825a38b41b882f307da16943b5821b11810dc61f683eb124a04b42d083ed06e2249a12dc5650292157c25c825a86e304b42cb83ed05fe24ac2d0856f11ee38bc2418b81111227f2179ce2d025a0fb42ce892882c704b4179859d02c613c471942f387d619c40b1c4e5025a15ac2b683ef07d6058c1d08d2102ba13c4179837106da25ec3f383c714420d344e4437185e604b42b584e502c60e840ae856d07de0fac1b6894c85e704b417f856b09ca058c177c3a102a610220b1c4f1025a154c2b181490abe0fbc1f5816305e60f9c177898912f6166c2d1898711c225fc45985430d0218246f5821b0f150bc617a82f117010bbe1f783eb130a26244bd84e508422534248848305dd0bce0b1812d0aa60e9c27284210ade05342af83ef05fe16842d283d309220bcc17d80ad06e20e6c471894f0fd238d437b439b8ac605242af83ef07361f64466824104b230d45ed439b87de0c4424182ef0de90dc637c898b0622254a179c12d080a058c272841d0ae215bc2b583e905fe0bc45c083991c1605a2177ca23069a27320b1c12d0aa60e9c272841d0ade15ac2b6856302920bfc0b182f117020a04177859d0b4216941e9888908b60bcc47989150f8e246445e8a0d0c4d0bce1408e491b06283458b42ef8502154c2128421083a0fac647859b1786244c496893105e623e20b1cd9305f504b617f812d06e20e6c27284e102c638b463b836c82c70e6c272837107d20bfc0b182ef1c750e6e17f83710cfe14d41f4839a8a6b09cc138826f0a690e6e5588e411c2a14c421382a9170205941cd857c8cff04b4716467187da2492322c531084e0aa41d1437192de04b61b880b918560e9c17f840f183204b41e78c0f1c6d04b617f8c19081e0dc461583a7025a0fb43e38911117a0f444798919062219fa1b8cc2b07da0bfc1b883cf15121ba21b8c12d05fe2a24372412d86e204b230ec4e309ca3482179c4831c9104b6179873906e20fbc17983eb025a1e2a12bca23069e283a096c2f306e2343c1f783eb025a1f9c36383ed1306158c1f481490abe13d42768bff13122ac4470861d04ae150c34086090c8a085c1068825113a387410281a10a61150e2a183c51299095e282889d129a08341e28d0104ad18761f783eb131208fc431412d87de0fac2b1814d0292157c27a8989025a090c431437185e60dc417f8c850ac605340a4855f07de103c20383d1117e1f243b489230a33090409643719c720bce17983ed07d6249430e81571add0bce30e816507d20bcc70982ff06e20e6c17a82711c29096e12d86710a3131a647c86eb062224b21cdc57306ce0bc21b8c16502c20fa417f857d06e209bc149853086e30dc41cd82f485e718740b0857705e60dba166c2cd14160b24513412d879231a409642cd858e0b345074cb1895e0a4c17d461d87da0fac17f8cb10c3a15dc72384e506da05545c389248c3b32c41f482ff17020bec0b18293068e0a0430e847f07da0bfc7168a89171638c230ec2710c3a283c1aa89cc9c8b09c430e41639c2613940b14cb19c8a0bfc17d829317020aa413883e91c96109c658816389c2058c1b64e4b84e213942134e49941e0d2c1a88a230722289a506c2c909722832722c2ff1c8a1394723c57712a22ac215bc2b714320acc5074e458aee38ec1b682ef18ed32c6298857d1702141c71e467f8ac605342af82411962174c33f854508fe2e2c48a42b7856e0b245004e43879e31ec0aa84089c8310741498e1499d7246467588f28233046400d4e3f867a141c6cc4e1595620bd417d82a902c238542134c7782ba058463b83a49c7b0aa421342f182be0bc41d24e3b86d60da40b0857705f536d660f85031b6938e61f683ef1235303e2cb8c0e9c6f0fb40a6855f118224ac47b87cb0dd238d6120808718c138ce1f6891112520e0c3b54e31924e38c447b4e2f87e20fb4717890511ee02b4718c3110dd138be1f689269c5b0fb41f589249c5700a40684d9382c20dc229acd9305e914c62988535084d38a605682fa92df0fbc1f5891c80070fc41f6800292d70fc41f783eb12de) (ReplayFast.packedGroup 6 0x8b411484791a090e7e24e839e882b1054245441f898e133470940e9804603a21ffc501089103a6074827c87cb004429985371c350ade15b8a98876b297c58382d7163d0e7e2c7866086ff13d41f0406d8c3201b21a4c50504110cae594863316350bd60ca84d68217042c1da823d0df109ce0ca87e884df058417e426d894e134a00cc0ab0ee900461368273002209bc00c83610d250066137801912fa0dfa137c01104e609b400c826f06d605544a8856d08161a5c4be86cb07060d8434c4271955e2aa41a68b5c803300442128423083e293400c86950d8e09c465089870d920e0c35f4271802209b4139836100321a74211841f084a1a54008826d04e61afc0738aaf155204be1a48aa68033006427b8b5e80331a441be86b880230f943588a370d6a04bc1958cad05ea0f94358801900220254090839f0d661aac1ff82710d590cae35583e50d620cac29f83db0a320d1c00c812f0022182404a85ff01060e9c35b86bb07fe120c5ad857905421a9c6aa86ac8c130cac21283dd17b213ea2ffc32b07ca1ac435983cf0a7f2d8435c432b8d560f94358812f003200442ce832b07b60f3c1ee8095166a1ab435985190a7e1ada2bcc16f0b1e37b229fc2a10d3e2d6a195c3e516be1ac2138c27104e60cac150869b06aa2ab21f2c3e5024217fc4be85790d210f966d0812f825e28dc35889510ae609c4139826f06d605741d2812f02aa14fc1fd813909f20f9229fc12f0a7e1a4c1bfc38106fd14fe097897d07f61094211841f15561afc1c08694825f1a0435a83db09ee1aec5e986a70d160f3c1ee83a704da09bc13882730b0a04bc64a895106d61a342b9815d045a1aac536847f0a7e18242ff412f884a108c20f86950d3a04bc36446818d6a1a2c340897d0d611a0635786a50d021b22352c3830d2114fe29f85250a461a9235ec58f09811a7e24186ba8d3709b4137827104e62a22345c69f16be1aac1e78347195a0bd435983ff0d5a1a2c15080870d351a7e5ac86b90b3a2d7c1a383db079e146435586b30d761adc1ff848316b60a843568985166a1a7c5d4868a8d3709bc138827315060d9454246998d861b021bfc37f0d3117fe34083ff8d361aba097c24102de162c1d3838504361b1c6ad83cf0c0e180c35e86c50ba617fc328810b025e0ffc1628c7496c30dd43574b5f96be1a425adc26f04e209cc5ad4b5f86ee1aba5adcb6306ca2d825acc37d0d212aae55586c10d271b0c3494aab86e60ddc34b4a8996b60d945ac4a4d8d6228de1bd86908d370f7434d46818d2225f41c186b88c131a043048d5a9447021463045ef8a0a08122edc1ff0b4a17bc2ed803a866b0fbc1f68334941b06545f846d7840a080c2b986d687d314141f449fd972609f201dc43500750bd61378271094e0c5c17a4993857a299a12fc59f04bd262e0a98260930f09b41398360873f0f4c1cf4985896609bc13880b705f9260e0ae8155027925f62818950873f04541cf46c3870a0dec4be86c30a061afa4bec37b12a21afa4bdc0b71705155620e845306bd153e2aa854f0af9139e273834292ef16843a349758886140c65d49738a9612424b8c4a712f925b60c38c1e88d711ac236857c92d72f9c213847103e1259e2c9851e92a702341db485d9b1e217249fc59d1831248e1c0898491d713941a144eb89d6109a471c59f0c21236e2b6836c91b331bc26d48cd839e072c465c479045922ce13b843319f522c6165802104f5218e2388862913b349404d486d8ada15dc26c48639896073403b81f2907b1674412c5030a3d1fa605581f28fcf009c03047e388e2342a3f0c59518011f7e29f8bd109751f5660180ea8e171c2c52a46db8fe21b6c029872688a310cc228478b806e06c466047839b161b6a30fc35b0f050ba6712861e80f301e417482ac872f0e5c23b478585ca2df4005800d199a0a623c1c4e507220d0a3bac19903e517561068268876f0edc2ea4739827a23ac09c470987ee314237cc08d18c116b626f85ac85f32b2456c822315c504ce03a813305f11bde0bf813c8deb17ac3cd46d782ba08b233fc58502160edc6304633857a18ca2f3c5e10bcd19c62d1825e8c5f0c3c5d14627811a12240ef44bd862612f45e44621839601dc6df46118a0a147a2d2c0df1be115c622b84268acb159443082351079159611f823111610bc61788c128a6b14d4248438f85420e3a2a1c86f10da12244c945358836117228cc4230921101612885a1095215f21f4c45919f90f1e28282068737315c09c435f8e26134a178c2530c410bbe51b8dee859b2aac1aa834d16bd0ade69d8a4d02522962147c7d712920f0c4a2425586ca0a3a0a6c585090a383c12a411d8a060da2033c39b05fe019c08e814d04b70fa4204840702a616741e384e506ba13ea0a6c067073604741e78280823b019c08e812d86be0a02033c12d07e20fb40338904823b0fc409683ed05fe0e6c20788db0ac605242af8d1f080e1e143f0859d0b42165c4ba897312ee086c120825a80cf0bfc1cd82a5025a158c1f8814d0292157c1f7811d083a019c3e282ff07360fa4207812d0ac60fc40a681490abe0adc19b8901121a22ec28c8764856f0bfc1cd83e9081e04b42b183f1029a05242af83ef11b225c43c182410a32259c1e7840712d6168410d825b12d9047617f839b054a0fa4207812d0ac6)) (q (ReplayFast.packedGroup 6 0x2ac61728bb8955b1a7c68e4aab8d7608ba554ccc517223052553c01f085616d2294c4970a52109a552c5651171095612a8b328dab023404486d4954702143db4a9f9ab232ca54ec46b0a9e125a54ccd3d10312a26117853707612a160398423039529465288655092d223644682150ec11afe2ca86bf09a52a0e0828a30949b2a7452142af80ea0abc04d841b1772293212ac25516ad29ee35884270ae615dc23e4a4d832606340b486a5008929260e483b093670df44634041802a01023d2c7a513661eda3d2c23f047a1f4a09ac137026a05a21fcc35502062dfc0748617000e0fe23d0c7a1047a08fc3d249e7892e107e2ca841f0a96279a51bc5510ff9287e0fe83630a2128761a38c8e94371ff42134a15835a01140898c8c9367090c464480988562022458c42b19f622c203dc4c518fe11c4431807b1365284601b843313c1281e4388735043621fa036c01f00ae16bc159806c940b166c6ac84d89407335422d43e988b2166c5ee83e90d9606b24f6c81f012d27a629786cb0d59279e365842693bf13fc67e49b388aa0ec24d8c7590135013e127817f0126024406380c30d4a013c36281688ebb00f46c4439d8a620e7237ac56d0aee135a2f5c5eb0eba1bd2135c26704d62c52408c81110260dec38a49af823625ae08b801a92bf2f3c5f787b286bb0d741404899841a086c44c47918f22323215cca5b16120ae45834707980e38aa1cacbad0727376c58f82b31621078e24f81e286cf165c617435986ce0e4c1ca855d01c62daa12acaa514922d3c4ac85af0b6e169c30b870716aa257c5a6825506b22d4a4afca4908562dfa383ca4912b216dc30b870714f6257c5a683571809257e4ac802b0b5e169c12a8e0916a51c1e1d38a4912b216dc30b85af0b4e040404181271a5605045a6835304aa1c1c1ae8b5292b300e40db8101003a01624abc07b02d125566a689419aca3582467cd7509f5038e071896a8a3b038c28e443f81c610fa20fc0e3083d11ae071846a89cf038c273454f81c6153a310c0e30c4120860718daa903f038c6e147fd81c6384a022c0e300891f560718e1c8f23038c688477981c6349a3bbc0e317291d660718c8681c3038c07046cb81c62fd2364c0e3171915f60718b9c8abb038c2be416981c605a22acc75b06e61d62234c4690ab220841bd881e8ab30e042ac44698e321c6c1b9871c87ef01fc2ae43f5857e17721f9c37307021da21bfc913121e0dec3b340e388d2038c4f683f307ee0fd41bf837888d30fcc1fb84f715010fe62db86ca8763313421343a9820a0d960118790866304143fe428386ca0a0c6658330859f10f422f42c180461f52141c365172d056e36487d281c7038c0ad83f311f1038e16780e302b60fd414184f705810b3e0ad83f707e611a2160c95712c90ad646783ad11ad0a0e0ad83f307ea0a0c4aa895f07622512155c7770ef20e044a040e382b60fcc1fb84f501c50a0e14183bb07522562141c949075a250a0adc28302b60fcc1fc82ab056a0aec50382830556056c1f983f9063e0b0c15a89ae850733fc14142ab82b60fcc1fc82ab14060b1c68142ab82b60fcc1fc831f142a301c16789b082b7056c1fc83f505820aac4f3415b85760b0c15a89df07e60fe4603815b136526be60389b285830b0420d84210d5a26bc1fa83bf075624aa4dac00b196926be160841b08421ab41f983f5124a0ecc498415b82b60c82160c283135e301c1608a1b05762842160c2d30582280a4d7c9af136a0b0c50d49af85b20b044d8428387ea0fe45dd82ad050627a450882d9135d27a616982d5136927161e88ac6934712bc255898a8d9337a43db442583322f040c780f50d5e1b22130c4251b7a081c2b58260931713b421340f181e213b4355498785b22c424c2c30f077e2e824bec33706d525ae0258d148b83021c2e04951810a309a03fc07f08f6073a400c0b500351eb611e8ba08eeb065432447138b0a122411f8d7687ab0cdc63d83d51b5100b66058bbb00ea00b4694809717720f5c37b40018002001c0764701887a10ec027801a8df30f3c205815518f5147621e851d171a384c23c84268d970074664443f887e379a008c01112d513ae00884ea8aab00442aa46c9802231c22b8c0110ae10e8e00883a28c8b00443224531802214c21afc01106bd04660088118873700441cd404180220102363c011176d1b160088c568d8700446ab44ff802213fa360c01118591afe0088e008d7b00443d646bb802235b235cc01118b11ade0088ab08d6b004468c46b380223292358c01115451abe0088be68d5b00445fe46ab80221c4a0f7c01103dd1a9e0088bb08d4b00445bb469f80222de234ec0111681006e008801a884f00442134279804209e234dc50319f91a662ba84d88cff127c35e4507848219fa099c31902650ce62838338880b0fcc202469780ce271234ac06713d11a4e0338a048d23019c4d1468d80ce2872345c067143d1a060088bf88cdf0704400463f8c7e38a2330c2530e010ce620e83388c9302b45c046098b2e311a2ffc5a1173517e618782a78c920a9a130c15504c102fe05180be8af30f0c5d0455b814612ea2a4c30d0a8f0f045d0453f830e19ba28cc51906960d3454f451995420d5459c44bb8b1602fa24ec5490ab6151a245c1c5093e17e425d44258ae615b44c5822c8847) (q (ReplayFast.packedGroup 6 0x34f402384f519ba2a2403d40f18076004c0258c5b09ea125c238846d00db2aac03d404b88b2166c38584d30aaa300423a8dc11b76046c1d840138026131c025802b009e294401d8c5b002601b426581c10326063403d80c9891e107a027c7e308e2320424b8d9d1139012e03680130996133469e815918b600ec0e0881913d1011e23884970382056469e803b18b627a45ac81a11289004e036804f002600ac023852706362e2406180c9009620a401d8c5b01171afc03d404b80e632dc55689b0808f01b402780130192030c015831b1c2e00bc18e803b18b6115426484cf19f20a54045804b191a21a413b8b5b0eb22ac46cb811501e2011c07d8b1f16520aec58840fb83ae18cc56740478aca1a3c46882b515dd004e18d8e171a7a070418d803b0e16385c5c4845519f2011c0098c311196073a027c03b18b6013c29386bf0f4a352403dc07b119208e4452407b847e08c4457404f8992133c03d8455037600ac045803b04ee0c6c07d8baf00ea07dc210809b0aba013c5dc8b630a2103ee01d806d00f611540dd808b04ee0c741328d8101f62a0213bc9d303ae27d2132c4550376022c26784c90192030c18e803b18b603c436387a481e31154361847d1435022e5fb84c90056211c0398d05196e108423c86d7168101ee18d803b18b600bc03d870b09b6022c52b8a671bc6297a045c1db163e0fd4579406d805e0c6c01d8c5b00ba06e4063808b12e234e462a844310d201b42668cdd0eee218c13281d501e22b32132c9ab14ae120421f40f183aa2b244e9868f153a0b54568408b83722fdc0638b51005e0c7418d803b18b612dc036808b01e2296c0ea8acd08e22de424b40f180ba06e421780c7035e10ac22786530b4e03c452982e114b903c6215844f0cb218540108a1d04f9022e5328af103aa1774569807f161d01b60dc8bf7018e2d4402e802f063a0c6c01d84b7035e1c2c03f8057085e01b403dca5b03b62c42036c431089e196430a8c8f068e09dc13e83b50116264a02bca6503b62caa01dc05701e2015c22c8b0113b202e425b81af063600bc57a842b00762bdc70b8ab500da28ec00f8a1080db11644ba8b1480772c0428980b9035e2fa4553865314762dec0dc8ae3156a00ec0ff8ada80af015c03d80d10832015c03d8c65147601b405c84b7035e007c1328b010856284455a8aa91c2e111c3438a4918d9099603d8a3b00ae2bec068806d017206bc22a81bb156a00dc6fc8b03098a1e4203dc06d00ae316c25b81af00be06e45a8897109b215b43838b01156a10cc57d8af5171a22c443486c114b201bc62a406d80ae02e425b81af0cf22bdc1328a3b01a201b45808aa7083101b657d8039017206bc0dd8bf7086a334c603807b15f22bd40368aca886b2bec01c80b9160637e420ccc0715e9099602b8c5b096e06bc0dc8b51156a1c1c5808af5171a10ac0fe88830bb200ea02bcc5b017212dc0d7831b063a00bc57a8057160210ac1328b03098e133421a8af71c2e2ad421984191c2e00bc4ec805d018e34e462a843f15c6110c66e8869090314b454e868f19362a4a21ac42b017206bc55388831476194c0dc85a7156a0b865cb8363150109960178af5085602e40d782e115ee385c55a843304ca106651d801f006e2782132ce17005e2bd40638c5515c621a413242e1805e2bd405c81af154e28ec0638ae314b20b5c2ee4057805e2bd418d89d918b602e40d78455037606fc26584c9099e2b8c581805705320a5400580fb10d209946468b5b1562365c5a4868e84cb296416b868e80af2bd4581842d1476007c55a8037031609944ec8af7172a10d40fb80571b8e15742d784810b4e2dec20c8b970076137450f406d85c201b25cacab5160628ec57a8af9006e37224f4c7b30f4a31344f44b8d95c62e0e32d87710e76083c3aa46b98196031c35c813896f3123c6d78c3a928b123c353894496b334dc5ac4b77995233f2454c8f710ea23e445c810d11512d8e34f8b5a8d8f02443638a8085eb165417a4a2f8b2a065426c465b945e196a55cc2b905960acc52f4a2f841a086c44a4431885610a4588442f885e10cc2188299157107665648af303b2295a47ec76311f20e1447e48d59bae1d92442cae71aa22ba23bfce171bc91a3e3bf88850d1e1d5a442c88511a928ae0828107145d22665158898969711f42134b1b88d612522b8ca3310cd14ce29985370ae1237e126855d0afa237a3c8cb51163631946d6879100562d2c0bf8cf900de026a5afc57316bd2c562cd84ed09ea2c541af449388d6124a5b0c0910d8d2d7e23e8b52958b10cc2188ac496bb046c08b86bc82cb207c04d40ff802603fa0acc15902ca033234cc56b0d312d56661815716a92d6e06480c302d12d666618d3d1a6a05fc5aacd95083601124a2cb530ab90106009804091df0aac4a241ab8d9606aa470c46d11bf14cc21340418016010246ec7090a16109a2acc5590ece23741bd88de911b223447745598ab20e041bb88e0949f1d5445e8383118d28ce0838105146528ae5278105145528b60158d40868303841a04899949e28b2442c899042a221221fc43f05312d4e2868509084d10362ce840c969f11c421340ff802e03fa5a6c2430ec12d0626780c30192157404d85110d3e1d6259cc4ad0d5e25fc0e84a83820e2a0a58dc15902ca035258ac46b092d) (ReplayFast.packedGroup 6 0x17bc3fb447596222bd40ed8a5a83d7012c0c8800d03d614721f9c475131505365de814d0e0e2f7c5ea853d06e21d6c3854371885610b45a3414d977a1c1c5ef81d107fa1dbc0a68c8f088a13e4598871514e5053627b84f50ece1dcc1f9814d0a060dc43aa470b951a2b8c52b82c1824a0b021b2c0db06c91c1e5de870901e114f65358b2d03b62cfa222c76f089a1dc2130c47508f21b2210ecd6711a507461fe84450e161d7c38381d1043a1e543cb844d04261d0c130874f0b3214f43cc823916ad087610e8107020a08442b8898d113e12141308991116a30243f68a308ebf11141fe87070ebe1e5c109874317220de427c84988ebf087449747159956075456b47078e160ff45ef8795088a1c1c3cb470b888a118a29ec795090a1e62222c76d088a13d427b83fd0e2a1c2c29e84850a06147c2cf88e5042e2f7a385c70b0ae11c5622284f509ee0ff406b898106ee2624412859f11d2085c24c8866888b11143b6453d8a7a12144c083771311111627a87170922035c2b843fd8986204c38a838109ee203a0a6cb9f0c06194411f814d07fa325a029c75f00a6361a024cb8f16ea0da41b5844500911d263a284850e9109c640e87f2838f08ac11681c712d504be557827106a604ba3bdc8ff117209043e142ab91de0aac4a683770ef51ed66788b84876f15fc1db46c782ba1b1a3c3c78715e11ec6454884a8f2315dc5af40ef804603ba3c6c01309311e1e25c8af28eff093c32689d68c231674308466b88d625ca29ec53d0cd50ed61da8a5b130e2c321dac3b505a60b5453343b596520b5c53142f585ea0ed23bbc35506962a5a3adcae506aa2a320d5c7d503551d5e6f28ddf0ada15cc0d54741849e141423546ff8dfe126239fc8510e4e0df442b473d87821f4a392c71709211c8e2b08c388e3f259c24c471d8a2e041438f44198832210238cc15705f90bd617a8c5314cd0bd615e82c514b5082e10582f48e2f106c22f45599022156410b876d0ece0dcc3b4420b8ab211a4698821704160dcc3a0453d8a7a1e343ca453d86ee248a288c8610a7a19ca1cfc175073d0996132804a860f0c1c47c441d883a117217ac2f50a22221c10887668e27324c3e64593848222922b4c5690e2d0ab62c982ac8e1713d424c470999aa117a0f9c6af03e519b6027866c8e0f113457846ff8aa22c6a365cae914ae0afc57246c782aa04e2361c23d12a10ece1d987128bab05d42ea41e983d22d52313c2430c4d194e32989d68d7f165c4e2405b8326016a356c5810fbd175624f85d4829b08fc0a646a7802632ba343c23d144517c6009806485732ae415c8b19057e29822d2c34b06aa2a822b4cb990ad10cce19985f10b490b4646b83c30f7107460e8868685970b2c5338ba714c10b2e1658b0905ae2c92165c2d105962c42164c2c915d51a66411880304361c620e8c1d1042e08744734687900a209c10d871c8cf324dc3b9821b11910b2657982c915c9194e0c681b1132d188626b84a30bb10bd617a87188bb3114c4c545698eae082c39e455593ea0b5c4d54511842e082c39f44e9956a06cc58044e795d6137657282cb14ad133e632822e86db1a7c1b643bd846622ba1dcc6ab16950a3e1fd83b9051d0eee07084e6851f0a3c1dd83bd0fb912061df83c10f8111f62ca86ad0d4e1c22227ccf91a9e309208dc11b10d1112646e855c885f10bc39242ad89fe152c2ae407d80fa0ab220fc0910126006a170c41f0e49004e1708cad09ee004c02344358e620efc394442f8e6208d4391441f8e62090437f441990b209043d3431b9082085c39342e1802632b46bc415996a6112202dc18d0d95011e3938db910a5004e0238013177a29e40c88db300b6316c18d8a99099a34f40ac800d12be27a4170431b9a7a0fd202dc047002606440068db3063633cc2658a79177a2f5405c8a3b14b22bd45478b0115f22b8c21581b7057e040402d404f809e1d5410c8770836b2b0c0da8a4487eb20643d243e582ba0204352431d814a15a217ac803041a1fea177c7fd09f506a625481a885c32fdc63f408b89d2125a023c0470116135215ac7a5022601ea132cd33041107de20e84fa8117004c5de808a809f087410b88c68077013c01d87b104721f020e8c7870eb5022e0238b5101a1011e0238b770026022c5de804a8117022c023859b09921f54009847907ca07dc0e8408b8116004c5de408b81162ddc023408b80960c6c0098b5117aa136c62d87f7011508de0e580ff0c4108965998a6905ae2cb2104c1cb03ef00340c8411b9c2e31ca07dc8f911fe1f0c1e188f9174222e2036cac915e6075c571404780262ef462d80fb008e01b4654831d0636354c3bf820881f7004c32680f194ae2bcc0ed8ae2811729b451c8a8d02061d8a036c01309d206445de87f5001a2fdc0e7804b8e162d9452a4047802629e201dc231047e1ed2009c013009631940368c5b0076011c0368013145e115427786ac80db00ec62d80130096319411282f5045a01ea025c04b037e004c02e82ef18b600ec517869903722fdc640806c809f08f41218237114d012e00980d1037e13545178d2d18b600ec023c49719ba01ec2388a888027316c01d8013008e00ac02584c7009e13d424b846d105201ea025c02b08b2166c29384d318023694414808a808f00ec009804b098e11642cd8c5b01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x23221a4c56d0ae615dc22440fb8ef603ea19fc01304db09b426a43398a620e92190c84f117a23cc372891903d62402136c26d06410ae615483e280ef01dc4ab405380a62f92109c21306fe1c0a109c23d1699082e394885b0706217a0fac295052e106c67341b595ca295c16a8aee80af1e9420c400b80160cfa029c6d50f05002e005805700a6116422a81b503ea2f4c26284cb0b422e0c2ee824f128a339415c41f580ae132c00585a1002606d460c84e7042506d626585a10026306404c40578692015c20281b5170621a449041b580ae07d459b8013145a06d20fac0571c0906d60368d9e80af06d40058317080a004c027845500ae0ce40fa831705ea136c02582f110d21cfa0fac1f514da0f3c1ee84db00fa2a243d9820a8673015c00584050b42004c2ee8b9b04272f9452b4057801616840098056836b1054202841d0016168437a84d717161aac1658339042637745728a3915e606d40f08dc6883b002c61e8048882b06bc027440597a6002a1fecaa30dbd0fe6398883910910f9646b889b041a1e021d7c843041a20ca1cfc8c90ee6083444b437586ea1cb21bfc23f0e1d0dd6422820d10690d9641887268693116402741d594ae2b240ea8ae2867f0704027431b9bb2230a184c6ef04361b3a10ac6610f561c0c10a87be858308141018b5302c211bc1f242bb848608f444641f583ea0aec16a82d716890aee53a82d314e10996641811f08ed08964688dd512b9084e102868e841309ec20a88088017082410981c10015084e22c800a84132a0443482130ce208246be42138cde35e45408213098a002c22a801313ae11f40d78c8f068e19c45718d7d047e0864367876d0ee608fc4c28a43165a329c5604213809e070422c82131af1086649b83851261084e02781c108b219c454088691afa013c0d7820915ca28e45798ae3085a08f41fc8a8c842308443b082390e95082e105802b0449082e5978d690449082632d873b041e1dc20facb3f16760b6453541d98aae1262027c04f02ab06ac393405797360262029c00b17a6013c029800b03b2015c0aa831905fe2f4c225804f0e4e210442a839f1099015e02b800a82ab002c231859d0e2e2f4c027896d170e1b6c0aa820914710766005801300af2f4c02786db1472014e18d87f0809f2f54005804f00a618445de8bd30fee015a029c1d90e12132c005804f03b207d438485d9035611bc02941f583ea132c38441f592da07d20ecc04f03b2002c3088bd30fee084a0eccbd5042607640058bd3009e146c22f843d040a1fda0ecc04f0016082c264859d08a6146c46f8bbd0322012c00681d904a2072a105c00b17a6013c2ce896d183e05543108717041228e4164880a84131fdc1a4843d131507d649f809881170aec58f404f80162f4c027808b0026118a027c00b17a6013c5de81f5027e060c5ec8bd317aa082429a84cb18b9082610982090095013e0058bd3009e02640fac66d00af2f5402b404f8016013c2cb8bd30efe07d42a585570ef2101c265845c83eb013c0058bd30c12084c32684f909de2f545de8b91067e373c515820b0e1a08f40fa421395c62bcc5de81db14ad082e6e782190d320dd438d41f58f1229fc445404f80162f4c027808b97aa2ef4336805795c62bc45468bdf14ae2b943ad842b0581013e045805700162f4c02781f4841333c417a881a83eb1e845808a8f0e3a2b8a027c00b17a62ef402780f083d7028c61940578016015c27d8421083a13842718bbd080a099202bc463068e02643fa805700950766130898a83a3004c184404780260c82005c00b008e13dc6bc41b597c22baa0a6c779084d00ee259803a80a70ae43b140498026026201dc0b703e9002e01d8013001605342618a8103a201240da8c8f068e130c5ea8a3915e22b9402986670c2e2ef41ad85cf151a0adc07541d18cde06d6338804e835728ac5ef414d801600ec0a68a8080af06440068bbd17aa015c36b820302c230c20a6c7f5177a2f5443481ab0eb6015e02b84cb029906ae43486710c99053633884750c9a2f7c5468b3706ca2b6202bc6710c9a2b9456c8bdf151a139c1b2400b8076002c27b805719fa140c28286710415015e5de8bd509da002c01d859b0a3617642be867100ae012c13082510411015e229859b09961d0472282b90ad1002e01d859b13ae2f5427b84ed03222ef4355800b001e015c67e8bdd0a0606ac234873306fe16940da8b3c80af166c28d85d908d609840ec403b83a2323c0e881eb029a00ec4718b910ab100ee0c8800b177a07ac5ee8d5903a205341fe8653042600ec5ff820b0a061bfc02b403b87fa194c0a681eb1ab22f740c8800b04262ef427a83af0a06147c2cf803b1956015e2748057036e06cc51a403b845600ea1d7c14d03a2097c10542138356167c3fb4211847e08c43a941d189ee07445c88a8083a313e427b81eb029a07441fe853d04222ef424c86cd020e04142b8889903b628c2108c3fd03a2053427b853d0c9a13e43298b7503222ef425e800b150208443ab8049066e084c64f815d02aa04e422283ae807700ec27446cd84261e8a108c3850422225225eccdb14ed0ebe2b883af0979084e242874904261e7a29ec53d070a0844450453d8f36084c3a244bd8ae212f436982130d9914765a9820483d7118c5de8709029a0ff432981eb04be) (ReplayFast.packedGroup 6 0xf645dd418d805602ac0ab825d0d6603d408b818d09ea01ea0c6c0ab00561acc07a815704ba074c08b80c1031a290456a8a9b15c2040411186a90ea1074e0e98af281eb057c542406d8156029c0af88cd01ea01b20e9c1d7159103d601580c102ae097435980f502be02ac05388cd0452076c0e984f5035608420edcab514762a3c56d810103fe1cea0e9c1570056097435980f50156057c05388cd045203040c68a4115c22afc54d858915a9063600985eb090e1a3a035c02f13ae275403589db085626e406d833080d727640c68193049a15ec035886313de0634126824f13a6275411189b916a2275c4cb81ff02021cda035c24d04a201ac65b8277031a093412789d30ba22752035c06b0aaa276a035c5bd13b60634126825113b2274c0e989e51876211c4fa89ab13aa01ac0ff89d680d7076c126824f049620b44178233046a01aa2e8c22313ae07fc41645bd93ae27544ec818d049a093c11181ff1101162608081ff04461cda2b8c7790a3d02ee53380bb164902560158bbb00ea153c04a4569885622ca2a0cbd70bce0772294c6b914f1142e1b489de802f10ac441400f801e005a239c50b0ad1045e08b82288853004c67a439584ea0e521fac18f14f508262148208856b0ad41fa40af88e602ba170c17f16c1084e10982e08a2b1414358448b829618ba0f9c0ab03e510f635b8648885f1e9420bc1310f650c4e3b686cf06261dba1c7c38f0b12162c461438f925e1644463438d8fce07021bbcc6f088e2f2a1a1ccbd0722108403c83431a460382199c69f1ac50c860158c070ae20642183c30707960efc3e643078e7a24c216ec09914b1046666e8d07092e2d3c23780b70d0a0c1a006c00d00ea046216dcb91182a0812159c07b109d03e607c820281170b4c04542a1842210ba123c417082606dc4e7414d829a10f20f5caeb15ca07ac15982c915d211bc6db423980261df43934237871a0cca0f5caeb14962bba03bc23700ee26bc4664131935e2fba04fc67500ce12142c3849f0472149404f85150915027e2928587048e19dc2a0407781fe01da008c5571a0e13ec5e98621081e155c3268013062e0bfc1908011117e0ddc0f54011892e11bc6838cdd0a520bfc09886e311e22434044823f18661614614809f002221da098c28105fe11fc09886e10de208fc1c786e91be6026420c413186420e9c0bc80a30bfe23fc04480bd0b7a174431482db05ba0d54150823d026117fe0bc823f1866161461385ff1be6014a0f5c6cf0ee61d943b181eb0ea918863268621109d19361b4883c8c4321441bb87268c3f1b944798901060a0c82207c5a1170e054c60c840f00260264029839914b10ede46488c1076e1eda2ffc8ff11ee30dc45c4369891a16e21a4c34906d114a623685288b73004c2c9448d805e15c2167c1bb059d0ea606d83a886a70d4c09480ea837b06f453c408f806e37e2035c06b091a16e404744c582be043c380427387de0fb44a541f1908a234404687ba829b16542a5848f098a28dc0a64097977a00ac2ff81f10fc601cc29781c704e6025a0e3c19b038d17fe01585ff1a4a126400980968bff12a46d341f18056283466786a103e10c7e02385ff0645011e023831e89a30c5c268461194f2013a2ecc9a305f516966fe867e8b3f004c4aa459d843621222c9c065009d15f6070861e85431f4c1e9890d054224aa205c3cf066e1be420585731b0915c60dd81bf00150c2e47d86e1061623c22b4c29306dd15663aa89b3117d13a61ed8d9e843b087424484e8896b061c25a41cb839e072c23c8d48845f08bc425454f830e02b418c80d48a87004c3b7830d0ed914f65428113196d14d611e8dca845f215418688528273336c655822e819f05fc06781388a371f4446389290a0e24da27fc8c50f9e249c283893489d3121c47643f787ee047a273c54312ca12144b044e380260c020cbc433032d13860258d9e841f118c38b8b430e4a13fc2a7404d917a224410789168037013400d44c992aa2c0a1ccc7b317e6015a138c2710fe101f61cc807c895f004c17f8bc50601033600980cd01a10db62b9856b0cd503366e280cc867713245844017802e0cec1b64137813204dc4f64159891e05642574435886a1cb226dc17502f21b4226bc23f18710c1e18382fc89930d5454a423b97220de2072c44501c9020611d8080895f093c257426589b60992261c5851c2107a60af81e8897b093450a44af8b2a2512249cb391b810ea61aa83a886630d54198448185e20aee15d821488ef0adc10a447583060e6a01dc7b5007511a646c807e88bf0664434422f91c208ba22ec16d0622021c33d40818222020217bcb8105ee12bc14d40b181621adc5c0428395ee2ad457e828315b511660078d70867302c417d411982320ce222ac04316d5114e2cb8ac683df165c5b340b783de3312059cd9b016602dc14b444586b62da221ec54b0aa2208220ec8d903a507b634081ec877b0ef45b68311061a1baa20cca5915ea0afc57c44058802124a1efcc6f0fd20c8a183c0b503590c065238307061a0c021bfccd719b639146d382fc85a3120416841ef8d0a385c0f78d5d03d90b1e1638bbf16410b1e1ef8a5b058e298211dc15f02ae04e20f8c68103e1056e0ad837f0b26088411d815a87c7231449a82410f9d02c60588800877b2dc447d437f877a)) (q (ReplayFast.packedGroup 6 0x9e613082270d2a04ac1f683eb034a092c513825704fd09be095842b135a00841bb827a84c309bc095422782560984113826f86aa0d444e44227935a098413782271c46186430682790255089e130826f025626b41f683eb142e270c113812704ff0f3432186130c1509860af826107a20f3c1d3812b135a0a4c15f8e230c3218343c9827f06aa26ea13fc9ad02560afc0af86950042159c2b183f104fe24e44a486ad062e251a149c15f04c20f441e78695025626b41f882270526286416b8939062e33aa149c15f044e09841e783f11202057c13083d10d2a0c5c24c42618d2a057c09589ad07e20fb41f7829d05b20afc16b8a190aae0b0c4bc8969052633642818260858726b434a82c302bd0b660af8695135a0fb44a182c387ba093a14ec9ad02560fb411382bf11ed089e09583551385057e1f588f9135a057c04683eb10a5057e11383eb0f9904964d680670ace049c0928a1302be181212bc9ad139a049c513422782820fb41f5892504ae089c34a83d712de0764149c557099a129c1b4869b0465095e1f58e2d07ae23e40958275135a0fac15f82d7143227341c88257122509be09589ad057e0b5450b413b881615b409d425b8aa213342484227808e1a52071c0e3044d092e09589ad05ae0b54513415f935a04ac0108358827715ac0ce412b84b626b41f883ed07de0fac095891b123a240c18c88f50dce021c09f87c8825704ac4df825b135a0fc41f683ef07d604ec0af8a0b024e1f143e687cb0f860c6418b82c305b2280450782a911121544296824a82bf04ec09589bf04b626b41f8815f08061004127829304de23cc4df87c301ce1d8a149cb3512021f14073876484df0fc41f68293010e1f143e5826f0f8d0a4e1f883ed0dd21b94371826f869a09bc1118a08849f0fc41f683cf0f96241447b8319010e1ba20afc13b025626fc4d683eb0f9a04944ff413b825626fc12d89ad07e20fb41f5813b049e057c492890711f20f5c489826f869a2824272839107b2283c66886b704de37da0afc3ed07a6057c3b5424f87e20fb4149840308020f4c1ee890512220bac176834d049e2822149c3eb0eda057e08289f8827704ac12d89ad07e20fac505815f0276241c1728a01058623e209dc12b1416096c4d683f107da060c09d8115120a0b9447b82c31401057e0958a0b04b626b41f883ed05262f640c1813b02be0454482831711ee0dfc16c8a0e8527346c1f883ed07d62494483861d022a11cc322412b84b60fc41f683ef07d604ac14e83a705ce0cd44928907123a187408a86450d6e04ec1498718866b04ac68d8183027604541f683ef12360a041ae88db17350b9e09583a71a360fb41f7878505ce060c09d811512360d741b542e78f0a04ac1d38d1b07da0fbc1f58281124a25f448e429d825a0b9a08ec29d023a338a173c9c90052269c1ae8334825726b4014812d05020d74173839d025627221cec127134e0cd62338a2085cf04b41f883ed07de0fac3e287cd0f921f2c20282930f0a0e7212dc9ad07da0fac349869705ce04b434681270f9a096c3e542e7825a0502125c32906462f64173824b0f91058e20881630c6d037e26f80df066911b6215827c88d70ddc602444988da0722174c3ef07d6040c1748348887f269c16989a8800726544e689c306920af400143bb803e008c4ca42a387e20fbc1f583870c6e18ec2d38613077509fe151862504fd10be1f688f6880b1e742b6840a87eb00bc4ee43e9850226fa148c3f107de0a421ecc2c505ae28021acc37706b10cde1f883ed07de24ec49e833712710eee65c828a8763131c6864377972632fa1b6c5391be50d662168ce886930fc41f78e1e85470af415142ef85de03421a1c1791af50d062d084d2860323c445c88ff0dc2212c0518585047e309a177c499005b00b406a42e1890a08fc32542cd96a220f2035c06b06850ace035857080ef01ac03b42ad80d635fa0a6c06b02990a76035834884ef01ac2be420f80d6083a09bc06b026d09860358404826b01ac09a425d80d60b8212ac06b06d909460358340849f01ac1dd424d80d611f2125c06b089108d603582ac846701ac177416580d60592114c06b16b5089e035843e819301ac064422380d60d620fbc06b13cd07a603583e883b701ac54e40e380d6038a0ebc06b08d50746035881e839f01ac3fe404580d60112070c06b01c1072603586c8838f01ac2ae416980d605a20cecc7b066e1fe2060c1d100e600ac0e3851509da070412f81e9033a106c23c847b193211c45bb81cb0392066c516806b0d8a07440bf86f705c235141a080c119de33b44aa82cd056609520cec1cf033a262a0e3c1d100e607dc6718d0b039e063c1d88227038e07020e8c06b009e074413084571315074667184fb119e004c685897f013106de42a80850f9d06ce3578bf083630744180419189de109a08bc80706ee01fa07ac0110931029e0d78a79014d03063628738814f029c24d81b703622af2053ca35147e06cc24d406d9bea0b9c1e88046805b01b40c680a9018202b405580c3014e055c00980b901ea097408b8afb14762b8c5b9802d112506360dd8bbc805b2c045b98ae3036e00ac3588b910f22143414e802d15ee2a9c57a411782ae01b412e80ab00561acc07a80a9015a029c0b08117032206340d08c1b0d620fd42b6842f00f6) (q (ReplayFast.packedGroup 6 0x116a072c791040902065bd85ed19c231e203ac15b0029009621583308043057c24c4015801a004c02982dc801b12642644005800a00540c08b82800b00543088369024a063c07c86c5001a32a428685091c8a2d3c00281410d8e020407286bc800b00840928015001a15b4119834706d232a42868509002639142b98d490c22063c5c881fd0302333c0128345000a04dc10181b9001e2bfc57c8afd046e2b6a007c1ab054100165c88369001a32a428685090026333c7228573004a0d146a48021024a00542b682330c220604100898303820f740028865068e0a0c1508c21047e08c410d88b6801b1844092801501f2063c1b48021040e081435889830d8e068403a844500e6003400781db09a5003e2b585a107c213c400783b8804303d402689770041013627886aa8043005402680210d55013607a8611002a0604092804d031e2da408e40f581ea129425184a7002a06041b4818307ba36dc26a812d1b9a2e0a07ac4a5094612a400a818106d20494213844509e225fc01081cd05e2125c2ba84d500961e3c677402189e208ea00ac0150842142a00ac0150836142a00ac369038e33f428185731c8a13dc0e3850b08e2320c0108611030204940a08281031e005423a82ab152206f420c4015824a005439980f519dd071e1b48b76833f15342a981c681f3067c07c4227891a1352111c53317b9082624284d683eb118c59541e9962218cc583415596a2013a096c56f05320a54701801506b607a2057c437002605540968da307e602ba0f4c22311d502be0098b510ade2f1c68684370aea0b3c6a381ab0e6a1d8c3b78755015e121c041802b0bbe20a43a6412d8026061c0968da282ab2d440aa412d825a1792057c2f5015e0b2a031c0630042123454f4063802626d4031804e837b0414150400f991e2a0427c84970946003c023802f091a004c24b846f17220464071800b071a069601e82fc801f23f46478a81091a004c26a886d09f2003c0c784971a0e075c23785a301621bf408d8b8315d5052643d81490dd5038e246801301c60e320b3c2fb02c20dba0b1c14108ed057e092809882a304d45d5414f8a620e8419e8644829b2b745858ab70bb62c120a5cba50c9105260508342824b13e409240038006198a09fc0030b7d04be00181508257000c32741298006175a093c2f9151a2b945778357107d049627a8908823b0a1c09740e38086070206fc4b9003e082206ec369140501f6361814b0d0d01ae14789310f9a0f24489402186d20082033c48f0a1500860108a04804b045460b83a507ae1cca010cbbd002626d4265809703d2331c0e04003804226ec00183f506aa008c012899b133a04143b38067134a037431a865c80cf000c4dd83f506aa0fb41f584e506b6269c1a981290b9219041e6806b087d009601089bb07ea0d5401183ef07d6040c1c3863b0c2609f4216869500ce27da010c9f1000626ec0108103133100864dd83f506aa008c1f783eb02ce11b2001c6950042000c06380048007000c4f14005808637ba001c9bb07ea000c1f883ef07d60d5423589fb020a0e1c0b182a28007000c00284e5004a1a2c035c36900d61ad403e406b99b601aa03ec14d0a960722012c02500cf0da4033406b8d6a116c224842680cf0ec466a82550392116a012c00313ed001600289ea80072d4422580df00ce000c1a38025133e0ba44df402580ce10b403582d3004901ae1a38005077609f430685a7069226941ad89a680cf037c3498691085a0d242d3860d16fe1a5a001c47f0896001401283f5057a0b4c216806b0692169c3068067000a000c035c021134a269c03589a080cf2dfc4e340038692169c3068b7f139200840358002804b008404180670ace0fc40a4814f0abe0fac47c88f1062e0c6447d86e10b861302002c005004a0d1c1a683e8804b0014010807d0c62186c14880df0d2626fc4e882e9133e00940638d0881bf301c010407d81ba037c4de400587e20fb41f7834b00fa0cbc1968005024901f61f883ef0c6216ac30d861305120a2c2088cb88043038c03e8127135a04ac01083f107da0fbc1a5811d065e0cb4092c007082627f4145411d825601f409380e3069626b401083f107de18c42d5861b0c26312414440e380fa1a54113812502be100c09f812b023a271a03ec695044e04940af840308020b9403e839701c504fe1c8807904ed049e09589c1023b0d540af8695024a10044d683ed023a24445cd824e823b057c092822707de0f3c1e88391023a243a092c127135a04ac09289c905aa10ba093c12504c2089c34a812b135a049c4e581a5139a19a430685a7027e27041a48291132a06f44db413f824a26b409589c905aa089c34a82e5027d049e4d6812b024a272416a8261044e057c34a83f107de09bc47989c102760b944814125935a04ac09382d702be1a5409f83170632049209fc261025609d41f88939066e0d82092c9ad0256049c16b815f04c2089c34a832305ca04940fa88f2824b26b4095812705ae057c0c488b907de09cc4a7813f024a1f620fac3ed027623da093c261044e057c34a812b07e209e4125846f04b6049c512846b14260b940fa8c9b08162402093c15f0d2a089c237825b0e8e098409589ad07da0fbc16a81270fae1f6c09d87d8849709844d6812b00420fb41f5824b144e28a412b82f308d9) (ReplayFast.packedGroup 6 0x24c061801310aa049409a869f0d4a0fe402a823900ef120c1d74055801e0dd4092878d024200bc03b80790e5629045888a9b06e6015203cc077146501ce03b8a9917d60074092800f0026024c048807900e62fac00e80771482041c0178b1100ee290403c80910126030c092817f024208444bf87590d3e2a6c02a8347069e0944593405583d2185c00980b901d6199c2e38b2b0b6201541678abe80f32c0c0928077145608e2039c0d7047208741c2820d047e139c28a83e5090e228a00ec01d00e62b8c09681d280e72fac096801310aa0494017800f05fe2bcc57280d715c601cc288884280e7120c16986731091007603b8073003a01dc0558d350122055424987e8803b10a40bf8121005e01dc00e81c100f202ac220819b15e62b9420f842d151a0364070851901dd01e603b80738a7a2a6200ec42900e6049400e8af280e701dc20a407182fe003c03b80cc808b003c023401d802609c2007c2ff17a6003c00e804510ea0c6447884a1014a01c400988fb1172212c4aa8bd90f8634bc3008bb517ae070c0cc81d480e3004c47d88b90b1e1d8c0ba85d503ce09a4325888f0326177436b84f50ac90116022804f802612642ab81ee808b2f4c0078187063201dc01780450d4e0bd403c83d306ce091a022c02f001e0ed200ec00f030e01dc220400f801e005603b804e801f004c00a80af003a003c0c683de803b00540c38013093203742ab85e4801f2f4c007801d1722011429f8b83007101160158187002a003c07a801d008a05940ae8183087610e418c8baf002635d44678d1701ed011603b809102221a7c114401d802a01dc00e800f0632060c5d78d050056061c02280e501fd011607a8187022224841ee813c801f005403b8457015e2f4c09881c90a66003c009800c803b063400ac077005e06bc061818717a60c6405c81c11c2e00ac00e82af018200540d081a3008a03fc41e8b8315ca0dc404b4045830e004c5ec841f12aa03845798b2b162228cc54d8b270862381a00ac1c1005e00ac0c382af0026005402281ad097a365c646808b024a2a940064015838200ac0c382af00e61ac40488071073200bc571818f002a066627a85dc80e71e4403981cb193103060c38013093204b466a84950b2e32340b281d7040206b204bca3915ca2214579401d80ee0c640e08e17005e06640d78bd3003900e62cf8af2803b025c00e8b8309ea13dc27680c10365007600980b914722b945788af315ce2a3400e837112aa00e42da812509f2352c243824a826303d412a84ea8183030402740cb860a317a063c01310aa1fbc11e88ec806f101c01b840880ef095c09880770196031c27c84e0826301dc06584ef14f2031c02f84f9050e30340f9807f05ea3812093ca7d0379032e3c68a7900be13e4214805d026216642ab8b7d00ee031c60682c102c60754093407780ee13d43c6407789ea098c53c805d00be031c0658b5117ba01dc1cd822b00e901de27a802909ee13b453c805d00be031c0658c0d03e611a42f7807707360bd416683e70379096e10687ae84af14a464f824684ab060c29581c8824f0bc4093417b82f60a9a127c583077e17e2125cdfb0f4d091e02b801483d3173c1aa80ea81170cac04581e88477166c19f41818302310a105c2cb0415009603f8dc1004908de5418a4c8467364429a8712846324cc10d88c48443127c325421f8026357a0a5c14b01a1083e36b8d49034214dc4c54203879617020c0c63d0e2102c62c1848b18f9018e1de80008093004c04c83210092149c0c0802b002635a46038d41190600140928ae515d22bcc15e8aa515c5012602481251a0e018c6038321000a2bc454680b115ca10ac0908ad901b603ba058c34709f501261908049005613642ca85a1002613546b48ccf1a0e02c40d880008093301c02481250302129c009804d000a1d6c30f410585fe04120ffc501056504460ae8111098907f61e187c283f71c8c325402d805a03420fcc09914cd079628183d483b70ca400041c7824a0adc3e141bd856e05043e141a5885606f2096c0130259065e2ab845282d30c9c5b7800082af123403241059c52138a076c5050d81020635d869f02d100de0ab8e18804b010c0d240018c22000454a802515d50006014803716a2000201bca951612008c19d8b2308da185c2e78aeb020a00da000c33b01020004591408195be2bac58480ed152a0ea4012808081db2a5457580251779020616582c706d2083a01bc0ed01b62b7a000cb09152a2bac56f80db19be28f453c8c0d00022aea012ca3d0202000455d8adf01b606bc0dd8b23004a145c10f85f30bea17b432b824703f100960008abb037600945918a3d0202007456f80db03fa0a041a380ed0b8e16c44ac8b13198a000455d801d15be036c080834701da171c2d88959162618e42d485c50bda145c123838903f60d8c1108c6d17f500965918adf01b60094584400195be036c0d781ff000228f400e8101006e02042d78058800306fc591844b0326070456f81ff035e071c0828517043e17cc2fb8b7b0b9a00040cb41cd825e17a40f241c7868e0a1419d41bd88a2319c23641ab8a861d8a07fc09b01fe05920aac1bb02a9063e57c8af5057a2c0a09dc3cf0275060e20d80f482bf22ec18286de826f1684268412d824a126208ec5970aae101a07ac461091a)))) (q (q (ReplayFast.packedGroup 6 0x2d4418b82ff17a616840028013096e32a42698cfd08aa2b9c5728af315e201dc0d780170cb218540be8cc714ad01de00980510352029c03b408b8b1612ec05f80a110ed01de40b880d0ffe156c36c4075800a135202ac0050931011e29d825310aa090c02a86ed001e1dbc4b6895511f605ac023895280ab048429d80b9036e12644aa81f8808f011c2bf8bd3118d011e5e988c8800701545c1866d140e1c8403c849f00ee000c33c8125011601d404b80470d46145c2d240978eaa1edc0b588a5021207145c880f9117e03cc04b88bb013e028436f800f032a38a460a829b0886081204fc2490399025e12480a51bc217a4097408b800619e43368b8317e603e45ae400380aa1c8403b80031706022c3aa8b9106fa22fa045c079090a015403b8a07013e011c10d823f18461d346a4870480ef281c03c849f118e1dc4023817500ee0b8433c4077918e011c03c8a07024a1f4411e8c23090e1772001c055170615cc2908575140e1c8403b8b910a5e0b6c10382050cf205840c98079090a000c4638771008e05d411f822080f301240bb40038afe12140018047047e079c0a382208007127c12488bf09fa0c7400188bb05fe0bea03bca0704921c842908049170601dc03a80790462086c24f8587114a071404f86790a5a230460e85fd0bf617a409581e309fa064c43488be80f3231c499887f028a22b203bc7550ede05143a640758f66049403d40558cda10945c14053891a3002024c0530ab2014c5408013061205e402385dd170619b42128a07091a001409b88d50e4200140448c410b7618ac171829f009200bc17a40538bba0014336848d00aa04dc18d838f1706117c503801300a60c240508179008e03f42878075049e05ec64783ab18f613e449540758026014c18480890e41015608d8b8280a72e0c08d866d091a001409b8d7c808f014c18d866d05fe015410d8075008e1bca03ac0130df5015602981ab00a619b417f80470625014e02a821b05fe19b402980470edd014e17f805300aa01d410d86cf0622177203ac21b0ee619b45c18013084a1dbc503849f00ea1d345c887690e4208e427e823f00ee1a8c6a4856b183101de2c5821b048a096430086030252194424e8523074e0fdc3b540758436004c3b78b830cda10945038c110e410156336805305fe2e0c49b80550dde004c2128933140e1774181890b00ea22b4608885680eb02b4009893309062e0c33684250ee205d45c880f90e420bdc11f807f1912047c49440558ee219b42ee82ff06220c14118890b000a123471040538cda0bfc0298c630611014e029805480d7249c033c10b10a901562ee831102ed014e17f8047800a089a008c005091a1f82005c8bb02be313c34480ca800b0da400282ff10da33f4005806b094e38340b38a808017002c0d880048017001417f840e800b0014000800b00ce0c5c6ff400b8c2233940008005094e01ac17e80b50996004c1c68ce50016000400284a700d60c5c6ef811880170014253806b05fa02d44bd8001099a132c0098cfd17ba07fc28281ad071a164a002c001002200140058029098e012453c81b9004e01d40d78369008e014c285816300a9014e024814108e2014a03ac2c108e2147202ac4b7036a0152023c1b906d201ac247823502b2071c0b181b4800b155c005800500232f4c0234005805229e40dc8cf7092e11bc008800500a7195403a4011835e01241b484b70d960152005c02f00020124005801300f2011c5e980770092002c064804717a6132c009849708de1b2c58780110a2e0c7c1e7805309ee146a03cc0010092002c03c8a9308de07da03cc04717a6004c03bc84b01920c0467b8053000a0752039c0a1014621da035c01300d6164a038c41700ad01ae0388c1500d501c65c880e3088e305470b80b7094e093467b406b86d20704021829b0836142c14b8e0d19ba13e41bc40558eb62acc578856915c9011610c8772803b003c4b64019801e000200ac4b30031003e00a84f5002a003c6ff4015802a327c00e800f02e201ac022801310aa263c3f588e50986180c2f0800f0026189c4ad4045801e00740358b1d00aa05c417f804500e21eec42288e903e223442c083cb00e612fc33285e103bd01ce2c08561093e1514439867d0d0a178c0e181dc80e3003c17f864b0ac223e44298931060e0822035c01d00aa01ac038800f02e20bfc039807700f221841e0858d0ce6127c1fc8425105501e600782ff047a152407d407785fe0074007817100aa01ac03880730026126403b87a900ae088203bc70f084a096c579407380e61e9c3e1823f077e07ea039c3c3048207ea038c00f02e20bfc168858d0ac2232402b868280d7004c42a801d05fe01ac3de88ed187e191c46985e10c4d01ae17f801310aa01ac11f8ba107860efc3e1406b802601da02ac01d05fe004c02a806b10aa01c403980778fde031c2a3896280e7004c42a82ff091208fc0fe8ba080e3004c10e406b80aa007417f80710f4e015c0358579108101c6242806b80aa007400782ff00ae08e44648385174224dc27b806a80ab003c00980d6803b0074092800f17d61e3403980710126024402a807700f210d45944079803a2fac092878d00e601c4049809100ee04943c6807880ef004c42a8125001e08e403b851510ba21bc241859c80ef01dc1fc40558122) (ReplayFast.packedGroup 6 0x5e5e98187001a003c001840d0072005c0168364802f00340078dad078d002601e800d08b234fc0138c0d007e000c5718017001207b425684b10926064402b4009802e15d401f800d007a000c5468ad901b600a45728023181a2acc013803705fe34fc03080511b82002417c822b0dba22b404588a4802f00fc006803d000600a45728a8d15b2036c0118027181a2acc01b80171a7e018402083230013010c5738267031600c400682df004a0a344da8ac90c46295c0348008807f011c01b403d801a01940df8d59004e00340308043007e00f46fb8bd31a7e30340768065002200dc17f81bf035e116402083ff09ea13dc399898b05021194022814d0eee0d941cf8485117a21e426d805f044101161358af115662b945768a8d15b214645628c05031610ac2d6403d801a005c01d4037801a009c0308043007a00fc22c804500920ce43ae85770ade0dbc5408bd3006e30640018151150e295a024c045001a00a4000801702d22f4c00181eb061501160068065037e009c0308043002e00f460684f50bb205a4022825f127e015a023c00d002e35ca022c02f151e2ad45808ae315ea0d5401181a48023006c005c005091a002c1a084a5026e1684654804706be13946cc892100160014246804d0681002e246807505fe011c008800b09f21f92005c047001612340028527195201d417f801104a6012433983a7008a323c54083ad033a1dac1c289288023004409289310016011c129804910a608fc57140118f9a014c008830711f10046005804704a60e3c02480130dd600440a4808510a5014e005804704a60e3c00986eb00fa214a005c06300d6002c3db80130dbe22e404388c9079601e402388c7000a210402b8099091202c41db8a8b11860f3c527400b80d6002c0238d7c8017018c03580130dbe01e4464848d000a168409b8053117601cc45c887102be21040448489017a002c2dd88c1176a01ec2a08de10386047c452407b80f609941b6407982e61d52035c143002612342d1800504d9018e2cc8047118e1d546e980130dbe1d540b98011091a001409b88b91082004c5ec83fd0dbe21c4002800b0c12230202fc365047e0e7a023c59b091a147c24680051951006e00d891500c61dbc040893510aa01ac02387cf17fe23144498175047e085c40a820f1156149447d8955078a30e2023c0470242017c03c406b8ede006c48a806b0f9e039c546405f810224d400d89150f9e0f2442a876f0b0a017c00c807d0dd901ae42a8081126a1dbc023806317fe23140ba808307a601aa041c0631942011a040c4f500c501e65e988c480d723ec1d9892680c7006c58b40478ede24b400d83811229006e0238063008e006c01dc3bd03b5006e47d8081008e231400d87cf125a1644035401b803200340078047125a0204493817f036212bc31f80930122215403c810f0226006c455803b021a21f203cc047011d018e0318263043d018e0238063008e0ca2033c00f0651011e47d804717a623146e88081124e01e403387ce80f323ec5e988c50ede05d4040892717b224d4023807907662152023c081124e328c3e78083074e0f6c47d8935011a011c462408d82de141c0c08241058a30da041cca303121dbc46284f3010624d2040c09b126a13cc046876f0276020448f409b811a04ec48f809b194602043b7409b8ede026c04188c4813735ac046c08d125a344c05c81da811b1bb4007809f118a026c49a84b50119027e5e78185001a003c177885481371bb43b78019001e017c08a82a5011f05fc3b78019001a24b40d884af055a024c0488332811b1dbc496821f06f6079448f40838f9e017c0ba85850a76094c1f182590c0e0064376820311f5017e0ba85850a76094c1f182590c0e174c3e7805f011a2454041892d070a13dc499408d87923632041c05f04a614ec27f82ff02760f3c48f8e2701030df4499405f81060bfc3e788fb010e017c376407795ca2bc45798a390592037a037c0190172023a02fc00d01a10176009842917de04e201cc01303b1007611e808d179900360078001001a00e400e84e313460412006c00d00262d4401c89750e3e0074007800109c608bc276804b022e10f2006cb51007225d453c826300ba017c00e800f0026031400084e3045e259c4d1864900de0e8c04d8081021e108c03d800c803b007401cc00f000201dc00780130072065c24c403980ee2f4c0518029001e00e425a86bf013e2eec1c98e04807301dc5e980030071028e53c80ad00ee061c00780a301a5027e00180770052003c25a809f1c09028e03b8bd3000602b416f818707f600a45a8800f002602e40998ae515e21a740d3842b151a0384011851904fa183c316831509320b22040c0ad001e31b404080b2813f003c0da855714dd01de03b8a7900be003c00084e3013e04940078bab0ee9027e0078a790002138c056809f150232c46068c6f16a22bc40148ae5156610cc03b8bcf035e34b426e8a57116212e457984290aae2fbc0a787b0813f01dc5e7800280ef29e464f805d0032138c0018a811af201dc15a8ae280ef02b412e805715c50086002800f0041005e0098065091a01dc002801300ca12346548d3f004e005c60680e31921025e0ad82131b7a0aec41b4077802e001411d40178026055c03a802f17a6001400b85f1091a32a467e8048802f)) (q (ReplayFast.packedGroup 5 0x14092801300221d8c0928013002200042cc88b9024a004c27a80f10436003200bc005024a0f6c00980110ec61f0c47984f517a622e411e8383002b2f8c52c4011805e0b2a002c557002200bc0928013152611bc0024011803a00842ab81c68017004402a8002800f0054003800b00010056013800707a20f6c2ab84f5050233c4025820a8017002c00b401180162552007c00b128100360058c448013002c03340078016003c0928c9d000e01b40cf800d083610e415880110aae012c0044011800e1534116841c8013029c00487f0801b04942a9806d039e109c40382a90e5e155c0928013009613d427440078aa601b40e7854d0aae13d402d84f90322201c092800707a20094270400780160ae40064003800e2a6c5208af3020200bc0018762800f00a454d8b1106aa2a6c0118a7915e606e40df8abf034a2caa001cb1100060b2c1ca802b0029000e0058a9b02062c441aa801f05fe006c00183fb002200b4003827d0c2e184c2db863b00b20e2c0d78513089a07d2003cb1106aa040c4f98007006600d40748121010e05b4533813f00562eac091818e805b002c2188b2b15e62c4454d810306aa007c016801b059e000c0078abf18de2f4c3c587350eaa16cc050849f0b1e172c22e80ea805b002c00080bb072a0c44187802b1756245464587948017002c2dc402797b2004a002c0050929007608e801c804b2ecc04a401d800a000a004c0090381006609280128007000c01d401780060ef200ac0031ad1004e00180988023000c367400f80060c8a006c3250007005c00c800f001a06c40568d430c2200440018c9f002e05c40098019107608bc18684870b1e00743e64003804a00340078c9f000605fc09280150ec6015401683ae802b000c0928c9f001a003c3b180cf0126024435885731a922a9411b4003802a009464f84f50005005600a800d147600940838762802b327c00b8019002608cc3088c9f02b6009400780270062025c2bb86490902005403f822a8063327c0ad800d001e15d429b85390295009e3088c9f02b6088c64f815b0062003c0138649001a133c0078116806300340078421189a054c04e8db0804f15d425584b31b6100960178025193e00340078c65025a2b8c02e87b2804b184401281bb15ca18440d7800d15662bcc0378a38804b009400988550c22327c00c81af001a003c03b802d15c6090c11f817f0f7900963c38018802f00bc006800f01a2005c0128013003600ac5e98187003200340078dad01aa21ac5788ae303a202a425c8af318fe04b40384025802e061c00c800d001e02e45de818d009e153c2278ae514722bcc0d781e11bf1) (q (ReplayFast.packedGroup 2 0x13e4140800500020064025800717da049a003c0050b320004092852f0cbe13d415b80f11b7a0852000c00707b600240004007800e0f4400281250026166427a804b050233c407882f511721d8c3e1821b047a0052003c005024a0004009859905fe0e9c27a8007050203c417a82250f861eb445c4001802e) (ReplayFast.packedGroup 0 0x584f509f2367c001800100a9000e001800f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18678 : (runProg 6 (evenMask 217) (s18678,get4 s18678 0) p18678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5259 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1387,Z6539,Z1387,Z1387⟩,Z2494,Z3614⟩,⟨⟨Z244,(R Z5589 u102 102),Z244,Z244⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6999,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z2763,Z3879⟩,⟨⟨Z579,(R (R Z5761 u36 36) u100 100),Z579,Z579⟩,⟨Z2032,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2032,Z2032⟩,(R u127 Z3049 127),(R Z4908 u76 76)⟩,⟨⟨(R u79 Z787 79),Z5849,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u44 Z2255 44),(R u63 Z3266 63),(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5294,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1447,Z6659,Z1447,Z1447⟩,(R u113 Z2534 113),Z3649⟩,⟨⟨(R u15 Z308 15),Z5650,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1873,(R (R Z7112 u74 74) u92 92),Z1873,Z1873⟩,(R u63 Z2826 63),Z4428⟩,⟨⟨Z671,(R (R Z5777 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z7548 u24 24) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3124,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z952,Z5999,Z952,Z952⟩,Z2344,(R u127 Z3298 127),Z5062⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1516,(R (R Z6804 u24 24) u88 88),Z1516,Z1516⟩,(R u113 Z2633 113),Z3745⟩,⟨⟨Z380,(R (R Z5712 u36 36) u100 100),Z380,Z380⟩,⟨Z1932,(R (R Z7332 u92 92) u94 94),Z1932,Z1932⟩,(R Z2884 u24 24),Z4660⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5796 u102 102),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z2133,(R Z7665 u92 92),Z2133,Z2133⟩,(R Z3199 u58 58),(R Z4985 u76 76)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z6135 u74 74),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,Z2363,Z3397,Z5147⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5389 u86 86) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6952 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R (R Z2697 u100 100) u114 114),Z3823⟩,⟨⟨(R u65 Z447 65),Z5739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1978,(R (R (R Z7499 u24 24) u88 88) u89 89),Z1978,Z1978⟩,(R u122 (R u113 Z2940 113) 122),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z751 79),(R Z5814 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7774,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u63 Z3238 63),(R Z5011 u76 76)⟩,⟨⟨Z1129,(R (R Z6366 u24 24) u88 88),Z1129,Z1129⟩,(R Z2395 u102 102),Z3528,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5267,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1392 u92 92),Z6547,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2502 u108 108),Z3619⟩,⟨⟨Z263,Z5605,Z263,Z263⟩,⟨(R Z1786 u36 36),Z7014,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2773,Z3886⟩,⟨⟨(R u15 Z621 15),(R (R Z5765 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2039,(R (R Z7524 u24 24) u88 88),Z2039,Z2039⟩,(R u127 Z3057 127),(R Z4916 u76 76)⟩,⟨⟨(R u79 Z794 79),Z5859,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u44 (R Z2266 u36 36) 44),(R u63 Z3270 63),(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5311,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1494 u89 89) u94 94),Z6703,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u49 Z2542 49),Z3672⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1911,(R Z7133 u74 74),Z1911,Z1911⟩,(R u127 Z2841 127),Z4548⟩,⟨⟨Z690,(R (R Z5781 u36 36) u100 100),Z690,Z690⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7562 u24 24) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3151 127),(R (R (R Z4943 u76 76) u86 86) u102 102)⟩,⟨⟨(R Z966 u81 81),Z6023,(R Z966 u81 81),(R Z966 u81 81)⟩,Z2349,Z3320,Z5101⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5372 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6837 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2645,Z3761⟩,⟨⟨Z394,(R (R Z5716 u36 36) u100 100),Z394,Z394⟩,⟨Z1936,(R (R (R Z7399 u24 24) u88 88) u92 92),Z1936,Z1936⟩,Z2891,Z4688⟩,⟨⟨(R u15 Z730 15),(R Z5801 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z2137 44),(R Z7689 u94 94),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R Z3203 u58 58),(R Z4990 u76 76)⟩,⟨⟨Z1064,(R Z6155 u74 74),Z1064,Z1064⟩,Z2367,Z3415,(R (R Z5151 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5413 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6971 u92 92) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3830⟩,⟨⟨Z481,Z5749,Z481,Z481⟩,⟨Z2007,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2007,Z2007⟩,(R u113 Z2955 113),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),Z5818,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2236 u108 108),(R u63 Z3247 63),(R (R (R Z5015 u36 36) u76 76) u100 100)⟩,⟨⟨Z1167,(R (R Z6375 u24 24) u88 88),Z1167,Z1167⟩,Z2401,Z3540,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5271 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1402,Z6564,Z1402,Z1402⟩,(R u49 Z2509 49),Z3635⟩,⟨⟨Z275,(R (R Z5610 u36 36) u100 100),Z275,Z275⟩,⟨Z1791,(R (R (R Z7085 u24 24) u74 74) u88 88),Z1791,Z1791⟩,(R (R Z2800 u102 102) u114 114),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u79 Z646 79),(R (R Z5769 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2046,(R (R Z7529 u24 24) u88 88),Z2046,Z2046⟩,Z3068,(R Z4924 u76 76)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114),Z5871,(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114),(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114)⟩,Z2326,(R u63 Z3274 63),(R Z5047 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5342 u36 36) u86 86) u100 100),Z88,Z88⟩,⟨Z1502,(R (R Z6737 u74 74) u94 94),Z1502,Z1502⟩,(R u49 Z2597 49),Z3699⟩,⟨⟨(R u79 Z341 79),(R Z5679 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1922 u102 102),(R Z7161 u74 74),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z2850 127),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z696,(R (R Z5785 u36 36) u100 100),Z696,Z696⟩,⟨Z2107,(R (R Z7640 u92 92) u94 94),Z2107,Z2107⟩,(R u127 Z3162 127),(R (R Z4951 u76 76) u86 86)⟩,⟨⟨Z978,Z6072,Z978,Z978⟩,Z2354,Z3352,Z5127⟩⟩,⟨⟨⟨Z141,(R (R (R Z5376 u36 36) u86 86) u100 100),Z141,Z141⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6890 u74 74) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2671 u36 36),Z3773⟩,⟨⟨(R Z402 u88 88),(R Z5721 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1940,(R (R Z7407 u24 24) u88 88),Z1940,Z1940⟩,Z2906,(R Z4744 u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z5805 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z2147 44),(R Z7708 u94 94),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u122 Z3214 122),(R Z5000 u76 76)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6255,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2377,Z3452,(R (R Z5155 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5454 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6978 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3864⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5753 u36 36) u100 100) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2016,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2016,Z2016⟩,(R u122 (R u90 Z3001 90) 122),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),Z5827,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2241,(R u127 Z3252 127),(R (R (R Z5019 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6391 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3560,(R (R (R Z5198 u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5282 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1412,Z6623,Z1412,Z1412⟩,(R u49 Z2524 49),Z3642⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5623 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1814 u100 100),(R (R (R Z7091 u24 24) u74 74) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z657 79),(R (R Z5773 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2065,(R (R Z7539 u24 24) u88 88),Z2065,Z2065⟩,(R Z3093 u58 58),(R Z4930 u76 76)⟩,⟨⟨Z948,(R (R Z5975 u24 24) u88 88),Z948,Z948⟩,Z2330,(R u127 Z3294 127),(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5351 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1509,(R (R (R Z6794 u24 24) u88 88) u92 92),Z1509,Z1509⟩,(R u113 Z2622 113),Z3726⟩,⟨⟨Z353,(R (R (R Z5708 u36 36) u100 100) u102 102),Z353,Z353⟩,⟨Z1928,(R (R Z7311 u24 24) u88 88),Z1928,Z1928⟩,Z2871,(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5789 u102 102),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2112,(R Z7646 u92 92),Z2112,Z2112⟩,(R u127 Z3166 127),(R Z4980 u76 76)⟩,⟨⟨(R u82 Z999 82),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,Z2359,Z3380,(R Z5139 u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1630 u24 24),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2691,Z3799⟩,⟨⟨Z406,Z5726,Z406,Z406⟩,⟨Z1944,(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),Z1944,Z1944⟩,(R Z2910 u88 88),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z5810 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2167,Z7733,Z2167,Z2167⟩,(R Z3227 u94 94),(R Z5006 u76 76)⟩,⟨⟨Z1086,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1086,Z1086⟩,Z2384,Z3498,(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5466 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1734 u36 36),(R Z6986 u94 94),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2744 113),Z3874⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2027,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2027,Z2027⟩,(R u122 (R u90 Z3010 90) 122),Z4893⟩,⟨⟨(R u15 Z766 15),Z5838,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u44 Z2248 44),(R u127 Z3260 127),(R (R Z5023 u76 76) u102 102)⟩,⟨⟨(R Z1259 u26 26),(R Z6455 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3589,(R Z5238 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5261,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6540,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2495,Z3615⟩,⟨⟨Z247,(R (R Z5598 u36 36) u100 100),Z247,Z247⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z7001,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,Z2767,Z3880⟩,⟨⟨(R u44 Z580 44),(R (R Z5762 u36 36) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z2033,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2033,Z2033⟩,(R u127 Z3050 127),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z788 79),Z5853,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u44 Z2258 44),(R u63 Z3267 63),(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,Z6667,Z1452,Z1452⟩,(R u113 Z2535 113),Z3651⟩,⟨⟨(R u15 Z309 15),Z5651,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1892,(R (R Z7116 u74 74) u92 92),Z1892,Z1892⟩,(R u127 Z2834 127),Z4464⟩,⟨⟨Z677,(R (R Z5778 u36 36) u100 100),Z677,Z677⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7549 u24 24) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3127 63),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨Z953,Z6003,Z953,Z953⟩,Z2345,(R u127 Z3299 127),(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5364 u86 86) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1520,(R (R Z6818 u92 92) u94 94),Z1520,Z1520⟩,(R u113 Z2634 113),Z3746⟩,⟨⟨Z383,(R (R Z5713 u36 36) u100 100),Z383,Z383⟩,⟨Z1933,(R Z7333 u92 92),Z1933,Z1933⟩,(R Z2885 u24 24),Z4668⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5797 u102 102),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2134,(R Z7671 u92 92),Z2134,Z2134⟩,(R Z3200 u58 58),(R Z4987 u76 76)⟩,⟨⟨Z1023,(R Z6139 u74 74),Z1023,Z1023⟩,Z2364,Z3399,(R (R (R Z5148 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5404 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6955 u24 24) u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R (R Z2699 u100 100) u114 114),Z3826⟩,⟨⟨(R u65 Z450 65),Z5740,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2001,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2001,Z2001⟩,(R u122 (R u113 Z2943 113) 122),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z752 79),(R Z5815 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2189,Z7806,Z2189,Z2189⟩,(R u63 Z3239 63),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102)⟩,⟨⟨(R Z1151 u24 24),(R (R Z6367 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R Z2396 u102 102),Z3531,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1399,Z6555,Z1399,Z1399⟩,(R Z2503 u108 108),Z3620⟩,⟨⟨Z266,Z5606,Z266,Z266⟩,⟨(R Z1787 u36 36),Z7032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2774,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z5766 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2040,(R (R Z7525 u24 24) u88 88),Z2040,Z2040⟩,(R u127 Z3061 127),(R Z4917 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5861,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 (R Z2268 u36 36) 44),(R u63 Z3271 63),(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5326 u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z6713 u74 74),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u49 Z2544 49),Z3680⟩,⟨⟨(R u79 Z334 79),(R (R Z5669 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1918 u102 102),(R Z7135 u74 74),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2846 127),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨Z691,(R (R Z5782 u36 36) u100 100),Z691,Z691⟩,⟨Z2084,(R (R Z7564 u24 24) u88 88),Z2084,Z2084⟩,(R u127 Z3152 127),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R Z967 u81 81),(R (R Z6046 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2350,Z3324,Z5116⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6881,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2647,Z3762⟩,⟨⟨Z397,(R Z5717 u102 102),Z397,Z397⟩,⟨Z1937,(R (R (R Z7400 u24 24) u88 88) u94 94),Z1937,Z1937⟩,Z2897,Z4716⟩,⟨⟨(R u15 Z732 15),(R Z5802 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z2138 44),(R Z7693 u94 94),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u122 Z3208 122),(R Z4991 u76 76)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6159 u74 74),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2368,Z3417,(R (R Z5152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5414 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6972 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2727 113),Z3831⟩,⟨⟨(R Z482 u26 26),Z5750,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2009,(R (R (R Z7505 u24 24) u88 88) u92 92),Z2009,Z2009⟩,(R u122 Z2992 122),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),Z5824,(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2237 u108 108),(R u127 Z3248 127),(R (R (R Z5016 u36 36) u76 76) u100 100)⟩,⟨⟨Z1168,(R (R Z6379 u24 24) u88 88),Z1168,Z1168⟩,(R u63 (R u15 Z2411 15) 63),Z3543,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5273 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1403,Z6587,Z1403,Z1403⟩,(R u49 Z2511 49),Z3637⟩,⟨⟨Z284,(R (R Z5614 u36 36) u100 100),Z284,Z284⟩,⟨Z1808,(R (R (R Z7087 u24 24) u74 74) u88 88),Z1808,Z1808⟩,(R (R Z2801 u86 86) u114 114),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z647 79),(R (R Z5770 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2050,(R (R Z7532 u24 24) u88 88),Z2050,Z2050⟩,Z3071,(R Z4926 u76 76)⟩,⟨⟨Z917,Z5872,Z917,Z917⟩,Z2327,(R u127 Z3291 127),(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5343 u86 86) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1503,(R Z6746 u74 74),Z1503,Z1503⟩,(R u49 Z2598 49),Z3703⟩,⟨⟨(R u79 Z343 79),Z5694,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1925,(R (R (R Z7308 u24 24) u88 88) u92 92),Z1925,Z1925⟩,(R u127 Z2852 127),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨Z697,(R (R Z5786 u36 36) u100 100),Z697,Z697⟩,⟨Z2108,(R (R Z7641 u92 92) u94 94),Z2108,Z2108⟩,(R u127 Z3163 127),(R Z4955 u76 76)⟩,⟨⟨Z979,Z6076,Z979,Z979⟩,Z2356,Z3355,(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5378 u36 36) u86 86) u100 100),Z158,Z158⟩,⟨Z1606,(R (R Z6918 u24 24) u88 88),Z1606,Z1606⟩,Z2678,Z3793⟩,⟨⟨(R Z403 u88 88),(R Z5722 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1941,(R (R Z7408 u24 24) u88 88),Z1941,Z1941⟩,(R Z2907 u88 88),(R Z4749 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z5806 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z2149 44),(R Z7721 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u122 Z3215 122),(R Z5001 u76 76)⟩,⟨⟨(R Z1075 u81 81),(R (R Z6294 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2378,Z3456,(R (R Z5156 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5460,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6979 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3866⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2022,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2022,Z2022⟩,(R u122 Z3003 122),(R Z4874 u102 102)⟩,⟨⟨(R u15 Z763 15),Z5829,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u44 Z2243 44),(R u127 Z3253 127),(R (R (R Z5020 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1180 u88 88),(R (R Z6393 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3581,(R Z5205 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5283 u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1413,Z6624,Z1413,Z1413⟩,(R u113 Z2530 113),Z3644⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5624 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1815 u100 100),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2806,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u79 Z658 79),(R (R Z5774 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2066,(R (R Z7542 u24 24) u88 88),Z2066,Z2066⟩,(R u122 Z3099 122),(R Z4931 u76 76)⟩,⟨⟨Z949,(R Z5983 u92 92),Z949,Z949⟩,Z2338,(R u127 Z3295 127),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1510,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1510,Z1510⟩,(R u113 Z2623 113),Z3729⟩,⟨⟨Z366,(R (R Z5709 u36 36) u100 100),Z366,Z366⟩,⟨Z1929,(R (R Z7313 u24 24) u88 88),Z1929,Z1929⟩,(R Z2881 u24 24),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R Z719 u74 74),(R Z5790 u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z2113,(R Z7648 u92 92),Z2113,Z2113⟩,Z3177,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩,⟨⟨(R u82 Z1000 82),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2360,Z3392,Z5144⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5383 u86 86) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1631 u24 24),(R (R Z6949 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2694 u100 100) u114 114),Z3800⟩,⟨⟨(R u1 Z414 1),Z5727,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1948,(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),Z1948,Z1948⟩,(R Z2911 u88 88),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z746 79),(R Z5811 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u122 Z2168 122),Z7742,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u63 Z3232 63),(R Z5008 u76 76)⟩,⟨⟨Z1096,(R (R Z6362 u24 24) u88 88),Z1096,Z1096⟩,Z2386,Z3500,(R Z5160 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5469 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1735 u36 36),(R Z6990 u94 94),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2745 113),Z3875⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2028,(R (R (R Z7515 u24 24) u88 88) u94 94),Z2028,Z2028⟩,(R u122 (R Z3012 u114 114) 122),Z4899⟩,⟨⟨(R u15 Z767 15),Z5839,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u44 Z2249 44),(R u127 Z3261 127),(R (R Z5025 u76 76) u102 102)⟩,⟨⟨(R Z1260 u26 26),(R Z6483 u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2454,Z3591,Z5240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5264,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6543,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2496,Z3617⟩,⟨⟨Z261,(R Z5599 u102 102),Z261,Z261⟩,⟨(R (R Z1762 u100 100) u114 114),Z7010,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2768,Z3881⟩,⟨⟨(R u44 Z581 44),(R (R Z5763 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z2034,(R (R Z7522 u24 24) u88 88),Z2034,Z2034⟩,(R u127 Z3051 127),(R (R (R Z4911 u36 36) u76 76) u100 100)⟩,⟨⟨(R u79 Z792 79),Z5857,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u44 Z2261 44),(R u63 Z3268 63),(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5299,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1471,Z6691,Z1471,Z1471⟩,(R u113 Z2537 113),Z3661⟩,⟨⟨(R u15 Z320 15),(R (R Z5653 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1893,(R (R Z7126 u74 74) u94 94),Z1893,Z1893⟩,(R u127 Z2837 127),Z4496⟩,⟨⟨Z688,(R (R Z5779 u36 36) u100 100),Z688,Z688⟩,⟨(R Z2080 u102 102),(R (R Z7550 u24 24) u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u63 Z3128 63),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨(R Z964 u81 81),Z6007,(R Z964 u81 81),(R Z964 u81 81)⟩,Z2347,(R u127 Z3300 127),Z5072⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5369 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6819 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2635 113),Z3756⟩,⟨⟨Z390,(R (R Z5714 u36 36) u100 100),Z390,Z390⟩,⟨Z1934,(R Z7334 u92 92),Z1934,Z1934⟩,Z2886,Z4676⟩,⟨⟨(R u15 Z726 15),(R Z5798 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2135,(R Z7683 u92 92),Z2135,Z2135⟩,Z3201,(R Z4988 u76 76)⟩,⟨⟨Z1025,(R Z6143 u74 74),Z1025,Z1025⟩,Z2365,Z3412,(R (R Z5149 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5406 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6956 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2700,Z3827⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5747,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z2004,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2004,Z2004⟩,(R u122 (R u113 Z2946 113) 122),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z5816 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u44 Z2191 44),(R u63 Z3242 63),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6370 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2398 u102 102),Z3536,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5269 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1400,Z6559,Z1400,Z1400⟩,Z2504,Z3632⟩,⟨⟨Z267,Z5607,Z267,Z267⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2778,(R Z4072 u76 76)⟩,⟨⟨(R u15 Z634 15),(R (R Z5767 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2044,(R (R Z7527 u24 24) u88 88),Z2044,Z2044⟩,(R u127 Z3062 127),(R Z4919 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5869,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2300,(R u63 Z3272 63),(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5340 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z6719 u92 92),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u49 Z2547 49),Z3690⟩,⟨⟨(R u79 Z335 79),(R (R Z5670 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1919 u102 102),(R Z7146 u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2847 127),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨Z694,(R (R Z5783 u36 36) u100 100),Z694,Z694⟩,⟨Z2104,(R (R Z7633 u92 92) u94 94),Z2104,Z2104⟩,(R u127 Z3153 127),(R (R Z4948 u76 76) u86 86)⟩,⟨⟨(R Z969 u81 81),(R (R Z6047 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2351,Z3327,Z5125⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2665,Z3763⟩,⟨⟨(R Z400 u88 88),(R Z5719 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1938,(R (R Z7401 u24 24) u88 88),Z1938,Z1938⟩,Z2899,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z5803 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z2140 44),(R Z7695 u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u122 Z3209 122),(R (R (R Z4992 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6163 u74 74),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2370,Z3418,(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5415 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6974 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2731 113),Z3832⟩,⟨⟨(R Z483 u26 26),Z5751,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2010,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2010,Z2010⟩,(R u122 (R u90 Z2995 90) 122),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),Z5825,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2238 u108 108),(R u127 Z3249 127),(R (R (R Z5017 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6388 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3553,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5274 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1404,Z6604,Z1404,Z1404⟩,(R u49 Z2514 49),Z3639⟩,⟨⟨(R Z295 u102 102),(R (R Z5615 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1812 u100 100),(R (R (R Z7088 u24 24) u74 74) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z648 79),(R (R Z5771 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2052 u36 36),(R (R Z7533 u24 24) u88 88),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3080,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨Z940,(R Z5959 u74 74),Z940,Z940⟩,Z2328,(R u127 Z3292 127),(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5348 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1504,(R (R Z6765 u24 24) u88 88),Z1504,Z1504⟩,(R u49 Z2610 49),Z3704⟩,⟨⟨(R u79 Z344 79),Z5703,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1926,(R (R (R Z7309 u24 24) u88 88) u94 94),Z1926,Z1926⟩,Z2855,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨Z706,(R (R Z5787 u36 36) u100 100),Z706,Z706⟩,⟨Z2109,(R Z7644 u92 92),Z2109,Z2109⟩,(R u127 Z3164 127),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨Z980,Z6096,Z980,Z980⟩,Z2357,Z3357,Z5137⟩⟩,⟨⟨⟨Z162,(R (R (R Z5379 u36 36) u86 86) u100 100),Z162,Z162⟩,⟨(R Z1628 u24 24),(R (R Z6932 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2680,Z3794⟩,⟨⟨(R Z404 u88 88),(R Z5723 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1942,(R (R Z7409 u24 24) u88 88),Z1942,Z1942⟩,(R Z2908 u88 88),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z5807 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 Z2151 44),(R Z7728 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3217,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩,⟨⟨Z1084,(R (R (R Z6350 u24 24) u88 88) u89 89),Z1084,Z1084⟩,Z2380,Z3458,(R Z5157 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1712,(R Z6980 u92 92),Z1712,Z1712⟩,(R u113 Z2739 113),Z3868⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2024,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2024,Z2024⟩,(R u122 (R u90 Z3004 90) 122),Z4883⟩,⟨⟨(R u15 Z764 15),Z5830,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 Z2245 44),(R u127 Z3254 127),(R (R Z5021 u76 76) u102 102)⟩,⟨⟨Z1181,(R (R Z6394 u24 24) u88 88),Z1181,Z1181⟩,(R u127 (R u79 Z2443 79) 127),Z3585,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5284 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1414,Z6639,Z1414,Z1414⟩,(R u113 Z2531 113),Z3645⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5639,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1817,(R (R (R Z7107 u74 74) u92 92) u94 94),Z1817,Z1817⟩,(R u63 Z2814 63),Z4168⟩,⟨⟨(R u79 Z659 79),(R (R Z5775 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2076,(R (R Z7543 u24 24) u88 88),Z2076,Z2076⟩,(R u122 Z3108 122),(R Z4933 u76 76)⟩,⟨⟨Z950,(R Z5987 u94 94),Z950,Z950⟩,Z2342,(R u127 Z3296 127),(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5354 u86 86) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1514,(R (R Z6799 u24 24) u88 88),Z1514,Z1514⟩,(R u113 Z2624 113),Z3735⟩,⟨⟨(R Z377 u24 24),(R (R Z5710 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1930,(R (R Z7317 u24 24) u88 88),Z1930,Z1930⟩,(R Z2882 u24 24),(R Z4600 u102 102)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5791 u102 102),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2121,(R Z7649 u92 92),Z2121,Z2121⟩,Z3197,(R (R Z4982 u76 76) u102 102)⟩,⟨⟨Z1006,(R (R Z6119 u74 74) u89 89),Z1006,Z1006⟩,Z2361,Z3393,Z5145⟩⟩,⟨⟨⟨Z173,(R (R Z5386 u86 86) u102 102),Z173,Z173⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z6950 u24 24) u88 88),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R Z2695 u114 114),Z3813⟩,⟨⟨(R u1 Z415 1),Z5732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1950,(R (R (R Z7491 u24 24) u88 88) u89 89),Z1950,Z1950⟩,Z2912,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z5812 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u122 Z2170 122),Z7755,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u63 Z3234 63),(R Z5009 u76 76)⟩,⟨⟨(R Z1100 u24 24),(R (R Z6363 u24 24) u88 88),(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2387,Z3505,(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5470 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1736 u36 36),Z6993,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2750,Z3877⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2029,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2029,Z2029⟩,(R u63 Z3024 63),Z4901⟩,⟨⟨(R u15 Z768 15),Z5840,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u44 Z2252 44),(R u127 Z3263 127),(R (R Z5026 u76 76) u102 102)⟩,⟨⟨Z1341,(R Z6487 u92 92),Z1341,Z1341⟩,(R u44 Z2465 44),Z3594,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5266,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6544,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R Z2501 u108 108),Z3618⟩,⟨⟨Z262,Z5601,Z262,Z262⟩,⟨(R (R Z1763 u102 102) u114 114),Z7012,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2769,Z3882⟩,⟨⟨(R u44 Z585 44),(R (R Z5764 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z2038,(R (R Z7523 u24 24) u88 88),Z2038,Z2038⟩,(R u127 Z3056 127),(R Z4914 u76 76)⟩,⟨⟨(R u79 Z793 79),Z5858,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u44 (R Z2264 u36 36) 44),(R u63 Z3269 63),(R Z5039 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5308,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1493,Z6695,Z1493,Z1493⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3665⟩,⟨⟨(R u79 Z328 79),Z5662,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1894,(R Z7131 u74 74),Z1894,Z1894⟩,(R u127 Z2840 127),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z689,(R (R Z5780 u36 36) u100 100),Z689,Z689⟩,⟨(R Z2081 u100 100),(R (R Z7555 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3140 63),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100)⟩,⟨⟨(R Z965 u81 81),Z6015,(R Z965 u81 81),(R Z965 u81 81)⟩,Z2348,Z3318,(R (R (R Z5078 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5371 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6827 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨Z392,(R (R Z5715 u36 36) u100 100),Z392,Z392⟩,⟨Z1935,Z7395,Z1935,Z1935⟩,Z2888,Z4680⟩,⟨⟨(R u15 Z728 15),(R Z5799 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2136,(R Z7685 u92 92),Z2136,Z2136⟩,(R Z3202 u58 58),(R Z4989 u76 76)⟩,⟨⟨Z1063,(R Z6147 u74 74),Z1063,Z1063⟩,Z2366,Z3413,(R (R Z5150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5412 u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6957 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2706 49),Z3829⟩,⟨⟨Z472,Z5748,Z472,Z472⟩,⟨Z2006,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2006,Z2006⟩,(R u113 Z2952 113),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u79 Z755 79),Z5817,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2229,(R u63 Z3244 63),(R (R (R Z5014 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6372 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2400 u102 102),Z3538,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5270 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1401,Z6563,Z1401,Z1401⟩,(R Z2505 u108 108),Z3633⟩,⟨⟨Z272,(R (R (R Z5608 u36 36) u100 100) u102 102),Z272,Z272⟩,⟨(R Z1789 u36 36),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2781,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z645 79),(R (R Z5768 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2045,(R (R Z7528 u24 24) u88 88),Z2045,Z2045⟩,(R u127 Z3063 127),(R Z4920 u76 76)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5870,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,Z2319,(R u63 Z3273 63),(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5341 u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1497 u94 94),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2594,Z3697⟩,⟨⟨(R u79 Z340 79),(R (R Z5671 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1920 u102 102),(R Z7159 u74 74),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2849 127),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨Z695,(R (R Z5784 u36 36) u100 100),Z695,Z695⟩,⟨Z2105,(R (R Z7635 u92 92) u94 94),Z2105,Z2105⟩,(R u127 Z3154 127),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z970,Z6064,Z970,Z970⟩,Z2352,Z3351,Z5126⟩⟩,⟨⟨⟨Z139,(R (R (R Z5375 u36 36) u86 86) u100 100),Z139,Z139⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6889 u74 74) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2670 u36 36),Z3765⟩,⟨⟨Z401,(R Z5720 u102 102),Z401,Z401⟩,⟨Z1939,(R (R Z7403 u24 24) u88 88),Z1939,Z1939⟩,Z2902,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z739 15),(R Z5804 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2145,(R Z7703 u94 94),Z2145,Z2145⟩,Z3211,(R Z4998 u76 76)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z6238 u24 24) u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2375,Z3420,(R (R Z5154 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5417 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6975 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2732 113),Z3854⟩,⟨⟨(R Z484 u26 26),Z5752,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2015,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2015,Z2015⟩,(R u122 (R u90 Z2998 90) 122),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),Z5826,(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2240 u108 108),(R u127 Z3250 127),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3555,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5275 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1411,Z6615,Z1411,Z1411⟩,(R u49 Z2515 49),Z3641⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5616 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1813 u100 100),(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z656 79),(R (R Z5772 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2064,(R (R Z7537 u24 24) u88 88),Z2064,Z2064⟩,(R u44 Z3091 44),(R (R Z4928 u76 76) u102 102)⟩,⟨⟨Z941,(R (R Z5974 u24 24) u88 88),Z941,Z941⟩,Z2329,(R u127 Z3293 127),(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5350 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1508,Z6777,Z1508,Z1508⟩,(R u113 Z2621 113),Z3725⟩,⟨⟨(R u79 Z346 79),Z5707,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1927,(R (R Z7310 u24 24) u88 88),Z1927,Z1927⟩,Z2859,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z712,(R (R Z5788 u36 36) u100 100),Z712,Z712⟩,⟨Z2110,(R Z7645 u92 92),Z2110,Z2110⟩,(R u127 Z3165 127),(R Z4979 u76 76)⟩,⟨⟨Z990,(R Z6107 u74 74),Z990,Z990⟩,Z2358,Z3359,(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1629,(R (R (R Z6947 u24 24) u88 88) u92 92),Z1629,Z1629⟩,Z2682,Z3797⟩,⟨⟨(R Z405 u88 88),(R Z5724 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1943,(R Z7431 u92 92),Z1943,Z1943⟩,(R Z2909 u88 88),Z4760⟩,⟨⟨(R u79 Z744 79),(R Z5809 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2154,(R Z7730 u94 94),Z2154,Z2154⟩,(R u122 Z3220 122),(R (R Z5003 u76 76) u102 102)⟩,⟨⟨Z1085,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1085,Z1085⟩,Z2381,Z3464,(R Z5158 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5465 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1733 u36 36),(R Z6982 u94 94),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2743 113),Z3873⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2025,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2025,Z2025⟩,(R u122 (R u90 Z3007 90) 122),Z4891⟩,⟨⟨(R u15 Z765 15),Z5831,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u44 Z2246 44),(R u127 Z3257 127),(R (R Z5022 u76 76) u102 102)⟩,⟨⟨(R Z1256 u26 26),(R (R Z6395 u24 24) u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3586,(R (R Z5237 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1418 u26 26),Z6647,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2532 113),Z3647⟩,⟨⟨Z300,Z5648,Z300,Z300⟩,⟨Z1871,(R (R Z7108 u74 74) u92 92),Z1871,Z1871⟩,(R u63 Z2815 63),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),(R (R Z5776 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z7544 u24 24) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R (R Z3122 u92 92) u108 108),(R Z4935 u76 76)⟩,⟨⟨Z951,Z5991,Z951,Z951⟩,Z2343,(R u127 Z3297 127),(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5356 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1515,(R (R Z6803 u24 24) u88 88),Z1515,Z1515⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨(R Z378 u24 24),(R (R Z5711 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1931,(R (R Z7318 u24 24) u88 88),Z1931,Z1931⟩,(R Z2883 u24 24),Z4652⟩,⟨⟨(R Z721 u94 94),(R Z5795 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2130,(R Z7650 u92 92),Z2130,Z2130⟩,(R Z3198 u58 58),(R Z4984 u76 76)⟩,⟨⟨(R u82 Z1012 82),(R Z6131 u74 74),(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2362,Z3395,Z5146⟩⟩,⟨⟨⟨Z179,(R (R Z5388 u86 86) u102 102),Z179,Z179⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z6951 u24 24) u88 88),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,(R (R Z2696 u100 100) u114 114),Z3817⟩,⟨⟨(R u1 Z426 1),Z5734,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1977,(R (R (R Z7494 u24 24) u88 88) u89 89),Z1977,Z1977⟩,(R u49 Z2932 49),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z5813 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u122 Z2179 122),Z7757,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u63 Z3235 63),(R Z5010 u76 76)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z6364 u24 24) u88 88),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,Z2390,Z3527,Z5166⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5471 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1737,Z6997,Z1737,Z1737⟩,Z2753,Z3878⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2030,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2030,Z2030⟩,(R u127 Z3045 127),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u79 Z786 79),Z5847,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u44 Z2254 44),(R u63 Z3265 63),(R (R Z5027 u76 76) u102 102)⟩,⟨⟨Z1343,(R Z6495 u94 94),Z1343,Z1343⟩,Z2478,Z3613,(R (R Z5258 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18678 ok18678)
