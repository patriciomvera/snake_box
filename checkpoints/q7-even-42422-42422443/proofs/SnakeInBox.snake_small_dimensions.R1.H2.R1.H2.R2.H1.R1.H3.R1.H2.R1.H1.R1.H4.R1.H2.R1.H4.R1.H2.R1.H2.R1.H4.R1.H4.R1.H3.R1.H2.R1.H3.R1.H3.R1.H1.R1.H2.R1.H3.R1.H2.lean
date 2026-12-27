import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 7969840210036866383914) (lf 57349)) (node (lf 32439284441139) (lf 1116998268757737496) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 9298122889031309770816) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723048) (lf 1062970471157170268) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 3457393) (lf 129754989428796) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 117659958689846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 1117012562409111636) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621122665) (lf 14093533192) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981044251920580612) (lf 1135007172595253302) (lf 129756465823826) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 136355548954736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 122604942589964) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 882782499758440460) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 9150449830861283524624) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 1008905279020630068) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642341) (lf 12617244732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 8117459186528457113620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8707809052178392956970) (lf 1335443)) (node (lf 8929061900174174208146) (lf 113255335444504) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 981894675970031688) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 945837291111350280) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159850864772) (lf 3219847) (lf 8707755023276515573828) (lf 112159850864772)) (node (lf 9224227824150619963546) (lf 113262583201856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104575551798932480008470554) (lf 14965792806) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 1098999263142838280) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 119857706909780) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 7379562416274619760686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942181) (lf 972882532805312532) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 7969939272735994298380) (lf 2105567) (lf 2105567))) (node (node (lf 1324087980348203014) (lf 8855446040869469945872) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12249124504285601153036) (lf 9150449851752004452406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 9002983966861419020308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 107762072780933) (lf 3277145) (lf 9002893911361545863218) (lf 107762072780933)) (node (lf 103915996995733) (lf 1135030259721961496) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164759) (lf 9298276015816687157320) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187076642734132) (lf 1062942977795899400) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7600842263877932630150) (lf 900799095143686160) (lf 8117540277710028996676) (lf 7600842263877932630150)) (node (lf 105565801365684) (lf 113263388508236) (lf 105565801365684) (lf 105565801365684)) (node (lf 53332555817037) (lf 107764957872136) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 846753699786440716) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1008885487810838544) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 819754093865517108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 122610042732582) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 882786895388786708) (lf 8658067521) (lf 8658067521))) (node (node (lf 1053944578863022218) (lf 15033171992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854107422429315212) (lf 9150449853951027707962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 990902981514461258) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 12616957990) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143287027277830) (lf 3195235) (lf 107764756545596) (lf 9740205143287027277830)) (node (lf 16577388723) (lf 102266661453876) (lf 16577388723) (lf 16577388723)) (node (lf 48934106505241) (lf 981897974504915022) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147447) (lf 1062952873400696840) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 13690830915) (lf 8117513257211776352326) (lf 5570256915)) (node (lf 11806492703664705601568) (lf 15033172052) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103322218701) (lf 1004406080392364044) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067245757) (lf 7231925394598193938444) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 6715425569931664982032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490503876) (lf 9298023803242437673012) (lf 13490503876) (lf 13490503876)) (node (lf 15906676933) (lf 882810542271004722) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 9002812830075578630164) (lf 3162371) (lf 3162371))) (node (node (lf 11142328850567594852366) (lf 1008905279020367896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 8855355995265201438784) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 1826920) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 14764703782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3490121) (lf 107763548586026) (lf 155659)) (node (lf 11289920815357227335731) (lf 109956800512024) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541484) (lf 765688905285599240) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 3178869) (lf 9002956967253887303740) (lf 1155085)) (node (lf 103916399648923) (lf 136351656640566) (lf 103916399648923) (lf 103916399648923)) (node (lf 123159866687688) (lf 1117024657037197396) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710259515480) (lf 15838576648) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10182981059645284720644) (lf 981886984287633466) (lf 129756868477016) (lf 10182981059645284720644)) (node (lf 97926681115943859833552900) (lf 6862999539014284247086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450695200) (lf 1099000914021089292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 7969885229540465754124) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 9298059812248247402512) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8855401024664405458996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757368004680) (lf 1004423675799896124) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178773) (lf 118757188632596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 9003001993354556440618) (lf 1409359877)) (node (lf 33538661834773) (lf 117653516222488) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 1135017065582329928) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1098959680723648520) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 3441021) (lf 8707773037675025088580) (lf 3154255887)) (node (lf 4362575931) (lf 123158187999296) (lf 4362575931) (lf 4362575931)) (node (lf 138003542139091) (lf 1826879) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 666609713215078412) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429905047) (lf 1135024764781297750) (lf 9003002018643323879512) (lf 14429905047)) (node (lf 118211393167559) (lf 9298059828740921819182) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 9002956940865608237068) (lf 2056415) (lf 2056415))) (node (node (lf 1400875) (lf 9298275985030361579536) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 981884780365381686) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1098986074036666436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 1098959680724336660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 11946229810) (lf 4764803079)) (node (lf 16443220149) (lf 98967723868206) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571222) (lf 981896874993287244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 972875381952888840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 1335320) (lf 8707854102468317904964) (lf 1224996691971784712)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 1826824) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558109) (lf 1062926485121449996) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 7084387492795500675124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 860290894329774122) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1098959680723795988) (lf 8657969249) (lf 8657969249))) (node (node (lf 892971) (lf 810743593928343576) (lf 892971) (lf 892971)) (node (lf 131405532717255) (lf 9150593969139103825978) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 14094426194) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522863) (lf 13153894438) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 882808888037507132) (lf 2885787659)) (node (lf 1499317) (lf 113261777895476) (lf 1499317) (lf 1499317)) (node (lf 53332287332377) (lf 8855419053356566134862) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130803) (lf 13153894408) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 15033720928) (lf 9003002008747719229510) (lf 12013707411)) (node (lf 17248559293) (lf 119861129461846) (lf 17248559293) (lf 17248559293)) (node (lf 1135030266232520908) (lf 1004413776973873164) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719085) (lf 8707664920497642422284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 7896017190651223769104) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 7896107282434980642868) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449944167) (lf 11946156082) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 846758100785922068) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 100061195714584) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 8043708263219759530048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 15839518828) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 1098993765584617510) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8707755008982864412714) (lf 1138821)) (node (lf 102816485367955) (lf 1117002666804314136) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 9298276011418640646208) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 9395339272) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 3342709) (lf 9002983988851651575868) (lf 9887797105876965343236)) (node (lf 138001394393243) (lf 113262180548666) (lf 138001394393243) (lf 138001394393243)) (node (lf 136354476007624) (lf 8855446079352376918102) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554777) (lf 1062964968028782600) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966046916740) (lf 105564055699520) (lf 134155183489116) (lf 98966046916740)) (node (lf 918844288368394372) (lf 7600869301964008489006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345441441) (lf 1004400583371014164) (lf 141302345441441) (lf 141302345441441)) (node (lf 1007735) (lf 8117477196528920117260) (lf 1007735) (lf 1007735))) (node (node (lf 123158188531856) (lf 963849490866536464) (lf 123158188531856) (lf 123158188531856)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 134150351650836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3359063) (lf 7969840214434912895026) (lf 106501)) (node (lf 4094074901) (lf 136347495596056) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748167) (lf 9150548940839411433544) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 129749620146184) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 3408255) (lf 13154189380) (lf 9731956875)) (node (lf 8389107771) (lf 112163608428616) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 105012755791880) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 81373255860236) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 1117024659922944112) (lf 1098999263142936668) (lf 48929945329673)) (node (lf 118210990497927) (lf 963865983540953134) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 122607492284454) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 9002983962463372509196) (lf 2023615) (lf 2023615))) (node (node (lf 58827831894059) (lf 12482723864) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306960629957) (lf 8265105215404137693238) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 14966898758) (lf 7584194661) (lf 7584194661)) (node (lf 3211559) (lf 11408850982) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 1098976173398310920) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170764) (lf 12080930868) (lf 9003074065242245660740) (lf 87970662170764)) (node (lf 516143) (lf 13825114190) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 134153237331976) (lf 68725718556749) (lf 68725718556749)) (node (lf 68726792364093) (lf 7305676342096147333132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 981886983751221386) (lf 9664364560) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57730333745221) (lf 7379562419573154644020) (lf 57730333745221) (lf 57730333745221)) (node (lf 860261) (lf 11409285162) (lf 860261) (lf 860261)) (node (lf 17249050865) (lf 8707628896098669903892) (lf 17249050865) (lf 17249050865))) (node (node (lf 892989) (lf 1080959575597105176) (lf 892989) (lf 892989)) (node (lf 999912930287337614) (lf 900825484228100160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063399366860) (lf 14496292952) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3326259) (lf 1098986069003108390) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033385995) (lf 3309929) (lf 7969885255928744820796) (lf 5033385995)) (node (lf 1581237) (lf 123157382692916) (lf 1581237) (lf 1581237)) (node (lf 66526963769417) (lf 9298276019115222040654) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 107759119400968) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 16912769148) (lf 120959835799626) (lf 12013756563)) (node (lf 581699) (lf 138552827412566) (lf 581699) (lf 581699)) (node (lf 794719) (lf 14966423564) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 8117414146134136815628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564827) (lf 819734302656217104) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 918833285667848244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 1004423675128807474) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))) (node (node (lf 1974447) (lf 900825483422728216) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 963875879145603136) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 1004421478253002834) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 1062970465587003430) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 120957688315946) (lf 1204359)) (node (lf 133603213598867) (lf 1008918473160097816) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972254741) (lf 9150503904843137646664) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 3449251) (lf 1098981670956892220) (lf 918813498284261508)) (node (lf 138001260044443) (lf 136351925076026) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626206978123) (lf 9150593986731289870426) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018101) (lf 1062968266563715080) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 918844286085726280) (lf 8117540285406610391122) (lf 1677910035)) (node (lf 1630279) (lf 8855247898978539700270) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 12819005460) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 120955675049996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 160535408967684) (lf 1134986279256752144) (lf 160535408967684) (lf 160535408967684)) (node (lf 59929625468997) (lf 7379562420672666271798) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846266603) (lf 1004418178778546244) (lf 16846266603) (lf 16846266603)) (node (lf 3522841) (lf 9002956945263654748180) (lf 3522841) (lf 3522841)))) (node (node (node (lf 565253) (lf 3490135) (lf 9002857882564526833714) (lf 565253)) (node (lf 11363716799950764785684) (lf 1117010363385823256) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 9150593976835685220424) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389300) (lf 11408850952) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706443) (lf 1335363) (lf 8117513256112264724548) (lf 13892706443)) (node (lf 8389107765) (lf 123158724870216) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 105014769303560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 666609717644263436) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330573015638421454868) (lf 810727101253746704) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8486466157489772093634) (lf 9150593962542034059310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 122609103093798) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 1062926485121990668) (lf 2105473) (lf 2105473))) (node (node (lf 129205167022219) (lf 13825064984) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472097464516) (lf 7379562422871689527354) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623630630988) (lf 14966931530) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391789) (lf 1062947375842476070) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 9003001997752602951730) (lf 40133852274697)) (node (lf 11437260579116744491030) (lf 131953073193006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348809) (lf 9150593979034708475980) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 12616957960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 12885450816) (lf 13288407110) (lf 3422724115)) (node (lf 1564847) (lf 131955220676686) (lf 1564847) (lf 1564847)) (node (lf 12839492372788973043788) (lf 860280996711710732) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 114852675792889672121417788) (lf 765688909446594572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 131951059927056) (lf 778273) (lf 778273)) (node (lf 12101532535098123534404) (lf 7896071253637961613364) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852564549) (lf 105014769811498) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 97866467393556) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433647) (lf 918833285130780696) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9298059838636526469184) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 14967079004) (lf 7584211023) (lf 7584211023)) (node (lf 3473719) (lf 1098987168514752550) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 115461338054716) (lf 11476770955)) (node (lf 136352328237236) (lf 105565330604086) (lf 136352328237236) (lf 136352328237236)) (node (lf 103972048137830297584173128) (lf 1117010363385823316) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577650871) (lf 972886377069330440) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1008905283517022260) (lf 1062960569982451786) (lf 1220629)) (node (lf 1630403) (lf 138553095848026) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1004421473555382284) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 107761535320076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 7379562399781945344016) (lf 1564815) (lf 1564815)) (node (lf 129206509478091) (lf 9298077846437966217268) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 882786897804951572) (lf 3293449) (lf 3293449))) (node (node (lf 1974465) (lf 963875879145439256) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 1116998268757901376) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293509) (lf 6936777505910978658346) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8117414162626811232298) (lf 155653)) (node (lf 30240126951443) (lf 1135012667535654936) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369429) (lf 8265123235300205346880) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200706664) (lf 1062972122370768988) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 3482023) (lf 134153036005436) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 119858981978166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 1080987063388209236) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 14496235528) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645284720658) (lf 864793393975787578) (lf 134154512400466) (lf 10182981059645284720658)) (node (lf 97926090784102505085681668) (lf 138554572243056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695256) (lf 1062954524816015372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872513899808129212) (lf 8707745985290935238668) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 7600959357463881646096) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 1080962874132299828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 14966816828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 9002902902068126203924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 8117540263416377835562) (lf 7158066364012550996100)) (node (lf 8929061901273685835922) (lf 1008919572671741976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1008916274136907848) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 990873288056143880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 3375485) (lf 9002902928456405270596) (lf 1171471)) (node (lf 9224227823600260169882) (lf 12885590080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 105014769737770) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 129749620686856) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 123156241842260) (lf 1098993765584797778) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 864786791604420654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 990896931314827284) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 8117513225325939146764) (lf 2105535) (lf 2105535))) (node (node (lf 1324114369164197927) (lf 9150593946049359642640) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12249124504285601103884) (lf 9298023804341949300790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 990873288862040084) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3293529) (lf 9002902918560800620594) (lf 1105927)) (node (lf 134702859460787) (lf 1117024657037197336) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116066455) (lf 927853679062138956) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 882803388063301640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 972885278631592004) (lf 1187857)) (node (lf 1135012671898730676) (lf 13690896460) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 68725987057755) (lf 111063492804616) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 882782497342275596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644171) (lf 1116971880478343184) (lf 3959644171) (lf 3959644171)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 122610311200806) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 9932423188) (lf 8658034801) (lf 8658034801))) (node (node (lf 8633913991695749628042) (lf 16107044888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097415308) (lf 900822185693216826) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 1004423676739420234) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440943) (lf 1062952873400696870) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 7748515319844572790844) (lf 9740205143287027277828)) (node (lf 16577388695) (lf 105565196386356) (lf 16577388695) (lf 16577388695)) (node (lf 66526426882073) (lf 1008919572671791182) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986896983) (lf 1098981670956531720) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570453523) (lf 13825761358) (lf 972886378143219782) (lf 5570453523)) (node (lf 11806492703664705601568) (lf 16107044948) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135030266232520908) (lf 882810539720867852) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067180253) (lf 97865930522636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 7084360451406527102992) (lf 1319067) (lf 1319067)) (node (lf 14497161414) (lf 7527172400960118521908) (lf 14497161414) (lf 14497161414)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 7231970434992514236436) (lf 3187075) (lf 3187075))) (node (node (lf 11142328850567594819598) (lf 1080962874132037656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 9150503900445091135552) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194343) (lf 15838576703) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 852006) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3539273) (lf 8707746001783609655338) (lf 548875)) (node (lf 11289920813158069854226) (lf 963880277192015896) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327135158341) (lf 9298167925027583557696) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 801717702841434120) (lf 1990771) (lf 1990771))) (node (node (lf 1140957195) (lf 3195253) (lf 8117540273311982485564) (lf 1140957195)) (node (lf 138001394393267) (lf 105565599039546) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354476007638) (lf 1135039055815114836) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872496543863466164312) (lf 16375513096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 98966046916740) (lf 1008908582051905594) (lf 134154915053656) (lf 98966046916740)) (node (lf 125907840344261) (lf 7084360467899201519662) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450662432) (lf 122605478920212) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 891789699013197836) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 918813494458548240) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 9298122882434240004148) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044872) (lf 105015977771068) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195157) (lf 120956211920916) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73733) (lf 3277139) (lf 1062942977796407338) (lf 73733)) (node (lf 3557187605) (lf 119852807913496) (lf 3557187605) (lf 3557187605)) (node (lf 103366625961301253300994070) (lf 8043744296414825070664) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867123) (lf 103358119854088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 3473789) (lf 115461874925636) (lf 5301739535)) (node (lf 68723839311931) (lf 131954281152576) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 1564767) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 6567707499954620760076) (lf 8255332411) (lf 8255332411))) (node (node (lf 963870385950048390) (lf 1135026963804553306) (lf 1062968266563846232) (lf 963870385950048390)) (node (lf 127007486189767) (lf 918829987132964910) (lf 127007486189767) (lf 127007486189767)) (node (lf 13060808272824844976194) (lf 1098983322371915796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056383) (lf 8117540246923703418892) (lf 2056383) (lf 2056383))) (node (node (lf 3959808043) (lf 11677319192) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629963) (lf 1008906378532257846) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 9003074038853966594068) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 129754318340146) (lf 4764852231)) (node (lf 16443154581) (lf 105564793733166) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061472918) (lf 1008918473160163404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028021) (lf 990889780730806280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971768328) (lf 131952334995480) (lf 9003002007648207601732) (lf 1224996691971768328)) (node (lf 532543) (lf 131955086458956) (lf 532543) (lf 532543)) (node (lf 53332555767885) (lf 122610042732552) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727329366109) (lf 1098955282677284876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745223) (lf 7379535397975390371892) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 6936741465019331723284) (lf 8657969217) (lf 8657969217))) (node (node (lf 4093992973) (lf 864786790262095896) (lf 4093992973) (lf 4093992973)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 14093639762) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3162419) (lf 945863679390810150) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 8707746011679214305340) (lf 5033271307)) (node (lf 1581239) (lf 12080283700) (lf 1581239) (lf 1581239)) (node (lf 66526426865737) (lf 8855446074954330406990) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 945863679390810120) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 15033172035) (lf 1062958370959196230) (lf 14161191059)) (node (lf 1581217) (lf 123159664394326) (lf 1581217) (lf 1581217)) (node (lf 138553297944780) (lf 9395757068) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304224719069) (lf 7231970430594467725324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 8264952072126085890064) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 8265042163909842763828) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986815079) (lf 1004418177570586674) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 8707709960891962720276) (lf 3293443) (lf 3293443))) (node (node (lf 1071961176664260750) (lf 864793387331960856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 8265069192104676802624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 16376127604) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 990910671452045350) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 111062083518506) (lf 1204357)) (node (lf 133603213615283) (lf 1135017065582231576) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672078421) (lf 918844280784126024) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 972854491231649800) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787531) (lf 3252619) (lf 8707854098070271393852) (lf 112709673787531)) (node (lf 102816351084699) (lf 12482936890) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 1098993765584617480) (lf 16712130805) (lf 16712130805))) (node (node (lf 98966046916740) (lf 1008911880586788928) (lf 15838576744) (lf 98966046916740)) (node (lf 8412634141899923931268) (lf 810743596075876398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942040) (lf 1004406080929234964) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007727) (lf 8707773006888699510796) (lf 1007727) (lf 1007727))) (node (node (lf 1400995) (lf 981863889644453904) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 9298167918430513791028) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 7969939277134040809492) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 8117414167024857743410) (lf 4630618117)) (node (lf 7852236853) (lf 138546787287064) (lf 7852236853) (lf 7852236853)) (node (lf 135804250415315) (lf 8265123239698251857992) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 846770192460890120) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 3441023) (lf 129755526299716) (lf 9731956871)) (node (lf 4362575925) (lf 113263120072776) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029675210) (lf 122604941836296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 7748299120674179547148) (lf 16980599019) (lf 16980599019))) (node (node (lf 48930482233353) (lf 1135039058432458864) (lf 9003074078436385194076) (lf 48930482233353)) (node (lf 127007083520135) (lf 1080959575597416494) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876131) (lf 122608163455014) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 990868890815528972) (lf 1958111) (lf 1958111))) (node (node (lf 102816082649227) (lf 12885426200) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793800333) (lf 8855446061760190873654) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 1099000917913403462) (lf 8389533805) (lf 8389533805)) (node (lf 3309863) (lf 1062942977795899430) (lf 3309863) (lf 3309863)))) (node (node (node (lf 108861718642823) (lf 3408225) (lf 972875383026942002) (lf 108861718642823)) (node (lf 30239992635415) (lf 11677630510) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 9298122895628379537484) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513076) (lf 882808885621522440) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 12215148598) (lf 115462009143366) (lf 1204243)) (node (lf 1581247) (lf 117661569302606) (lf 1581247) (lf 1581247)) (node (lf 105181121531399715726983244) (lf 860268902083624972) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658419804) (lf 93467883945996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 117657408552976) (lf 270363) (lf 270363)) (node (lf 48933166948361) (lf 7527136372163099492404) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 14966669354) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 6936777493816350752788) (lf 17249050849) (lf 17249050849))) (node (node (lf 892941) (lf 1116988373152940056) (lf 892941) (lf 892941)) (node (lf 1071978770998050958) (lf 8265042170506912530496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 14967046232) (lf 1957999) (lf 1957999)) (node (lf 3424565) (lf 13288128550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033517067) (lf 3342697) (lf 891816087292264508) (lf 5033517067)) (node (lf 16711688373) (lf 131953475846196) (lf 16711688373) (lf 16711688373)) (node (lf 53332287234073) (lf 981902372551442516) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880247) (lf 1062957271447273480) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 810743594935025710) (lf 13556842570) (lf 14161240211)) (node (lf 614467) (lf 123159932829786) (lf 614467) (lf 614467)) (node (lf 778331) (lf 945860934504169484) (lf 778331) (lf 778331)) (node (lf 141304224522429) (lf 846753702739410956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 8264961079325340647440) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 8043699249423435006004) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986798631) (lf 1062954527366152242) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 7748515297854340235284) (lf 3178761) (lf 3178761))) (node (node (lf 12953444497) (lf 918839882200645656) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 981890277923520576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 990907379560972370) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 1098999263142838310) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 11409358890) (lf 1335431)) (node (lf 6863008549520194945170) (lf 1080976068271767576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610133) (lf 9298077857433082495048) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 801722100888010760) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 3506553) (lf 9003074060844199149628) (lf 918813498284261508)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 9150666047623862812768) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114393) (lf 1098997064119549960) (lf 16712114393) (lf 16712114393))) (node (node (lf 3691192343) (lf 109962102210632) (lf 972892975212986450) (lf 3691192343)) (node (lf 47834058006599) (lf 9297969756748374245422) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909216) (lf 9932890132) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105595) (lf 9396092940) (lf 2105595) (lf 2105595))) (node (node (lf 30239724199943) (lf 8265105194513416765456) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458639373) (lf 7527136373262611120182) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 972885284470063172) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 8117540251321749930004) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 107764085456946) (lf 10000375941)) (node (lf 12685058227) (lf 1008926169741606936) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415255) (lf 9298167929425630068808) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582258228) (lf 972870983906312200) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11745222791) (lf 10939924496) (lf 945863680867319876) (lf 11745222791)) (node (lf 139101174472891) (lf 131954818023496) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956382669815962) (lf 122606955347976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 9002677717688710758412) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573011789929414664) (lf 864770297587499024) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 1564710) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 1098955282677825548) (lf 8658067577) (lf 8658067577))) (node (node (lf 837765199679471754) (lf 688152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 864793388674187322) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 945866985240674378) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440941) (lf 1098976173398310950) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 1062947375842918450) (lf 9739988966106397196292)) (node (lf 11437512784544503578646) (lf 136351119769646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 9298167931624653324364) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 972880879511109640) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570207763) (lf 13423108168) (lf 129755660517446) (lf 5570207763)) (node (lf 1581121) (lf 138552290541646) (lf 1581121) (lf 1581121)) (node (lf 123709890977997) (lf 860285394758287372) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792886373586534460) (lf 8707628891700623392780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 12101460469257547055112) (lf 8043645206227906461748) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 958565) (lf 1062954526829281322) (lf 958565) (lf 958565)) (node (lf 17248952545) (lf 7969795161945964691476) (lf 17248952545) (lf 17248952545))) (node (node (lf 25841409253391) (lf 927840484519739416) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 7600977398250670227520) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 852031) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 13556596774) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 118759872987196) (lf 13624254603)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1135024762163740756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9150697582724241866934) (lf 1062958370958917640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29138736029715) (lf 1135006073083625524) (lf 118761349382226) (lf 29138736029715)) (node (lf 1663171) (lf 131956428636256) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 990896930777956364) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 7748515293456293724172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826959) (lf 864770298930003984) (lf 1826959) (lf 1826959)) (node (lf 113813212455051) (lf 9298086853637220974644) (lf 113813212455051) (lf 113813212455051)) (node (lf 135255904018630) (lf 1004410481660166204) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326217) (lf 8707745989688981749780) (lf 3326217) (lf 3326217))) (node (node (lf 1974417) (lf 981890277923356696) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 1135012667535818816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 1004423677678944344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 7231970447087142141994) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 846770195413827626) (lf 155655)) (node (lf 32439284424723) (lf 918844280247222296) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 9150566950839874437184) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194349) (lf 134153237332072) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 3506545) (lf 8117513251714218213436) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 1117015860944044116) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926621024345) (lf 14764703752) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 83418980840614172431630340) (lf 927843788759089210) (lf 120960775323736) (lf 83418980840614172431630340)) (node (lf 97926681079912863791333380) (lf 138555109113976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 1062972117002059788) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9335178535360133824700) (lf 9002893890470824935436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 900799095949033488) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 1135006070466052148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044900) (lf 1004418178241675324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 111060607123476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3539279) (lf 8707836073776157229098) (lf 1089541)) (node (lf 1482805) (lf 1080977167783411736) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1080973869248577608) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 81370839941128) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 3391869) (lf 111063828348996) (lf 1140973579)) (node (lf 1548349) (lf 117660629778496) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 105015306608690) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 134148204068872) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 131952334995540) (lf 990910672257384536) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 990873288258060308) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 945832894541742092) (lf 2056439) (lf 2056439))) (node (node (lf 1324114368627269638) (lf 9150666003643397701648) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 121509793849541) (lf 7896125297933001785398) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250155) (lf 1062957277017636932) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 9003001981259928535060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 118759201898546) (lf 1006706695)) (node (lf 134702322573461) (lf 1135039055815114776) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 8265069198701746569292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641320629) (lf 909824986230177800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 1008885487811190800) (lf 9002983993249698086980) (lf 1224988445433233416)) (node (lf 138551351550138) (lf 117661435084876) (lf 138551351550138) (lf 138551351550138)) (node (lf 51133398294605) (lf 1564680) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 9395552268) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 95667175669776) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 8855256909476329340980) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 129757338239014) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 945837291111497748) (lf 8658034785) (lf 8658034785))) (node (node (lf 499755) (lf 16643981336) (lf 499755) (lf 499755)) (node (lf 12322920488879339945998) (lf 918836584202731578) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091597) (lf 1062960575552520266) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 1098981670956531750) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3260771) (lf 7969876248729490063420) (lf 1138699)) (node (lf 1107989974220161174) (lf 109963242962996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332425) (lf 1080977167783460942) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986896951) (lf 891820483057057800) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 1335380) (lf 8707836089169320017990) (lf 10134659219)) (node (lf 1441222253865320480) (lf 16643981396) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 123160135155916) (lf 1004410478438940684) (lf 123160135155916) (lf 123160135155916)) (node (lf 139105067180221) (lf 7969795157547918180364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 7379508356586416799760) (lf 1319063) (lf 1319063)) (node (lf 14497161412) (lf 7600959377255090946100) (lf 14497161412) (lf 14497161412)) (node (lf 134156258156740) (lf 1004413779524010034) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195139) (lf 103364025614356) (lf 3195139) (lf 3195139))) (node (node (lf 11745452175) (lf 1135006070465789976) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 9298077853035035983936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 15839256684) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 15838576678) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162443) (lf 108863060230186) (lf 9518817189505810874372)) (node (lf 11289920815357093109778) (lf 981894675969933336) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 46734814781461) (lf 9150666030031676768320) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255348851) (lf 846753699786227720) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140957189) (lf 3277173) (lf 972880880585080892) (lf 1140957189)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006221000) (lf 1135043453861691476) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259417176) (lf 972892974139195400) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10000416900) (lf 1080966176089964602) (lf 14764802140) (lf 10000416900)) (node (lf 112713432342661) (lf 7379508373079091216430) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 860280997248581652) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056879) (lf 8707754992490189996044) (lf 1056879) (lf 1056879))) (node (node (lf 15100813457) (lf 8043708236831480463376) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 8265123228703135580212) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282196226605860028488) (lf 1062954528037240892) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277077) (lf 9932963860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 7231970451485188653106) (lf 4630585349)) (node (lf 7852171315) (lf 123151745450008) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215151126) (lf 8265105225299742343240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306159701) (lf 107756703236104) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239499) (lf 3359103) (lf 118760409858116) (lf 3154239499)) (node (lf 4094124085) (lf 136352327729216) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 115461539487826) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266875) (lf 6936642381429482881036) (lf 8255266875) (lf 8255266875))) (node (node (lf 13745439023113) (lf 1080987066810892384) (lf 9003074076237361938520) (lf 13745439023113)) (node (lf 113812943986823) (lf 8265060175009817395246) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 1099000914557960212) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 972854492306014220) (lf 2023663) (lf 2023663))) (node (node (lf 7181033515) (lf 12080021528) (lf 7181033515) (lf 7181033515)) (node (lf 121509793849485) (lf 1116992771199762486) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930667) (lf 13289119814) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 846770192460890150) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 134152364916786) (lf 4765048839)) (node (lf 134702859460757) (lf 109962840309806) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1117004865827668044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 97863514603528) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 138549404860440) (lf 1062957271447568452) (lf 9731956877)) (node (lf 516155) (lf 136353133035596) (lf 516155) (lf 516155)) (node (lf 68725987057749) (lf 120959097602056) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 6936741460621285212172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 112159850332176) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 837768492375031860) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1004413778987139114) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 93468420816916) (lf 8657838145) (lf 8657838145))) (node (node (lf 7315218445) (lf 918829986595848216) (lf 7315218445) (lf 7315218445)) (node (lf 131405532717199) (lf 7527172407557188288576) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 14966997074) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3277107) (lf 972885277557686310) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033287691) (lf 3211625) (lf 9002893916859104002108) (lf 5033287691)) (node (lf 16711688375) (lf 117659824472116) (lf 16711688375) (lf 16711688375)) (node (lf 48933972287513) (lf 9150593980134220103758) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130775) (lf 972885277557686280) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 16107462768) (lf 9003074066341757288518) (lf 12013723795)) (node (lf 2105537) (lf 131955757547606) (lf 2105537) (lf 2105537)) (node (lf 138553499295948) (lf 12818939916) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304224719037) (lf 103363488743436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 8855247882485865283600) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 8855337974269622157364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274567) (lf 1004421476105519154) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163))) (node (node (lf 1581231) (lf 918836583665713176) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 9150512907644345892928) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 16375513183) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 1062968266563715110) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 115460130095146) (lf 1335429)) (node (lf 102816619585683) (lf 112155823800344) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 8265060189303468556360) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 76972793364488) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787525) (lf 3375481) (lf 9003002003250161090620) (lf 112709673787525)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130777) (lf 990910671452045320) (lf 16712130777) (lf 16712130777))) (node (node (lf 12080816260) (lf 1080969471201927232) (lf 16375513192) (lf 12080816260)) (node (lf 1026930679425286276) (lf 7896017207143898185774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764448) (lf 882810540257738772) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974959) (lf 115458116829196) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 1008885487811330064) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 9298239976024551850036) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 172037) (lf 3424599) (lf 846774593460338738) (lf 172037)) (node (lf 64325524299797) (lf 1008923970718318616) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 9298140907827865796680) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 882798990016725000) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892722831) (lf 3506559) (lf 134153572876356) (lf 13892722831)) (node (lf 68723839311925) (lf 13422461000) (lf 68723839311925) (lf 68723839311925)) (node (lf 8191345281055680184474) (lf 122605478772744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 7969660049559096819724) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330320810210796666888) (lf 1135043456478969976) (lf 1099008059235991656) (lf 10330320810210796666888)) (node (lf 127008023109831) (lf 1116988373153251374) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 122608700391462) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 8707854071681992327180) (lf 1958079) (lf 1958079))) (node (node (lf 129205167055019) (lf 13422362648) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 13557555274) (lf 7584194637) (lf 7584194637)) (node (lf 3326247) (lf 846774590507466790) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 8707836078174203740210) (lf 13745036271623)) (node (lf 65424633258023) (lf 119858445107246) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 8265123241897275113548) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863540) (lf 891816085010481160) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1543675923) (lf 12483584058) (lf 118760544075846) (lf 1543675923)) (node (lf 1564859) (lf 119860592590926) (lf 1564859) (lf 1564859)) (node (lf 12839366271999406669900) (lf 1004384090159480844) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 114852675792889672658419772) (lf 7969759128750899150860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 119856431841296) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 7600923348458071916596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 990896932791222314) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 7231925398996240449556) (lf 17249050817) (lf 17249050817))) (node (node (lf 7315365901) (lf 864790088797028376) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998018190) (lf 8855337980866691924032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211051) (lf 14765514844) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 990900775847247910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3178861) (lf 8707755018878469062716) (lf 9597722763)) (node (lf 2039989) (lf 136351522422836) (lf 2039989) (lf 2039989)) (node (lf 66526963769369) (lf 1008923970718318676) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 1098986069003108360) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 864790095440904244) (lf 129755928952906) (lf 14161436819)) (node (lf 680003) (lf 131956025983066) (lf 680003) (lf 680003)) (node (lf 778327) (lf 1004418175020449804) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 9002857861673805905932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 8855256889685120040976) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 8265060178308352278580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 1062972119552196658) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 7969876226739257507860) (lf 3211529) (lf 3211529))) (node (node (lf 16174817455) (lf 927847081589604376) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 1008911876090396736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 129749620686886) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 129753781469226) (lf 1204363)) (node (lf 8929061901273753084066) (lf 1117004865827602456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045637) (lf 927851480038883400) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 882786895388639240) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159850864778) (lf 3539321) (lf 108864805060676) (lf 112159850864778)) (node (lf 9224227824150620029098) (lf 109964048269376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 9298240000213807661152) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018073) (lf 120953259130888) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838675991) (lf 1008916278633300040) (lf 9002984000946279481426) (lf 5838675991)) (node (lf 47834057990151) (lf 819750795330633774) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 14966489108) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 129751768203276) (lf 2105591) (lf 2105591))) (node (node (lf 56628540203047) (lf 8855401004873196158992) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 864791189650931766) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1004421477313478724) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 972858890352525332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 882803390479368242) (lf 13221601413)) (node (lf 12148170901) (lf 1080987063388209176) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164807) (lf 9150666034429723279432) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 990885382684229640) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 8707809066472044118084) (lf 13892706439)) (node (lf 139100906021045) (lf 136352864600136) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 122607492284424) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 765688905285812236) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330573015638421454856) (lf 79170474541072) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8486430125394151096454) (lf 9298276001523035996206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 1826854) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 9003074034455920082956) (lf 8658067569) (lf 8658067569))) (node (node (lf 1053944579064422562) (lf 14362001432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062962225558880396) (lf 8265006138411358617658) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 1004418179181199434) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457325) (lf 882808885621522470) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 1098976173398753330) (lf 9740205138888510980100)) (node (lf 11437512784544503480342) (lf 138550143057966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348761) (lf 9150666036628746534988) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 990895278289027080) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 13423370312) (lf 134153707094086) (lf 3422740499)) (node (lf 1441187619047702560) (lf 14362001492) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 139103322218715) (lf 1004400582834143244) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 9002776796880513089548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 188431) (lf 138548129792016) (lf 188431) (lf 188431)) (node (lf 119310502125765) (lf 8265006135112823734324) (lf 119310502125765) (lf 119310502125765)) (node (lf 827461) (lf 1098983323848310826) (lf 827461) (lf 827461)) (node (lf 17248821441) (lf 801722104512135188) (lf 17248821441) (lf 17248821441))) (node (node (lf 61026049810471) (lf 98961684070424) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033483997203) (lf 918839882737614912) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449960495) (lf 1564776) (lf 7449960495) (lf 7449960495)) (node (lf 3359035) (lf 14093533222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476787339) (lf 3408241) (lf 120958896275516) (lf 11476787339)) (node (lf 32439015923739) (lf 112162400469046) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584173080) (lf 1008926169741606996) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2039929) (lf 13556596744) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074131) (lf 963870386754863158) (lf 120960372670546) (lf 46730922074131)) (node (lf 1728707) (lf 136354475212896) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 1004423672578670604) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 7969876222341210996748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 963869282075836468) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642343) (lf 1004413780195098684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 9002893894868871446548) (lf 3293453) (lf 3293453))) (node (node (lf 131954281660560) (lf 1008911876090232856) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 8265105220901695832128) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657386792662171752) (lf 1099000919121363032) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162439) (lf 7453331375972059414570) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 8707709972986590625834) (lf 548871)) (node (lf 63225878470707) (lf 927851479636181016) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 8855446067257749012544) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 666609712007053320) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 8707809062073997606972) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 131953610063926) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117015867454570696) (lf 1135030259721961556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259515496) (lf 851976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981059645083369476) (lf 102265520816186) (lf 14496366680) (lf 10182981059645083369476)) (node (lf 97926681115941660810297348) (lf 6715425586424339398702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537184) (lf 1098983321835044876) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872510601273245884) (lf 108861046964236) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346513) (lf 8265042144118633463824) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 8265105214304626065460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282160193960349040712) (lf 1004421476776607804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 115458653700116) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3162451) (lf 990885383489945642) (lf 872488965)) (node (lf 4094074931) (lf 1117005965339246616) (lf 4094074931) (lf 4094074931)) (node (lf 65426915254343) (lf 1117002666804412488) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 1062930883167813640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 3416479) (lf 8117477227315245695044) (lf 1140973575)) (node (lf 35738222026805) (lf 119859653066816) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439179) (lf 107764958093380) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1099008059235991560) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1080981569252753494) (lf 8707854113463434182744) (lf 14429642887)) (node (lf 98531217821735768159698950) (lf 9150449847353957941294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843843) (lf 105013293416468) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 8707809035685718540300) (lf 2056431) (lf 2056431))) (node (node (lf 1324114369164140550) (lf 9298239956233342550032) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1062972120760156228) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 1062930883168501780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 120958225186866) (lf 2617319431)) (node (lf 12685058197) (lf 1135043453861691416) (lf 12685058197) (lf 12685058197)) (node (lf 8191327264458147414166) (lf 963882476215369804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 11945787400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224996691971784716) (lf 1134996725959720976) (lf 990899677141106756) (lf 1224996691971784716)) (node (lf 138551351550132) (lf 119860458373196) (lf 138551351550132) (lf 138551351550132)) (node (lf 68725718605909) (lf 778248) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084829) (lf 972854491231862796) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 98965710602256) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 134155384815654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 1062930883167961108) (lf 8658034753) (lf 8658034753))) (node (node (lf 352269) (lf 16912449560) (lf 352269) (lf 352269)) (node (lf 12322920488879339913230) (lf 963872580610719802) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590605) (lf 1099000918181838922) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506479) (lf 891820483057057830) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 8117450201319434911804) (lf 1812045835)) (node (lf 12953510069) (lf 112162266251316) (lf 12953510069) (lf 12953510069)) (node (lf 66526963769429) (lf 1117005965339295822) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 909834881834975240) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 14631067738) (lf 8707854103567829532742) (lf 10403094675)) (node (lf 1581245) (lf 16912449620) (lf 1581245) (lf 1581245)) (node (lf 138553499295962) (lf 909832137485139980) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067049149) (lf 801717706465624076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 810727103401459728) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 900818887158333492) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 12819251250) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7969840197942238478356) (lf 3219847) (lf 3219847))) (node (node (lf 16040452267) (lf 864791188308672536) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 927847081992372288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 15838576735) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 16375513126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 891806191687614506) (lf 1106053)) (node (lf 102816619602099) (lf 1008916274136809496) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 9298239982621621616704) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 882782497342062600) (lf 7852679251) (lf 7852679251))) (node (node (lf 5167521805) (lf 3309941) (lf 8707836083671761879100) (lf 5167521805)) (node (lf 138001394393259) (lf 112162668904506) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117015867454570696) (lf 9150566962934502342742) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710125199448) (lf 990907372917112840) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12080816274) (lf 1135009371618508858) (lf 129757136912476) (lf 12080816274)) (node (lf 1026932878649893058) (lf 7527082325669036064814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890961569) (lf 860285395295158292) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056863) (lf 111060070252556) (lf 1056863) (lf 1056863))) (node (node (lf 15101075617) (lf 9150512881256066826256) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710789) (lf 9298140896832749518900) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 1099000917242314812) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 129752305074196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 103366038880306) (lf 1409392645)) (node (lf 64324987412501) (lf 131948912214040) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 8855401035659521736776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 311304) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 3383707) (lf 120959433146436) (lf 5301985295)) (node (lf 68723570860085) (lf 138551351017536) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 122610042732607) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 1117015863829921888) (lf 1062970465587101788) (lf 18143619751945)) (node (lf 127008023060679) (lf 8265069182209072152622) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 122606955348006) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 8707836057283482812428) (lf 2023647) (lf 2023647))) (node (node (lf 32438747488267) (lf 12214255640) (lf 32438747488267) (lf 32438747488267)) (node (lf 130305886871693) (lf 1135007169977679926) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194667) (lf 13288333382) (lf 7584194667) (lf 7584194667)) (node (lf 3162407) (lf 882798990016725030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8117513246216660074546) (lf 13355835527)) (node (lf 1098981675319574676) (lf 112161863598126) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 1135019264605585484) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1062947375842476040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715085) (lf 11678277678) (lf 1098986069003403332) (lf 10805715085)) (node (lf 516151) (lf 138552156323916) (lf 516151) (lf 516151)) (node (lf 68725987057741) (lf 129755190755336) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329235005) (lf 7231889365801174908940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 8264979113515059462196) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 12819185706) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 765693307493105684) (lf 17249050873) (lf 17249050873))) (node (node (lf 499725) (lf 95663149137944) (lf 499725) (lf 499725)) (node (lf 1071978770998051014) (lf 7600959383852160712768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135037413930598604) (lf 14497079384) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3309875) (lf 1062957271447273510) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885902347) (lf 3260777) (lf 108864268189756) (lf 2885902347)) (node (lf 2039991) (lf 119858847760436) (lf 2039991) (lf 2039991)) (node (lf 66526426865689) (lf 9150666037728258162766) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130743) (lf 990899676335603720) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 16644333688) (lf 118760812511306) (lf 14161207443)) (node (lf 565315) (lf 136353804124246) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 9396019212) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 7969840193544191967244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269903) (lf 9297969740255699828752) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 9298059832039456702516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274535) (lf 990896933328093234) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 1433745) (lf 1008908577555300376) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 9298086860234290741312) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 16376389748) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 1098997064119549990) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 118758665027626) (lf 1138823)) (node (lf 133603213631667) (lf 981896874993221656) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 8855355999663247949896) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 1062926485121237000) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174300680324) (lf 3424633) (lf 1062952873401057340) (lf 79174300680324)) (node (lf 138001260109979) (lf 131953878499386) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398278171) (lf 9150666042126304673878) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283609) (lf 118754235842568) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 134156257230956) (lf 1237015)) (node (lf 1026932878448541828) (lf 8264952088618760306734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9445746397716005191840) (lf 909832138022010900) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 909407) (lf 118756651761676) (lf 909407) (lf 909407))) (node (node (lf 827445) (lf 1116971880478834704) (lf 827445) (lf 827445)) (node (lf 59928551710733) (lf 837769591886659638) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 14966882372) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 945837292588253204) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 8707709977384637136946) (lf 4630683653)) (node (lf 7852171285) (lf 1080981565829988376) (lf 7852171285) (lf 7852171285)) (node (lf 135804250415303) (lf 8855446071655795523656) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389332) (lf 909820588183601160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 3539327) (lf 7969939303522319876164) (lf 11745222795)) (node (lf 8389140541) (lf 119860189937736) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029675162) (lf 14965587976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 8117234002149041668108) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 9663873040) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118211393151111) (lf 8855446057362144362542) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 122608834625574) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 9003001976861882023948) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 129204361715851) (lf 13690830872) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629901) (lf 9298239977124063477814) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 13556768842) (lf 8389501005) (lf 8389501005)) (node (lf 3375405) (lf 11945787430) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 9002983983354093436978) (lf 13745036271621)) (node (lf 65424633159703) (lf 123156980039726) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 8855446073854818779212) (lf 48934106603545) (lf 48934106603545)) (node (lf 1117027414004498612) (lf 909830483788398600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1812111379) (lf 12886237248) (lf 120959567364166) (lf 1812111379)) (node (lf 1564855) (lf 123159127523406) (lf 1564855) (lf 1564855)) (node (lf 12839492374438441861196) (lf 122604942049292) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658288700) (lf 8117333081340843999244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 123154966773776) (lf 270351) (lf 270351)) (node (lf 57730333745161) (lf 864790090139303988) (lf 57730333745161) (lf 57730333745161)) (node (lf 893029) (lf 1004423674591936554) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 7305712375291212873748) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351139265865924620) (lf 900818886352863256) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 14764728412) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 1062958370958917670) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3244397) (lf 111063291478076) (lf 10403029131)) (node (lf 2040001) (lf 138550545711156) (lf 2040001) (lf 2040001)) (node (lf 66526426767385) (lf 1080981565829988436) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781943) (lf 13288128520) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 963869287243235380) (lf 8707854105766852788298) (lf 7748434236364146507923)) (node (lf 1614019) (lf 136354072559706) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 972882532268441612) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 7453367388276404027404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 7084387473004291375120) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 8855355988668131672116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 8117450179329202356244) (lf 3260681) (lf 3260681))) (node (node (lf 1581201) (lf 105558753935384) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 1080969471202066496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186217) (lf 1062964973599031378) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260741) (lf 1099008059235991590) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 134151828045866) (lf 1335435)) (node (lf 8929043885775664726162) (lf 1135019264605519896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 963880277192114248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 9932275720) (lf 16577880243) (lf 16577880243))) (node (node (lf 112159649513604) (lf 3187075) (lf 7969885260326791331908) (lf 112159649513604)) (node (lf 9224227824150620029082) (lf 112163071557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 9298276037806919712880) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153058410315284696) (lf 1062970465587003400) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 990907373722501202) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 837765193840148526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 945860935041040404) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583))) (node (node (lf 56628540137479) (lf 9150548910053085855760) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468941) (lf 8265006136212335362102) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 990899682979577924) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 8707836061681529323540) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 8707746006181656166450) (lf 13221666949)) (node (lf 16443154611) (lf 1117015860944044056) (lf 16443154611) (lf 16443154611)) (node (lf 118211661586583) (lf 9298239987019668127816) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676543674628493180980) (lf 93465468026888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892968591) (lf 864770297789153296) (lf 9002956971651933814852) (lf 13892968591)) (node (lf 139101174472885) (lf 138551887888456) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555817045) (lf 122608163454984) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 801717702841647116) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573015638421438472) (lf 963849490866044944) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 122609640030246) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 801722100888158228) (lf 8658067553) (lf 8658067553))) (node (node (lf 1053937981793255562) (lf 14630469656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062970472097464460) (lf 8855301948771138011194) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 1004421477716131914) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359023) (lf 909830483788398630) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 7305793462074738245692) (lf 9740205143286557491204)) (node (lf 12282388631) (lf 100067638165556) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882121) (lf 963883575726997582) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 103361072824328) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 13691543628) (lf 7969939304621831503942) (lf 3422773267)) (node (lf 1441222253865320508) (lf 14630469716) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 139103053766861) (lf 860290892316508172) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245789) (lf 6936777489418304241676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778255) (lf 6641611572038928285712) (lf 778255) (lf 778255)) (node (lf 118760746303684) (lf 8855301945472603127860) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443613413) (lf 1004406082942500914) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 8707664924895688933396) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 61026049777679) (lf 963869282075574296) (lf 61026049777679) (lf 61026049777679)) (node (lf 63227623530515) (lf 8265060184905422045248) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449731119) (lf 852063) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 14496235558) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624270987) (lf 3441009) (lf 12617318460) (lf 13624270987)) (node (lf 67623924949035) (lf 12214501430) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709622509769) (lf 1080983764853276756) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440393833) (lf 1062960569982205960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 14093713490) (lf 46732801155093)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 105012756545548) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 8117450174931155845132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 8855301925681393827856) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 981883680853753908) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500755017) (lf 12819333180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 108861583835156) (lf 3375377) (lf 3375377))) (node (node (lf 1466419) (lf 1080969471201902616) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 9150548936441364922432) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723052) (lf 120959097700444) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 103365502009386) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p37723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d348d151c785f6471a8e8c62523a146be17d91aea2f70bbc8bd4283859a0a0a8dcc2fb2371464e1789192a2f300f48bc517185ee45c20f5c2d903d506ee0c981ba837f064c0df41bd832606f289bc2fb226d0c4e17b8312896713ec259430f85ee0c3a1c4c2fb07110e0e17d838287030bec1c0465b832a196a1e8c4ff07a10f3e27f83ce87ab13fc1ea426585ae09921f9c2fd07e50a8e16a82a2853b0b5414e429b85aa0a6a0e0c1930381086e0ca821a843f065410f43fb85fa0fea1fac2fd07e90cfe17c833e889b13f4226444b89fa112a224c4fd0891088e0ca8222843b065410e4221832a08820e1c19303850d0617c8340867b0be419e433985f20ce219dc2f906750e1617d8384870f0bec1c343f985fa0fe2222c4fd0889111e27e84468a2f13e428b44bb89f612ea25bc4fb096d12d627d84b4897313ec25c451589f21452289c4f90a25146627c8518a4030bf490051f1832647c28bac4fd22e9466e0ca919aa47300fc8a852378762173a91ac139246721543cac8990f293fa63ed883990b620e23ebc8990fad3d067a08fe8a463079403e81bea45f1e3c44751558ac24552916c5bb0b82151a915c14d022948a60ca86b70d62088a05dc0bb016e008a183c2ef060d489e278874d0a0d3f2e90d86089e8b3d14200841b082e3dca7a2cf45081e102c7ba4f459f26108c85b43f785fa0fda7a0cf411e8a108c7e54f41881e102c7a05225881e42e2911c423081e42ea906c18b241948860a286af07b2128a90fc6b70539142e278850aa43b11bc23384551469486e2f185e10a8d486642a88979132225a90bcf7d218a100c85f52159f4a432c2069120a4271c7439286fc87ef18941fb5211955a0aa454c520f89fa19d4197844a9fd33d247f4840d1fa142267b69089081a41b21fbc0f507ed4836278874d0a0e4694171520b85f6169c2a35209807645aa18bc03d062d0a7e16a829ea40f03ac1fc520589fa13e424552038446008c0d9814b0541480627d84fd07e547fe17e80eb07ed47f635b829ea33f1d448cf51fb85fa0fda8fcc56d009216248fbc05f22bf21c43bcc84f0ef11efe8af87bea3eb02a40f142a185aa0a828f9c2d50d6e0a828f8c5a7010a07028f7c54f0b11438e2c985952151430e2f785eb0a8d0c0e17783028a371d6c28d509fa1c6430c1a7909ea1c70d541a490e29e6b11dc6164f1188c611742308c389def3bdc7888eff071e3cd2788cef71e220e347814f1386aa153c1834f1187263bde7898f1107323bda8f6c2d50c2e186c15150c9872a0e4486451eb806647a62aa83088ff3213c3fc478f909e1e3a8f3c55f0dee194a8f2c6f90ca91e463f087909cdf3a3c750840b1cdd0f4e27c80b507a5478e3ae8518a3c3176c16880a903c1477e2ed85b30bfd0b863a082e0a3bb13c43a48508a3b746ec3a78736a3b30be427f84fd068147563ae91d4a3af04c420d8104a2c3184420d80d90c7e458410647cb913e1f2a62dc5b30b6a316a8eac4f9031e146a8e9c0b501a1474607a83fa84b70b3c12d51cf8eea1fca8d1c2cb234547360168304a3970be402780bf06814726856839d1e2d471e03d8382a38b0fbc63051c38fc6470645787bea37f05a40bc80d0a37b18048af881ca3771acc35885468143167c2f9409d813a004405051b980f60e128d8d1b7216646c485251b7a36e0e441c78f1ca36f43d41ce8f0ea36b39a48d9ce89071e39f28d8c397071e3be2383c4ff017e1c1a8d7c07b070d46b68d690b307363c728d6c399073e3be28d5cf19221e0e7485751a98b36172a8d3c4f10316468c28491a58fd6216642d8858a347062c17242838d5e051414151a185aa1afc8cfc5e10e6d467627d82d50d821cda8cdc62501ea087a8ccc6150a8e19ac32b5197845e108c06c8106a32b15440cc51938aea0134192519180ba463e3d2877591421dd28c6c0e92279462e24986c509d5462635b8736a30f20c44578792a30b030c02e51838ec61fc28c0c6cb084218fa8bfc28d02f921de4498876a2fb08cc366863e901b203444f87f0a2f7156401b8423061145e62a18531062f0ecc18b5177881e036c08351758cf204a422451738f521e3643c878ca2e300f4189516f8d1a45b63cb885b1135045635a84b6821f0454009810ea2d701e404b516989f2146a8b3c2fb0b4e02141c25165821600748b180cf012d458e07380e502f945863e5889f1111456e2c487afa2b61eba383c5f107a50c4617b83108e0b1c1438d8706a27f0654122913e8f6b13fc1e947718ee21ed2401c84f1005457e457887aa2bb227c40647fd85ee0c5a3b1c7630ff9456e44f886aa2a30bdc8a85159803a044a8abc7ff101d20ae435888922a51da63b4882aa2ab0ec418b486d8b121d9e3b3886ca2a7162429286368f9b1da43e647ff8ece1ffa18ac2f706291ec645087b0a2a3158c18b481581d2044a3b6c76d1029453e17382c0a29b1d0c344514b913e1eba8a4c56f0b11451e0758112a28b032c8a1c8570f07220c3c145d18246049c01145cd8ba214bc2e64125824a048401148a38fba22bc45142e385960b8a32dc23d01d2087a32ac65b0a6219528a0c46908ce114451c4bbb855a2eea89fc0e90c36087a73cc34706aa0d4473c4edf9dbe08b477a5137807a44da89ec03b022544ee1ff84111f2944e601580350062381a89bc3a9062d) (ReplayFast.packedGroup 6 0xb92999c37f029e49c415053118d5e4c4296ac86525a94cc68a180c6a5c71d240c492e28f3b1e740635323a646052410d532f8abe194a996c047034d4cae02c813ca647466c991821ca65316940e053278d4a1b62992cafd099e2b32991c623096d4c861e288219042215a141c20105054c7e074821aa63b04a4225531b899a4952988c1ab23c24c4414253198cce096a1bfc37f029a12e296dc5d90efe1e1440e888525b54c561bb9314a62f05240be53158e361c7c989c4b902de1ed2988c7df0f814c3e3ca876ea4ab16cc92a530d808e15bc8eb530b8076025a984c16f09714c1e3b38860a60b1624981c7670fe54c068488f670846419297fc7950fce0b9297ec5a70f694bee2bc833ea4bf1ad492f52f9829e0a7a97bc52f0a7a195a938c1bf0376169c93852f583f61732979c83510a94bc619683d4a5df3c640e7907ca5db3e3c88b8423081e42cc880803d22f20c4423f83f2a5d71c9c30452e989c21462957d143255d4b9e05580c6a5cb4a3418352e38bb202ac8e652e19062214428552df8f7e17fa96ec11b02794b6e1e3834b0c014b6638a842e8f3b1e0c3ce52d7908e207a96ac87b0bfd4b4e2859233027d4af62b186568f93176c0548825103a1e1c3e4887b25794b462ed80a910a2215c8e0878311024af68f092bd018d4b3e38e87250e054b363a082b7253d4b2e3a986b70e054b2640e83c4a58f19c439b52c586d24b0e2ef83c4a583187c39b52bf8bbe078295ec1cd0bfd4aee2c492b98ece1e9295bc61110bd4ad63f588590a154ace35a84dd0e054ac605485db239947e68fc80c6a55f02a406352ad8e4e0a82955c75b0a314aa62ce81bca54f158c18a52a58e824a8e17186d9254322343f2529f830e023c93c529d83560a1294dc835085d4a6602c80c8a52f062c9265241a48217fa94ac50b246604f2949c36707894a4601e8310a51f1d4c270925ca51b1eb43fd528ba286142a252c6af06d21292944c2e3247e04f2943c0af078d4a162d991cca5071b0425d52818f06031a93fc31b24fb199c08f842ea4971764925527b81560f1c1a78600a4f30b8c92880c6a4ef1aec0a38219054549d692185fea4e71e5409c5271829e12e2937c1d31da549b60a286af050949ae76a81d3204949a62b0830ea4cf047409e52658bb20f12931c40f215549860b780d0a4bf0ddc25c525d831a146292dc3770e0d495639e925523b9488635388b50bb606ac43d91c10fba48840f05259829e1b0425c460386520f422fec6030e1a17f292ac85310ae22344409254a4af1d2c17152558db21c4c2ff525383560782928c7850fd5493e3a682e2a49b1d3417191a50a11492e05583c4a4932204300524780f6027a922c6b50971490e3f68886a483480c285523f8f2e1faa910c15b0509485e284920390b222128d6d1ad019147e640e877ea3eb1da43fb51eba3ba450c06451e987860ef41bb84e6a3c70d041b051df80fa02143da51458312023c8a28508a3af1dac3cf486982c221a28e6c0c70bfe46b63c38886a35717941ea51a78bca18228cfc0ab0191465e07a862504414606007801902251b6e44686daa2fb06549015165807645928a9c54d22a543261a791f8905715344154f139e8a485a45bc02923ad22d639e91de9167154c8c048b18ab645f2457c2cb234d229e8d691aa914b13cc91048a1872e432244fc39d23d522660168f1291271acc8cf488385a247d242dc4f923c50b8616582e0909f0bbc8f4482385de47323f7c037232d0b9616582e483c30b440f0437585e60dd2284c4f10a110c7e178831e864b0bc4192425d859e09720f1c2d103c50dc6179837084b30b3c12c4281859a0a0216fc2cb05bd0b7616582dc860b0bbc182430985de0c221f4c2f507d10c86178832086470bc4191432785e20c9a1f2c2f507c90f9e17a83e6894313cc25044a589e612921e2c4f707891e6e3f7879a8fdb1fbc3f647c98fde1f223ccc7ef0f311e1e3f7878682c3216c0b0481b90b6206a404c85b10451e1642d87848fc3216c404479790b61e5a006c7e100191eb63f087ac8ef71f843bd47d18fc21f423b5c84f0ed5210e42788428efb213c3be482d909e20b2440c883110120864418820900f220c40347c591061f123dec8830f791f4e44c87d2906b226441a488d914e2292423c8a7108d206645388188fbf229c3ef47b9914e1ee2432c8af10c921164578844906322bc418481d915e20723eec8af0fb91f5645787d490f321e4446484d90f22132420c8791081212e449884a9023224c408483f914220fa42fc89f10bd1d8644f8760904f227c4134719916e1c62456c8b10e3121a645a871890cf22cc38c4865915a1c62295c8650a55218e431852a90c32184295485f90be14aa3d0c8690a551e7e433852a82c31e7c0b0479d8f3a05823cdc7a102c11dbe3cd8160801b1dbc006476b8ed600323b2c76500191d863b0800ca47b0f0c1c3523b807e1ff2142c2cd0509128e27984a2885b13d4216442b89ea10aa217c4f5085d0f1e27b83c686df0bcc1b7437385e60dca1b6c2f306d90fae17a83ea8a0f13c4283450389e2140a282c4f10a0944ee20c913aa463064c918515585ee4552915c4fb2455489e0c59226a43f0b5490f411589f6045228dc4f90a350c5e17b8316a417064c90551fd85aa47f2903c2fd240d47760c491dca347)) (q (ReplayFast.packedGroup 6 0x2d340d78b1299ef107c20c842319f633dc6838d0d84921a6c8f24b9785aa0b4c5cb8d0d1a1e107c2118d6f279a35da686cb971a1a347c690841f1a4d34865cb8d0d1a3e349c6ff8423279e381268fcd3b0ade35546908d231a3e4f3c6954d1f8aba00e41778611045a102c0cc8d1f0f46217c2c7859527a6345a690c41d082234ac69093bf85ae0b4c6ae4d55884635526aec2492765355616a82d3058209246f54d0da7720b541698d0d083e108c6aa93cd1ab92e5e9dc8b971a9d35ce16a82d30f5221e49df863e972f359c6b9855d00724fb468c80d927391fbe2ae803903321eac3c787ee835f06bc5cb53ed845a08ac6954d7385aa0b4ca178d7327da08940e482c30dee34a29f6c2d505b209245a681ab162535ce0398d3b05b207246b9822b01b22c745cb824916252e5e2ae803905de066c9f64b1d85aa0b5c16c8b9703562c726b9c2d505a635cca31c6f7058950be6da81c928c634a46b9855d007208ac0cc82ef0f460924a17539da73a041aa31c6f728c551a6071861307d5070e0e18d7ea8cf1bd4a1cc55f0cb150be69d82d505ae0b645a08b4d1626081ca1c41c3a85e519a0cecd3b05aa0b640ce819b0f421d842c780650385519e0e281d119b24edc68154658262017aa31c55f075e51862cd85cea85f0714a17545f8d36195aa2ec69b0ca9516e3f6889ca8b309e433e8588a7a70eb49e95457841a1f443d054558e8e514e344889d0fda0b92a28c74705c9513e1cc884ea89b00eca25c0eb0219512629794478a7a1942a22c49507d51dc63b887faa8870e2c8bd543d9b4650f2a20c01701350266009801d013150fe009801d013d50f66c9943100724f0c68c943d28763722a1ed43d1bd550ee11b943aa87b0b5416b861b047e0872a1dc1990f561e3c8bb543185aa0b5ca185439833a06c442f5437a7ae2242a03c531280d50d66e4840b1bd550ce023805ea86308f498f542fa772353a9edc3af27b550b63eb8780a85712541b9542980ba457c2c35427a51a4652a12c36306294e6e39a872327354fee66c93fb19cd508e2b68586a84318648fd541f83324a34182541d8a7a070aa0dc02d060e473c02e54198a6a173aa0bc7792801368e2a8855d1b4550561aa91eea827038c3b054118a5a14d42e5540f823a4d3ca06d16d02711efe9c687bf1105502e2cd91b8a813157c37a8651280f14f42e754058abe1bd43285403894e0fcaa00c04900bd4ffe29e8652a7fb1bdc32c52b9a5721612972d2e503314fee16a82d927f3169c04281c2a7ef00ac1169194a7234e444595307a60e16229fad2b90b0d4fce2c9885e86e316541b853f1a3f64fbe00987fca7db1d843d18198a7d7036411793e1245e22da9f0c54d045e4f829f4c55b03314aee2a892bb23294f9e2ad822d03314f9627b80af02c14f8e3ff8764a2e703641159172a7c318449e553df8ab638129eec82d0f554f6e2cd91aea7b315843fe53d78f5a06629eac67d09210c7e2b6831ea7a7129c8d753d180e616541b953cf85aa0b4c9e6c6f905894f2e341841b0c794f262b183168f2f1f6c3cb8138a78f0ed43fe53c58c3219429e1c2d505ae4f0607a862504454efe36282c4a77b00f43fe53bb876a0c4a9dcc2d505b24eaa9dbc2d505b24aa29dac61b04394e4e9c98198a7671a6c13c53b18dea19529d7ca6314c20aac53b53ad85aa0b4c16153ab80f206ea8b9c10522e646529d4c67d04f14e9e2b083b1061d4e961a7856d2747012419253a1806a4e7e082939da2e606629cdc60927330b6416981fca72f10c48ff53958c26038c1f453938c7a4e4643c87a8a71f184431e4fe99fd210ba9c6c5db0bfd4da62319368a7171f543f152798e96061c93c53898fda1c629c3c3f108994b0631192c0a70b1a9c36c53838ac645c2961c0af25854e0632f937f823a10ba990c18901564c84285537d80be463e8c781988607011c016805f239e0c0a9bdc65f023a061409c8793106210bc9bcc31906c14dde0a786c1096d4b4e0c2805925a54dd605880b300454ba63a992e8a6e74944172485b831e216a9b8c67704c94dbe0c69168a6db1fb48d152e783124b9a9b5c1890a154da608e865f08594d9e3ef88aca6cb07fc314824ea6c71574183535fa6b6008a64ec5d90bfd097608d866104b9316e62d8c9d0b6e315a79ac46308de31d2788cf11147e283c22f8a349e233c4479a8c92a6a74d4c518846514214d769af847326b94d86094844ca52b061494a535fa6be30c423a8a0aa6bf116c22e8a10a6bb11c422c8a38a69f197c34450f782364d3a853cef71142429c1ce90f6a6b703cc077817ca6b3133c2608af8948b16d45225357938e133c4db535588e611a4613535388e2119c5045351899e132c5734ba5823604745d2534f8e8a061423a9294a69b060c15a82e0a5e302f42f292f0a697016496e5349899a11a4906529b823e199c94d87e6a5fb06fc2f492fca49f062c3f1924ea68f17c405f83d4a633047c98c526d855206ac9365345807e04429a1cb391792326451f874b03560aa4357814503064cfe142933f05c54d060c581ab05521abc0a2924f050a4cfe3ef87e4a67b01e499d5305a60a0c1299dc59d037d1ede2ed82a90356075c3db87bd23821fa40f0815724ad4ce60c5924ea66f06ac15481d70f6e1ef48e087e903c21c341715335830e47843a591c10fc6) (q (ReplayFast.packedGroup 6 0xf42b093c6a9431174642549fa4321a3279ac4751e69012e0258760a83314b4a0c549d89f213ec37a83b709c5526e1da9238a9330ec491dc5612475525e1c88308a92b0b9c162549389f613fca48c0850b4e0e22a47c61b0441523637c84e6a917005c04b548989f213ec51d84511455521e27d84ff07060e04a42c0110a5e1ff2a41c2870585474627e84fb23a1520600b8388a8ff0a1c160547d84ca09e2a3dc39b061148be917863ea8df1c0c12486fca877186c32c542f815e4afa924c3951589479e23d883f0fe5342606d860f23ad1a163a585d9030e1a141724d01a406180266ac74b05bd1a1692487e8845313e427e8dd308be11c42358c74826734042a7942f28de33e41148d0919aa00e418385ab0ff61fcc3b3877b0fe2452c6598d010d0a335c2b78047034a161c02f805d0152176c09991cc99ab51bc67c82291a1233546804d0987fe51e467a4cdd81d60fea66ac2ef287621c43fc8899196508a6a378cf91a0250bc2a78cd5006e106418387f30ece08a46848683287508a666a8d0128de33e420c82290cfa00dca17854f060e1fcc3b3943a8453335401b942f0a9e33e420c83070fe61d9ca1d8cd5006e50bc2a78cf908320c1c3fd879128fa08a41128106845333e466a947d28f608a467091e70c3608ac66e422984523352a3dc4f909fa041423a947788c62e1aa37cd01285e153ca3b8cd5006e51eca37547d89fa13ec06980db01b233d466e862507f508a62af86570c32186c67a8cdd01b608a40835477a8ee043aa3cc4fd09f651e2a3bc03928ee3402a37d46f060d51ee211840d1a1233d4900c619240151de112854f09f213f40cc87a50ece51dca1d547981d60fd2a3bc67d091551d634d848aa3a30bf48e854738df6139aa38c237033151be3f98767287651b633e9204a8d70b9c13c546389f613fca1ec59b070150ee2a78cd70ade1624a17c355196550ae57393cb89862b7a951c6c1029e0a82930c7410d4a4a8a8c4c2bd23f939fe3a891889cbb4c0c2c34e57a6b647ea725c16324c139162a693ca9c7b09ec0e0482d8f1e20b4082846307d138de02681a4912301ac1ca942a911f08b411b8e1a8fa314a41f54235846a3a2a3c6c53d038108d673f80db111e0c3401280110c1e1e341d383b1046e08d4a1791770f121f2c0e781c71cae38dc2ce81c104f60a1c1068e44846b156c11b840f0c1e036c11a882f11220fa431e87d1020a1e240e781c70f9638f472e47d18cfa1094231848d1d2908d611b860f01b61e443e882351cba071c71ece3d0b3a070413d8287041a392aa17c40f0c1e036c24a917707d6209c3c4478d9cfe223c186802503a608dc2ad878d0f5206623c6c40f0c1e036c43c878d0ed218f408283e90cfa118c212848d1d311f3e41687ce911f00fc4478e1ea7db1d5c34f93e98e5a18228c5c3d7097a462a73fc03f1c3d223e73f888f1d154f4e242851a846b08d48bb518b896612541ca8c48911f103c30780db1ade009411b855b231645dc3c4878f104e223c1f5863f038e1b142e7859d0b3638f424a8e36a79f16742e7518b804a462a9e6c59d0b95462e8c5823727d1462e2ad8237081e183c06d918aa77f166c1c24a15942a11d46254e7f804a00447458e7f03a63a8a73fc55b046e103c30780db03a639fc74f93bf23171e8c3d4882710f20fac8c5863ea77f08dc8ca4e7f846e103c30780db22ee1e2441383eb092612540e38e7f1c824d862d383869adf00f401f85630ac235ba6d4c2750921038689a81d31e75019e17a80e100ce1d826cfc4910cda12226b7cd6f1b3e3ac26d2c56f008e06926cfc1d31f1d366e1168f589adf00946b78d4a9aef074c7444d738ada0d3c02483229adf1524a1d4d618d6e1bfa6aac56f2659352e78f8d2b83a6445a693d12b1a43074c7964d1f87d218f42128d158cfa123267bc1d31c29338e1ce83049983193c37f4ca78cf24d825cbc36506712c7e018802b1c1d2c763d887a49613129c90348f38aba00e40cc42078e8e0b8ca2d868883870b541699462835f50f40e181af1ac2345401a822b01b22e5c10388f30f46368c0cc48f39a76452c3e5820b0a4a069c0238cc08fdf156c30881990416164e3e587a2840f1fbc6cd8ce32772352ca1e8d61045600d46538d3b05aa0b2416c82d304aa2c7458f8da904921a6c4798b091616195453a827f040e1bdc3a38da50d12155c2c98895033221943d1857110bd2c7e9dc8d4b0842367c16a82d3058a1bec0e48da4963b50f46b08ce32772352c06c822b006a4efc6d4855b0c2206643d187cb035608323f7d43d1ac208ac67182d5163a1fbc68f8611040e36a41248b4c8fdf50f46b08ce3163a08ac16a82d916262c7c12482070fdd2e5e671943d1ac2345411582d9172e33dc68f8b1304921fbe3f78da89a3f4ee46a582d50fde36a412481ab16991fbe01a855b0fdd2c769dc8b1d1a9533de68a82d505a6106c20a8cf71b512e5e68a82d505a618446d48b97082a33de9e68d9e972f18446d482d505ae09245a08207169906be0e1943d172e334c67b81ae9a1f1a6c67dc2490ca906bea1e8cdb035e336406c822b0aba00e417782d505ae0b6467d8d0704922d045a68b13040e06643d187ad033933eea1e8cdb0456157401c86110fdf35cc0cc41af81b208ac67b81af04921fbc68341af9a760b5416b82d91682) (ReplayFast.packedGroup 6 0x1a6c9028d408aff1cbc01b851d0afd1cbe2b7831d1a82147468e947928da00e469f8d47081615fe972851d0a4a15fc9c9431d9b0a15bc18e8d470d06113c39787210d3e35345184d858e5e113c390831d0d3e3534a50431d8ade0c746b2d2011a7d0c766a684f909fa0c746b28b8108ba2df26b2cd851ac936263ba878a9b0b15bc65b83570ac63534227851d0ace00ac0cc87ab0f1e1de402f8d43000a041468e803f2849041601a8104863b35342b7851d04960c7401a80db273e04c465b4d659476353428e8d649afb1fd46b8c8770b7135ae125810e9a9b15bc6a68d47240235ac69f83ff147535362b784010836353469f4d6b8ade480469f840307fa019c6c193c919ad359601c835125c93536a3c8d1c9a8713f427f833923b20d0c021805e9a7308f440a4cfda2961dca67ac03925c933a602385890f5e0692640c079037d30ae2af93fc826734746f08133185633a4a4d949d1b4200e4a3c8df50aa251b46fd83ff060e1fc48a58c81293a360c39481731b12089c6b894a9227e0a84128859d00f206fc67a8d4299d334740338dfd19f930ae0998de10aa2347403384fb19d24fcc9ed8d6b185632ec6c88039080a0c1c3f8914b190234e46be82271aca071489f8d4d04a2167403c8cf5037d35ae27d93db097a37842a894791b3236f401c83050fe2452c6f08c8128f21ca40b98d85044e35aca54913f054209442ce80791a7e06fc2b78cf583b2068a640c6f71aad30ae24a8ce909f213f427d946d19020d946198c2b1ba611746cb8d3d19920e341814c81880a3202674cd1d28f2019c91c83a7293633a467a946928db1a6c90253bb8ef62012640c3fd1b3904ce6f085511a3a51e403384fb277600e4099819927b61eac3fc8305060e0e2c6408dbd080a3762a34ccf907fa52229bec02b008e4df2a33d46728ee2782a33c45b08ea277a9ddcd1d00ce519c9dd8ce4a8cf526c6cb4dbd9bea0e346de53f3826633929ddcd1d00ce526c678537b8abe195a981c561007a4eea8f7c03d0629462e27d84ff0752471a864c683187937f6099949919c937e62a593f29be304e491f82e29b8f038c30994569b870074008810c9b7f4c0c8f74db3804e43226a2c56f1a8936c60f581fc80cf019ca4981c71aa536ae071820c9b1f0d544114d35848e043a033c06703a637a21f1c4f909f65232033cd1d00ce00c427c84fb07c61bd42734d0b8ade161a1f1c1cf1a163784a4c855128f213e427d83e31a6a51cc6c74d359bc234d46bdc6fb1aaf0b9c12382c69a6b1fcc3b38d351a6615bca0a8cbe9a6b19f434192051b0d342ea4c84f909f6073ca398d7a995316740e04c8189f213ec37a84e287c732041f18dbd0816371a1f1cde10e4213e427e872f07220f8c182869f06861222640d4971b71091630d824528cd0f8e1c88c81060a370c1f14c8187220d441824c55831620ae3a686c985ca469491343e39b3a36fc6fe8df10816525a1b5c76107c6217a033c0671a390c762b78d0a80cf51e46e68d571bb2019c0bdc4071bdd05ae27c84fd0911019e6ab8dd906d636e424a8c551902113c0448de102f613e427e816b09de13ec27f8c7d18e631842448a2b06860d740c2811d01a204e44c98795015621546f78db1195233243b7850b063a009c03386c910553206a3c87210e5e13ec34f8d351b9a12541fe8c809a6b13ec6fe8df1080e52c262acdd91aae36e4a3c946d09f213f427d8c551bfa37e41fe94b498ab37843418df1080e5222627c6cb189d0dae6ec8d571bc251e46cb82ef0a9e00cc1cd836b18aa36f46e384050c1e0c243f8885f197715bc69c4c559bc2153c62a839b00661014448880d06110daea3c836b1b993156a3c8dcc86d736e46ab8def0a5237641b58d97080a0e6c0198de10a9e0c243f88827092a0fac1f280d328d216543f987670fee21e42c785230112315431b86cf282a32f465f8cbb1a6a0a1c00881c098ab19f422784f909fa123c1dd84f909f631549bd8a169a6b18f466ec22502152e5e05581892516032251dc56f1a6921b6436888a86d737646ab8de10e421cbc34f836b1b2236ac6ce8683082628ec24a94791b3128ee27d8c8086d71cbc6ab87210d3e37646f0836b23161a0c6e9436b9bc20dac2b78d4686d737846fe83510066153ca59947b0fe245746e394af0ec60bbc39787210d3e462ca5b8cdd0a6e2e5c42f8d4709f213ec8c994a308b6118c1b58a3a972f13f427f8b971b6552de6fe84f909fa13ec6fc94b5892a31f422d8c72a96710742088dfca317462c6e38dfd082251e427d8df9296312546404cdd89fa13ec66e54af89fa13ec294860b112233746fc518b883a2b92701c0e90441370e27c84fd0686123a6c1c56f1a85355e0448d1d1b06370c1dd81d3038e073c7018d571b12157ca594dc39b86480439494af2962462c6e654b38dee4f3a8c5c405231552c61ca920109f6366424a8ac6a95f02241dd54ad8b3a1722a55d2030bfd370e90080891b7a370c6c8839b080a0eec5614d839b0636e46ec92011b9a52241fe8dd2a913125427c84fb18fa13f46398dd308ba52226c1c08924720efca5581cf1b0552ae12686f728b951a624a9468a953186c0748245044135d689f8d74a94f0eaca3154a5912e219aa50d4a509f213f4a508c78a94b13e427e8f34a94701342ba8322a45f183c9179176a78f)))) (q (q (ReplayFast.packedGroup 6 0x1cd4399872d04ca0a4c0be4bd788e611d45eb5507865217ca987d30f02715416078817caa0702d4a8146db8db61f928b6d16d0279540e03b807b1b42532c1e85501829e051c1fc54ff87f21122a7ecb1d03311f863f08884a9f73a24889834f21b553e603c8e38a9ef11cc9b554f59d4643341a490ea9c6f15d471b54f3a01240341a48e38a9e30d3486c54efa1f23ce41c890cc9e933cfc1168f48a99303c4a644cc1a6b60fe2447c88f1c5208ac728413f8e4e1c7c660413b827e055409d54ed8fae4762a75c0d9116d53a664d8a4308ba325aa73c45f08d628a2944c183251153961d98310a9c701dc04b54978e8a525aa70c5b317c9306e2d985b51835537e26f86fca9bb3a5c5218c8908d2326aa6dca01181211a45fc54d9829e0a8a8b7c66122de4d2aa6bc56f1b4a53563d78586a9a7121413c538b8e8e060c9c554d197ee320ea5b8c82a99f2d7ca5b8b90a99b2d7c9068b909d2f3a5c51e8467145d3a5e23a846f190539e674b8e791cd9532e0288439067d53261448220a98f11cc23a8c3ca6a74c749a954c58f2a1f5c44b91d9027208bc34454c18e4e1c7ca6054c39ef237ec7d454c189c21bf2a5fc661023621a2a5ec69b0ac952ee3a2818508ea142aa45c00f291552e61c78822a94300eca5048038f66200c8c943c5872e0f12933c46324cd52de0c594a4a96b01dc04f538b84ba4e2c17145f98e8617e2a59c28d038152a60c194a8a9630c6c21754af81fe04e2354c6a906e552a623a94a4a94f0d3c1aa90a0a94b1d3495a9338a947457c02e54a18216527e00e8096a93b4d6c1fd549788e2527c28554898d361242a3dc6610d1951de016805d239f473c4115473875a46e2a38d4a50d1917e633085f90d1a51a644b887ea88b22042fc542b8ff2363aa12c0ed043d503e150814b013d4ff60168355008e36949f9ccfd00b94f9630880d90419397672e83048347452c12881a2a77b0364105539f810206fa6e3c2f51b8d395e9008e56a73b118ca07523d8b3e48f22a1c6710a8539960c38e648fdf08b43f75173806a45ca969c47325a51efe2ed87bea69706049a553338d824cca910c2b1244145861179160992748746494d438312350a9c9c033292d224620488909cff0b5473f5387806651ea9aac2d127c94c7623a9354a58b02bc96244a5828a1292926c18924992c7e01c8b1ea62f19c49c3525f89be497a44fc2ef113d22661778898a62b15b42b78fd29b1f153c6c75247807a0ea49234cb7881e32da972c4a7070d150e2a285430ba2008c198844a86f70dec05c83d0a4f719e498e522f8c3608fc32b51d98cc2096a410c50910420f1a8e8c59f0711462e2bb833ca283013c0be505d8462089c7ad4e6585ba470c4414dfb883a108c7d14df59cca37d46fd834f216137d66fa8e689ccb41746fa8e64a0bb37ec84e504381b21e6a7c1c56f0349366e6cd8f57845608dc8264d9b9b363e4271ece3d045a08ac7c14e3d9eae08dc8214dfd9bfa417411b8f5c9bfb08b41158fa89bf70d541a490d89beb3a1c1a38e769b7b4b041104da189fe02d40be4d99830604e26c8c187030624da6c2c9c501fe2b926c1c9b314c603fc5514d65854e29c2649d141147e450422b8c929ac7176405587eb0fd21e14404888124f603226a6cf8b046e44426a3c5e90a8d351626d8377262a14640b1816709721c9c3da4d4381524cc48ee48af8e9a22ba6a0c5b30e7a17fa69fc0ab0bb20f1a69bc18f0eba145a699c083095e0e1a698c079038134be38f87270df933763a7869e99af13ec98b4cbb87ea14c49f74cb7806a08dc917420b8c22082a650c24905ce1bdc1634a3b8ac64ef2448c0db288920ee11f821e81f703ec3b047d18c36194a3cdc03527391e46a158ae08e5f019c67843e98abe16741f445f7a69e20c444a456b845608c46af4569892a1f44448452786c2122224fc4211bdd12766b988030f55125e9fa819887d31bdc2e4431d806a51c2080c40f0c7901a63e5885f041a163c71e40458ade32dc18e856f008a34c41158d64808b0c742b78101008a08dc6a3404582020c7430d82310ade15b48e88d3f0202036c022813100520c7411285270ace34dc8ec8d4307d234cc02180190ee6335c3b0822100d20a1c69743e98ade474469f80db008a04c40148d4d063a0894293856723b2350c699804300321dcc3bd876104421fec14388991a5e28ec039918b197504062b780671a3a335c074803b19ba0c72022c31d044a15bc6b18d47008a019c68e8cd7045a463469840458ade358c6a38d410e5e28ec1aa802d063a1474211822f060e1fec3c88d3123a234fc02280db020101162b78d631a8e0c741178d3123a234fc6a0872f14760d54016851d08460c1c3f888270a4a03ec1f5812f0ada15bc6a0872f1476358c6a3831d084603ec0228ca1025a13bc2b5852506aa00b428e83070fe2209c1178d3123a234fc1f4842f10761e6c41a87f30ece15a424b849d093e360c65d8867294e1a046a285f70b1901161aa802d0a3a0c1c3f88527008a1d84052941a9ac715bca368d408e5f35942b3872f063a08942b6856f1b0a351c34d85630cae186c1158d629b0b08dc18e4d65863a15fe112810f1a390c762b6856f0ace0c746a0857f147634dc397c4fd09fe0d7419c457f8ade1cbc2bf8423081a35946a3457f8ade0c746a0857f1a8e) (q (ReplayFast.packedGroup 6 0x1c041d8848b2bf73bdc1b055f78b8e165c393871f057a53b40ca8213047e151c380857707620d82af7c74703ee0554a8282e50cfa07ec3a381550b56174c3f488812bde09a4afb55f98126025409255f78fd621640fd874703ee0554a82850b2bed53b690f94ed23f957de3f3889723b1572e39a87330e5a174417e817d089215dc07985f32b96008a48ec8ff123955660b2817501a123fe3a3892d2ab223fa53dc1fb04ea05540fb85ab0ba629ecaf995f0abeb1d3428555f38fd22204af2874d0bfe2c02af8d505298d5796af38c9aa98f0b943a58b0094f705540f781fb0b2e172c9af856104ea57940aa81fb0b2e172c2d5826903ee54143a38a7b054a0b8c3f4888104ea07ec2e994c72bdf3a5c9a9931d0bf6160c50754c783f607dca828a7b0e8e0a9417187e7112e531aaf6cab7151a49b45264a7b8c9e09d4134874703ee541417287e911021c9c38f8701097a07ec2e98a7b2bd71fac42c87e7112e4e02502c475140957a64df89b124da26aaaf2c3612b760d92a63d4b723b14e063a3850723b31d1c5428ab92ab22bea53dc5ff14f52a2623a89b494f7531c4e1415583f607bc2cb871f031a4a3c2e5935f04ea193c05a936f0a32113c25e86fb09ba474c8d7958914f60f44127826908fe0c640ff815521522c043a582e50fce1f5c544931915dd05563a3938102aa060c4d789bd0cc23fa48ec538185ca1f9c3eb9381135e26f408f91d8a7031f5c41a951d27022a0253dc44f03f609d42d585d301125624127826903fe29ecaf255e78e9617faaf2d0a916021d2c17287eb0fd2206c44095e694f71d1caf282e50fd222043f387d72bd217ec2c189b52a3a29eaaf4c9c32a3a2a1aaf3c5ff15c62b2ca9f8abaabcb060c4da89c30bf226baa83c2f905ee0d7aa82d5ad03062702a2dc727028e541415150a983062712853c223049d3bde2bb950691433bdc85388a1073e0e6c854468ba8b61a2a0d3c04d034d45b608e916d269d578e9078546abc30ca422655df855e2abaae3c7472b8d577605580a9165d576ea2d934eabb308c47c855d783062522aeac18b0a15574ea828022aba303d41fc55cf89ba1bf2ae6c1630a31572e05e85d1066f0cdc029531da6a64c7423b846f184555ee196805294bf55ec52f4dab8c2236aaae4c3472845571e39d8c0aaa0b1cd439980ed2a09571629d85410be5570e3a382e28a730be429c504d844e4132ae0d02f045a420aa74c6570df928dea7495c1146e28f2ae0c47508c6324251bc45b146d56fe2188360ab7b15dc1a055bb8652122aadcc61b043d14e617d85392b6f02d41e8453f8a7e2aaaadac7450e8e301aacec2d12b3956ce0598052ab633a0c86a834f220d56be2608af4ab5b062c0c289b2ab57423483283551cb556a62378463183d28465048a0b08aa2842a73d4e708c211dc2368c78a9cf539c51884531471569e74190ad06aa441aad2d27b1e21568e2bb8338ab43063428b535f8a5a4d7a59dcc6f015e2ceaacfc1511b415516aa28a189e234d74788559d8cbe1292acdc2a7056a2a6a6c2cd8514e9542e6038bd30b06542a9afc52f0be50bf639a87330e5a014c22682fd26bd14fe53982a7152d14e629c853eab33167c1c2559780ee01d40be5595807a025a8bfc7350e665604aa4917eab27013c19e55918b4206fa64bc08102f930be6178c9708b230f2617c47108b630baac7c45b145156360078017013d4c7698e8c8508da30e2ac5c1292aa20992ac4c03b013e0074086558788ea11bc5fa55858b8a5302ac1c017067951a6a34868aab0316840de557f90721faaabec11d0cbe556aabdc0ff14fd556e237955aaaf316cc2da8b78aaef1c9c38f86ff076e1c02abac6470c4d531608d8661298955ce0ca8264aae320243f5401b80360cf2ab7c3ed0c4d22b629b853d0be5129627b84a50d5e22b297cc21325f14e7e14e939f053d53b60a581be8edf53b43b7556d8e4e1cb410b9567aace099229fc53f0be555ae2ba8dc6aad312149b7556782da0a8aab2c5970b91558e2d08c80915b211c45655618b2e172a6a3c5ed1a8d557e39d862f0d11557695082e2aab703fc319940caab3160ca3d555780760432aaac449088a049c19e55538afa217aaa8c19505fa18942a3470b850e37f2347c6190cad1a2e347870b0d15553e12491e48daf18bc36b554d89be12e2aa5c2871b35547e225951f0889552603e81beaa8f47ec25d4c41988230a43198b6eaa8b305423b8c58a5af129496b92c4aa8703fc5245235830a046c91a46db8e760adc0c186db2a812c4e5898b350c6b18d453a4b138c6218bc5895541856e0b82a94c897111a18c4a94553f86020e8aa06d40d0d1154f623a953b8e8a142aa9cc47f0a3548d691a8504aa6f406c1aa9008aa6b063c97455339bfa38f41a7888eaa63047c216552f88e217e2a96ca7301fe2b8aa95cafd08d22b929ddc049274a4eec02e55298daa1c4434445f98b0617e2a93ce111e360d5477c52958e924a52a92c8031c6d548e39f84cd0a0d531ea638c3708ee326aa90c47f24f5547e09183f8a52b046c94a551d823647623b2c05d0eea1d92a8dc4b9096605248fd5519856652daa8bd23f1b31545632f842eaa271d242855511823604e28c7c7490a05427e26e84b89cf3427c73c405ba31e016aa87c56d2575543601c8308aa1730242fc8b9eaa13) (ReplayFast.packedGroup 6 0x11fc06885192b1a13749c18733152d49062e98b9b14962a2c5538a9f2b3a2a925cccbf9180a567c5ff83d922012a5e5cc86f9152e4d7cade831706c12a5e2f491af07a20d742b28d4704764c72399c7350e6629669ad83f48f6f16d43db46af8e8e0b2c57a8a5915da2a5c27986af24da197c9b34b99a7065634393871f0dfe04fc32393c91a8e56f41b048ff85522a5a364c6c925da11ac47f47db8fb62e6247fc6c925da07ec0fb81550e4e1c7c2e988ff17aa54fc92084bd0e060a949a995f5157149062e98bd5157220aea9f882a97ab2e645e98bcd13e22f543a28185164b16d49204a7b8552483247fc1550e4e1c7ca3786c925da07ec0f788ff26be124418795a691ff12f436492ed03f607bc0fb815511fe55542e98b25057a560453d4b258bd204fc5eb8b24aaab4bb42484b25ab02174c5928b98a3b34764a894b2581a22c940bf87451556141c8ecc5831a0123fe0aa81f703f61b249769505097a174c47f830f027e0a94906935323b25552ad4c5830c01476613495ea91ff1b24976815503ee07bc0fd84912a0a17a425e91d90c9e191c37c8bd704d2351cad588ff24214766393871f0ba61bfc1528269241a4d4c3f3889723b25556af98c590b6a326a976c18d01a1284650895a9184e115c6184cc18e5a15dcaaa95a28d9307ec0f781f702aa330497686c8aa7f062c0c18a0e8d9357b4235849126be45c4ab1958d231637d43648bcd17aa16d488446c9a31637d4393871f0d92092438146c9aa0a11ac25e86f909ca4a8ca9f92110e8e1b2455c55eda6be45c4393871f0dfe1bf4ac682a5097a462c6fa8a9d2a7f4a5c55c52ed99824bb432786471a8e4e0e00a801f013d23fe3a382e50fce1fac44b88590a0e23fa976c1ef2ac6033c0fd81f702aa1c9c38f85d30dfe1bf415282bd09224e0c23592ed14f72e6453d8aab2a7e16d45e652ed88d612442f687352a0a4d4c3f387eb112e216425e958d241a4bb4af6833f07a2491c73c8ab8abdb45d409484ab1b414e0e0aa938297332e64acfcbe30b6a3032a9fcaab0b06441a9c1c71f0e4e4e0627286fca6a75414ae195f0a5db48349c08afc998307bcab180cf03f607dc0aa871f0e5a4dbc28c848d09ba563497686f90c9e191c9c18cc126a6462c6fa844d02da47cc54e953d95761d2caba953d05c94d4e2f48bd726a54bb6ac6871f0a3213749b787270dfe0a9415e935326be45c48c58df525d9330639a873319814bb6ac4953f179a2f445ea85b525d954fea9f9575830626d2a9fc2dd2a7b1f8c3ee95eca6a71cd42f485ed235e540c1e8809f2996004cacf492f9f2a102c7bb491d85ba1f9c44b94b7123a24ba98ec7270e5a55d2235d353263a283c516846b147d54be3a582e493ef27dc4fe552b97f211a4500550baa562712a63d18f2407480c2fe4fe9a56a468a592cc07164a30225ebc2bd29da2e840ca8d4697430af410994ec93ef119c4fb4b9994023034604818517ae17e253dc9e7155a2e64ad68a7a9733301c592cb2517a62ef42c181ab2035279e5cc87db8fb626ca40dc1850bf31d24920415582aa07ec0f781f704ea09a42cb85f9251e206c4f3844f06c63bdc53ccc9317f2561c4fb49e7955a279c3a295ad0b56174c53c4b9b91ae351c55049e7a51e2aa240dc5ab0ba6279c40d8b9994022f5c604481b8fb6206a4f3caad0b56174c40d85d313ce061453dc74514f3490455549e78ba6542a41cc1cf1e2d17e62cb85ab0ba6172c2b085f927162ab440d87db2a1606143a2953d10ae22042ff8aaa903727fc4f889e72a5e27f23edc47508ee2f4a2fcc5970b964d7c05a864f0b561c7c2e9818d26de14648e9844f097a1bec26e8089235e56241e8824f063207fc2fc847f0fb628045d08bff0236199c40d47db8fb6279c4fc8661023e206e7f493188fb729e4330811b2a3a1f6c41c842f154917e6556881b13fe27c42fc89e690372aac3a185ff10fe22143eb881b2a3a2e6c5ce953f17311dde1548a9482ab531c3bb81f702aa29ec0f781fb0a72165c13a95f724222bf4af4844f06c63bdc64995fd98f2117451855e9a96e2bf2af2c56f2575531eaf4877703ee0554a8281fb0b56174c13a94c70fd222049a995e4abeb1d3495a55efa486495aaf4c77703ee0554a8281fb04ea531c3f588592bea2bf2913c74705ca1f9c3f5889710b21a2491386612bfd563e54294538e8e1984a29538b86c20d9477b848a8eef57bc0fb81552a0a29ec0fd81ef0b2e09a43bb844f06c63bdc90ecf35243a4a26ac78a2c8eef165c29c95f70e8e0b943f187dd0fd621643f388970f2a0d0c2e382cb0d8a089406187270e3e174c944836506c60ec41da83a70aee3bdc72585f309724e2c38082a5048e44e4b0084f10eee489a9c5c6290c8e1a249a78d470cc223f2944c5392bee1d1c17287e30fba1fac42c87e7112e1e5436282252bfa0a9437d82472c06489c27887dd06861d1c33e82cb0b2e030c39385d309163bdc1b083b5074e392c89c84b90eef57fc330947b0d1221942a6860d2bd21d1c9c5811b251204e4023842100ba18fc43c8776ac0719f42cb872709163bdc1b083b5074e392c25c9601952a2bcc9368a56abfb1d1c33e87272bfa18a437a86890916198454292272bfe580472584b9096e0e9cadf5601876a0ebc1b08431096557fe53f84bf150557f62cb87270e3e))) (q (ReplayFast.packedGroup 6 0x74c7855367a04a071c79747778eee2aa29a9d26b24ad4d3e9af9560a63b192c248526ba486579a1b8c07306e1494e2018415224148ae20d841308023e52913c1cf038a3af28c8ceef038e4002704c1c51c11404691593be9d2710742028e92a01f011c9f9500d8ac25582768c3b30df938a6393871f062e1bf2710c5510aae15748664e159c2a3874710840b1c51385670a8423081a3a4a70ace75081e39aa616c6110c7d3066307863e941f11546164a05985a115c50746af8c9e191c90d435fa52237d20aaca05183104fea9b8e388143396483f835520c101363578155009a04fc0f781fb1c2a028418580c306be3b42785c1c91c110d7ea838343044a0d8c2bb835f03a607247048cc103923af2768c6af02aa013409f81ef03f63854050830b0186541c1a183630aee0d7c5cd8ed11e161544786c1c720553c2e2a88f389da3089476881c717423eca768cec91743011c54c435f832616840de8ba10a8d02861af80a1077938ee0e4926a9c2b1abc13a928f08d604fc0aa804d0a7133060238bd497af011c2a88a988a733c5c0e99108814315dc70a80a0827f1abc04a809302aa013494781f703de07ec06680cf0a7204fa5eac557153300ac8c8819893ef0f24050491da016071483547fb838a423a2f4c1952ba504feab1838b044a09d413489f709be0ecc54c836508d61fec09f88ad198104fe4fb83b306ca11ac26f87270e3e17a45eb8e3b0dfe04fc314891d24222f5446b4e3b88d60a9411d891d1da11fee88495b11c761fec8564e3b839238ea660d18b198200641fc491d9502247446b4ed18bd2572c6a387332639013613a804c8c73183c31c4e918c4a574270ac3c907791dd611a8e90864b00d470e42fd8aae0662026c6af02aa4a3c24882fd2ab207bc0fd8539091610941a1822501861cb43ba830d06ba113419280b1016a5644ae2937501d644e4026432583de07ec0aa86af0186512c11289f72272137c1d283d1115a0fe400e9591009b01341928e151c7f38440e38e389c2b4eec66bccd7038e403266bc1c91da10c9666b83251c7e071c70a4cd7a01e071c785432580920c92026c04d0fb64eec5cdce41038e385a3edd011038e3c32026cff51d4643ac02683248eeb4e2c2cf83bc85fb07bc0fd86af02aa4a3c2488539091607dc04980cd019e02545cd848b2b8a1744ab187db05f90c9602e87730eea1d8c3d283250a3a06623edc735091657142e8935f115a1244227838b0aee0cc41ae80a100460ee4a2d8cd7097a489c15287db26a648343f187dd2c01489e9af88ad244d2f565408bd4a44f1c9c38f86ff0c5208941349227248207247ff52419cc2425c835802d284e363a913ca8124221f6c5ead2272b1d2e6e357928f019a07bc0fd85e906520f441d4938a8ff71554016882327ae1fea5ccc049008e3f4a54cc64f0ac91b263648a9c9423539c5084a81aa0a555209fc7270e3e1bfc09f86471a8d1abe13a86ae94f71d246804a5b83563d323edcaad17362aa45458a4b0e8a140c0d58851238250ba364c2a915191abe0fd81ef0a7207ec0fb86af2a7e1abc364816f01621c9c0f79591105605544fb84bd0fb657c453d49f78e4e1c7ca3747db8d9207dc357950502de02c439381ef2b2220ac0fd85d3097a1f6c3a585b52c0617fa3edc8ff252e2bea357c6c902de059c0ba80b1016602d406687db0e4e07bcac8882b03f64d7c4569599014607dc0aa871f26de11fc28c909f07e612f43578b9915561d0c92046af889e174c1348a5b054a1abc565874b05be1f8c3ee89f68d5f1abc3a582df0fd22204acf4a5b8e4e1c7c2e986ff0c522a0452d8a9785522a3a540ca9714b71abc3a582df0fce1f8c44b91c11502296c9298a9895031a249a7866115011abe3578b00952f57ac47f482b857a0a823edc1ef03f64d7cacc81f702aa174c8c58a9710561f6c5ea84912b6120ae248846b061e39e455c882b097a22845584a97a31607bc0fd935f115a56640fb81550e4e1c7c396936f213e0c3c2468df5089a57448c48a9723622f3254bd18b26be0c3c6fa953c93ef2a3c563926d149d1b2654b86c9049227da74bd60518b127de15e82a503f607dc2e98e9715524d9c4fb952aa6cf55549b3959c964b1d245925367aaaa2aac3a28b25153d3a5e38f872702aa1bf425e81fb03ee4d4c3f4888126ce4a5ca858e972b5a58129b3c1f703f612f49a987e911024d9c53d95ad8ba6567e2da95e6ab0f060ca9746c9952e07ec0fb86c92a7f54fca6dd4db13ef561c4fb553faaaa174ca9f8c092b3b3034acf85f8aa7f2aac3a18a9f0ba654fcaaad5ad155154fe5928aa88d931c9c38f81550dfe1c0c54b84e52aaa12f40fb86c92a165672364c6c9152e1c9c38f81550dfe1c0c27295552bfe54fab02ca1908de312ab01c885110e21643f685090eee495aaffc1fb1d2e07bcac095eb2be157de0e98ef2abeb072caf9c1d31dd957c656495ed958611a44db55eb8b6a072e78e908103964072a9fca9702aa07dc38f87270e0612f437f86292a0a54faad5cf17038e405aaaac14f047e4622364c7270e3e055437f8703152e139425e86290d9207bc0fb956327924a8c1b29505089e5554aced211241a2bf2aaac44f2a7d29ee5648a7b151d54fe13488af2b1d1a2e3a3868b05c94d9e47f920d15f52a5e36481fb03de055438f818d26de) (q (ReplayFast.packedGroup 6 0x540c9b740cb80ba33f499640c5818a055c065560d8e861f9c3f488971102583434656bb8a9e0d54a0d5203a4064772b2cc3af2cb1325e0dd807d192d5ae6239850aad6f176c680c7491a024daab5ac74925a24daab59c4a907e55abeb578f1ead633a4465352ff83064bfab57d0b5073a445ab56d0b1073a444ab55c59b070d5aa62a085330b9d5a9e1dd960707853d567aa904104563df2877c3ff082e3ca2805d10921de0e5c78b4c8b8b6a16dc6454f03832607aa767cecf2016071c78149418306061c4a0561d849a043aa1bc55b286e3062a94c7410b66587408142e18e820b843f395290fc95a9606d840f07d7183c1f545fb8daa1c4c2fd51a5a6d64694a9756a38cda1112419c84710655a8616c85ef0e6d5a7e2e28608ad375a742b185150a26058c3ac93c52d355a763a984dd0a255a6e25b871b0a25053626e8114829305340a4555daaba1b523fac7f509a95a6635c82fb09714c26248848b06524c22b4bce9122e95a560c68514ad270d74b445309a6120f52b48c14f0d820a7ab47c1690a315a362af8608ad1707dc4a656898ac60c3ab38c5ed066a0f5217dc2fb0abe59c2b43c1650a2905260a48022ad0b0df426f85bf0771582eb058546a61305d42265283879e0f443939308a13f053c94146bd8ea61374ae6909e8d731ae435e8546ad0717943da5681816a0f52b3fc03f062947d62ac91f4acfb0054010810cacf710c425392e50a7a0fcab3cc0eb09be0fd2b3bc7590a2559d62cc859b096559ce3418c66ace3166c2a3566f80660dbc4068304acdb181439b566b89ee13cc039859506e959a63a9936eaccf1d4c2895643ac96590cb285665844a043ab31c7570c1159863ab965f8cda1a7ab2ec0190219596e01f8814a6cf00ec9b3565980f600ec04d565780f6026ab2ac2371925594e23f91d486df13dc279836eaca313cc2789650a3eb102c18391f507cb13cc27a860f07c9593e00c91fa909f13cc27a840b0c1e593c42756518d96134ab27d1f507c9593627a84f10262100c23d9647104e20f203ac07500f61ed2b25c4f709e616441b6431f89ee13d418f436f80d60dbab24d1f52c8f13cc27a80db07cd59161b79643a2ba2122b20c3b50139578e17b830b2bc558fe3ad8512ac7b1d6c8d3563b80920c828efc59106e51dbe013805c81af17948ef933a81ab035c06a80d90edd4fe6ac093f90f6958e632186491a8d19be16b866f0e6d45be23b916ea6c302149b056378eb6179428c816707a958d600a801f01353d5611b822d1ea958ce6fe834b1c794ca6147932898834b0410e4c27988218d45b38631184d18d63178634ac63188430e8736ac5f19c439b8621089958b62b794d4ac570e6c6c748a391460a12b14c6170c2a1cdaaedc7472bb60b92b13c6b7054558960c382b705c53fa63a68fe8ac471c543464fe983163fa2b10c66b0cd2151ab0fc2e502ba1f9c3ca932aa697061c97f934aac3b1c4c36a561b8b3a34c29b9c18726e5586632f84630d194dce9b980c8ac2f047432f874705ca1f9c3ca8835112e36649b4840f0d11545608e84632a29585623f832906c557fe0fe80bf0be257fa995c181265548fe91f952eac271ad4358872509063374324951f065e46ea9b5c74926d558463a786fcac1f0ca49a3560d8e2a1802b05c01f070d018e3218cdc80c319b4225400180c6000403056098eb2121428956078b360e22b02c5790e6d53a6297853d29d1580e1df83bb2c03158418a5123880a107489154e98d6653a2affc70723e207aaa34c58328d256a2027c04f067557f60c382e2abe3061c3a58d6305c556a63a195a88f03225c3c055eba6e6031a345c1870d15579e86384092175511e2af94470b913ea630c83f2969b2eec15982a916992eee5dd8b568a773ea4867401b8a76006a5b7d5e716a20adc5b755e785660ae45ec55d78bb24d4aae9c5d9020557460559278ab9714b429a85c8ab8f0ce419f804f0f694cfe2d18380a56b16642e451d98e8647623efc7470316468c23892b48f830aa40d5874b0bb61f040f0815702b64cfa3e0c7c123821f7c3f1828502a6495a93ad42f258620243e341098eb245a2081c74b24ea0b7a001c1090006040aadac4bf154d32de2ad8cb6aad31d14ae3482b8d6e20aa98bc1812bad4be63a195b4a13f1ad484f52898d824be2943c5df250d324e015919498731d64ab44c3182464c5a1b5c2f506d520b606d882c941f572c5078c3908a230c253dca7b2a2531766498c5c8a0f1d142834c9398ae11d450d4c8599264a24afe8c84a5133cd49444a0fab96119c50755cb9846309c22d8c1ea84f49bca1381c71e393b3e0e981c91d9d567e0e8959eab5b167c1c04f0d9e1a3ce2acfc1d303923b32ac5d58b22e95676ace909d069642c2acec351068a4362ac7d0ad07363c5a832d41f20c9555678b90ef072242b2a9fcf131e8a10641ff8f98aa7b3bcc0e39004aa6f47c41dd552b827a48fc16e550b89a61fd642587f4aa0f0e3478755059e96071c75654e7838e3ffaa0fc55d0072507aa55c40f1df53ea6891840d1f5151be0e281cf1d9d4d9e03d83af013d38ee71d9366a1a743fc869834f1d01509e937901ca7e71d0c9ce53d7831a474a8c7c7492956463a5d8c11b023a2ec290bc749242e17fa935d26b2a5d49be0e4926e9db7073c76d538b8aa20d3c0248a989e17) (ReplayFast.packedGroup 6 0x1fac16880a9030e220c12b8160919f1d04afe88ba9197202496148c7898e2392461cfad03923f0a100c255032606ac1588fac821707dc13888d1040209c413b85330a8a194c010801502163d8431888ee8f8707e44764201918e09ac48081f9126623340c08277126a095405487c30402243a3e1c74304aa176c1688195032620c414e829b12561a840a084f3297d08064668277126a09540d591e10f861f5ca8e820104e223ea452d6a92be921a6464847511dd09fe46882ad11a90956467825503de22ea12ac255119e07b446b425584aa233c461827f114a06243a6886884ff0aa4467825504fe230e0f888ec84ff1d340c488a504fe21a694b9339294a113c47187eb101212f4ae895f12bae4a4c69f839f06320d8c48c427f914a0a944928905039e074497142559196233c452891f03e224b40f681ef1226230c12a82a5055224944854255830e1764ae881d326a5094e13f825304aa21a2bb7d10f2edb072480c576bac4e0b02b12c7412c495a7e3a8969eaed30e4c1cf8f0eaecf02ac9b957658bb249aabafc8e911ce12fc47248cb919e07bc465575b91da16cc4784d63830e1d2c6b1575785522352781c1872a5d24c6b5e848c9197233cbad81f1003e0054baf81ed012e232c0f889278a6615042e49756924b06540c9829b053a05bc3938f029197005400f8097114a1514010854109c24ba4b6b971b02fe058c0b3844f08fe3c0c8fd85d3029a0e241df85ab124a232c46b4925924a49ac48848cba4d6232c4989617124d5d8e26d8388aebf229400d975f2ec337d446d575f802a14cc18a575d830e575abadc8cf03de233cb1a81f12eb5229605f85f11e0520ce41988a4aeb7150429985cb2ead5d66b549426aeaf064ca13575583f6172aba9c18b26a5539ea738eecaea307ec04b574f8d4e4a92819d095045a40caba1c6b50e0152c639e85b30da93d860ca8f609063053cba145eb832a064c15e921e8a1717ac0f543c7830a11a4285431b8636207441883c70e2a52c2ba6c0ff14cd5d2e10a82a2ae93198408d87950fae225c09c951d0d1203e49b25747853e0a6c7e5c5a5190135f617b87571f951a5e34886970e6d148e2918d7cae5315bc2a88588aa7f1cb438f869e9e8b19ac2bd4f139e8a3c4ca9f9728ab3b2dac4578b509cf3567473c50b9882e100485c5745882610441fe90beae8706540c986c105455d0625d84b50d6a13b2b9fca6b056a2b9ab9ecd9105b941a6b9e8e53069e41a2b9ec349068e397a6b1cd632a5d48fe0c1923f1b315c5e2ac83069c3b387471148dd8e964d2a17bd71705ee2372b9dc82711215ce626588aeae63199cb984f0b8dea173a5cdcf0b17355cde39387008aeb00b42ba57358cc21a22842d06708164212b99c7250e01228e05592cc82a7054c45144a5859a1d0c252516f8e86160c8b7572f9df25cbc78a44a58bb21292957c1892a76023c957573187b254c277fceff1e46102c79b572f88163c7ab96c5ab254948ce1a7842e8a0f48cc28356b583125ad2b95c403217152e61fe8f729dfb1d049b9417382e61cda036cf211df9012e036804a801b003440b83749f4308cc1188fa0a39f1554a5c4575a39e017a0d3c575034d5ca67d0840d22390be639286fe85ef0be417b8360964b176c592572789824b5aa9fc44f2a7d5c960c480c6a66306249988508a42f176c90b4f539ea63d82b91c189242d5c861c790f09c133824706571f8bb217e2b8ec1d525cd476623891d8ae371214b6b5719a23e10347d1571785f20bdc6fa5715a232430420591289c3b10242028e1cae2717941e7571183da06fab87c1f1037d5c36a47919701e20452b85c62107e55c262419660885704743ca88351b32102421557078abe172a7b5cf6b046e426a258c73709625b2ab82c6ef0dc61cdab81d70308ee11c44f0570396d611d44eb5701a15a442c2118f88a70b0aac9c256ff8982132c56f4109831a0422057c185015d165e2cb85990e6d02be05785df10415bf6197958b8cf2562ab7dc6190cb13d6e7d0822d1eb554b6a9689c2adf341841cd8eeca7ff14bc9ff56f7ad7a5bd607a9174ade7137c08a56f182465b82b77c61907f15bb632186490a8d4c069808f6dadda3d8c20b8f6caddb106420d906cadd70b6405b808302f935863aa8d60add33df42098f769f575ba47cf84171f555ba620c842322593c868778f2108163cc2b73c1bf0376169414f56e58af219b41a056adad5a3c6ab71c3410a6a0e22b70c66d0891502e1d7940aadbf02d4058838487e30be4197812307e15b76308820c87e311241f88546adb700ccb6cc54f0ade3972b6bc75309c2144a416c403105933d62ae8cf4adab1794ade4d6f862235bc18756d38eb212049b7553b831254ea6dfc3551b7e363ab68c3292d0112be2578150ad9f457c2c456cd810a169c0df56cbac620fe2b64c5630cb1505ea0b87aaad8f186481cc4a707f13d4e1168233046e3d4a7b0cf61045608c481c4f619eda089c7b056c5a4a20312b61c097284d4fe60dd80b927f15b06297853d0cb1577e1a1830ea75f4ebcacdd59b2bbe2a2a105c41d270d067e3e5861101b2217c3b0819f04154a4e3f588090bb202ac94980ab0fd61fa43c28881018e327404485ab077d4b1e27e92c6ad7f4b0411156bd825219e4132550388860d020abc18d00f60f4c38f87350bda))))) (q (q (q (ReplayFast.packedGroup 6 0x954b5a92d10a12126424d81e303a6113c18c82550bb60b440ca87bf0bfe4b54442865d084e4d5408b825704ca112c47e41e383120954054874909e2176c16892e70f3a1dfc96d8429238221940f182570b15032645d86a5040a238c69f924b028a062412a80a90e92176c06487c7110a47840f1938d0c0215bc2a5820127a2204c40796b525a221343b3834b0a121364233858884030e4c1cb8d4281930954471818901521e1406380c90e922164284936b249634fc0358395069a1f0c22884d9109245748ef93d104011f0e05485db0f8621ec8e091e103c64f448ab91928f87176c9c6860123be455c9d24205917605140c486a50e9209542d992b101121b142fa8926828b051435288f10e7a042c1528255244216cc45a88d510fa20c444688e7118e4c9a0a2c25511761a940ec85f52b8a042c15285450042081416982bb0eaa23a447188d509f205140d588e724ea1ad426e83670e6e34dc259843323f5081612a86a50bea0812352c255117602a444188ed0d4a042c152801f032600543e188e911ae23543a69297253e20c448788df11e21714b6148838d4a23a447681f911c6042c1528255035650bc8e0924f11ad1a9647686a5003e064c00a80971106509a412c8250fda0b72441c01f002a025c3ad810b032a15040c986e50b8a1bec1c2851910b61af40b182a311be22ec08582a504aa064c0478ed30356241448192c912111a9645d891b0216007c00a81f9012e0b1441888d711c6064c937810b054a09540c388e70d4a23c446792610fd6126c46546a584aa177c27b810b054a0b444788741119e1a943f18865110609a4469491b83f2246a8a0c05122814a8639e86310daa4a8466a52eb8e364baa964c0ab030e023c94f8369018e1c34964877e84e71764139536da6da21729ddc0bd00454e160ae813ca6eb1be430c950123f947ae0c491ea888b111493d8671043d4c460298022a5bf1ad437f52c3a6ee51cc84f52b381fe46b622b811d2a2e0b728a3c09301a1200e0c08059235a56a22c6c03f228d162e40181a68a3b163428e858aa4a700a4a32522d8aee5812419c8332e610bde17b96eca4370bdcb4c51db85ee582a35cc2f70d71052617b8148a3770bdcb0951a585ee58828ccc2f72c7117a617b85e88d5f0bdc357517f85ee57e26a3c2f71a8d45f617b9374a1870bdc86150b985ee48b2803c2f724353ff617b917c9ff30bdc8ed4fbb85ee46627b0c2f72375049617b81248ba30bdc2e8402385ee008a2a3c2f70a8d3d2e23494ae9e93519c53a4edb832a08dc1158fba9d9b06547a44e578392074c75e494181b21844a2b49339f66071c7644907830654aa13fc27f120d05ce0b88172925b122c1b1492b830e0b92492c413217124860c296b8923f0e44b37418b8316469245cc1e71171246e163810a9233051cba549138e9a5752488c5792a05243631096b292031ad4aa6420b8ab2082a47dc18b128119a61db809c80c719a403148c980f24ca205dc2f703b2095405d48bd859e52fa45cc5a122fd22961a793ba90d3186472b47ef8836494a3e0c0bd2af51ec63a3947a850b151401091fb1e26246a13fc255124224449a08922828b051498842738b6a4d4a0a9c0b50f69044e04785b52399042e0a9810b02264a3c13f85330a82064c9c187b08227044c13f825503b20a1413881fc8227065446881930216487c46a827f022609cc0d5825484e706540c982731ff10a1645d81950326042c90f88d504aa007c00a809703560a1213fc1950326042c90f827f032a064c085921f04e25d5c46b41138042005408947b1aeaa57d23b5c75325651b6628c816504c91aae1138f3e82a7054c0ca81930216487c4808254840b07640fe4153832a064c085921f040a242c355815312051aae0ca81930216487c12a801f002a07dc04b88bd2b3e08040fc890c84e708ac7a5420584e606540c9810b243e23a410282a904fe09c446b4205832609540fd88ed1f5a176c45c81f711ae38cc99c87c1008e1f8c35686ab040a470405681e0840b064c0ca8ff91f5a4014719856f0aa200ac3cf88610ed61ec4102932c84e706540c9810b243e095400f8015012e567c0a988d711d222ec10088ed050a09fc13988ef10d24abc36c85c511bd1b660c98eda850b042c0c995f51d9a171404788de8403176c3a492df23c1054e0ca81930216487cbab8ffe821709540ca801f0326005408588f111f61b640a988a51192025cacf8913121e235c46a84930e82233c0d582010d4e1f8c3f28ff91d9a47043ee888d006250bc14286d51172238c0ad80df02861fbc1bb81e103363ff42ee800c9227042c46488a511f623c448988d704aa06ac46787e323821f74a17926d11ce351447149138db22352480c1ab11a9232636c825511aa06ac0fd88c8914b23ec0c993831149232647d88f10a6615040c985c9200e16cc47641538db223ec478810b04aa007c0c9801511ae23540d586a70f8223b40a997512b3d054e3538741270a054c95246d98db206540c9829d0e3620c447888c9097a497448748c9832a064c36c890111e20a7435088fb119207ecbad48c9a54a060c46446d9920223c43a0819503260a6c0b1829d0e361a8441888fb003e005404b88cf2b3e1f9444686d9097a1464487c8e7098623a2480c10b11ad23ee478810b056e235a441c7e32382) (ReplayFast.packedGroup 6 0x457441391df00120f9a69ec84108f134b611b8f649a3b08dc8484cd7916a087a431c233044e41423edccd70fb51e262d183888a570744884449985320702083c6b9097100be06d802f09321e2408343038aa6164417984950c1e218c29588110ed20c0a689c1d11a23073c7974d059eb608dc115905699f33e24115904499e3130c55b4ce58296051c0114ce188864bea665c083070d03468be80d099934db4a5d4cbfa5463a4265ec40f1d15145e3a984e10a2d32d62ae950c817702ec0f54cb386aa33d2657c54d2291325e11793bc988311240918110925f24bc6208f99083a3dca620c405080e3df2497c92f1f4930b635b82bb0e01306e2f287b50e0e552260bcc1b182e16dc61f4b35870a0e0c2d184b6958f157ca1c96c10c2a185c3e185c8808b01148a04a59808a48b23e1c0450f851a5e0228696941f01146204a0b808a5baa2cbc0450b2d12c602284b0940b0114b6549f9808a5c124e9c045192d273e02296be924f0114b50491b808a2962487c0452c5d24260228dbc91fb0114acb48f3808a58c246ac0452c5119be022866e919f011473f48b5808a4b0244dc04526b5224e0228892912b01147fc4885808a4682436c04522c51cde02291648e5f011439b417d808a05f236bc73b0dad1c860229631293911464fe845113f1198e38392fc8c6f01148a0833c8aff1534436863c8ad34d6446a442d8eb21204b2f43e18b3a06f40b5d6cd24b104ce1f086630859019e2348b86808b3324015813300ce3784022920502d60d0c33e92ba8267374c0998cc889fb184c10641338e5e19f409980671bc2011427dc02b257513e650284ef88a211a450543e39846307c22e8a0882670d5c6f0406f8a6e195a033c225021e347403382371bdd019e033806f07c63762033c4fb044a04cc65f8cbd046232d4074913d00ce32ca099c1330ad213ec11284ef00ce3474a368d6d231a33e2277c56909f213f411894751b0d04ce6f083570ad234f402284fb044a15442bf80f909de04cc31b858910d6452c6aa825103a235d231bc4f909fa48722bfcde106ae233c02284f909fa3474929921d2d9d15a66f782330ad115ae01594328ad313ec6af82371a2603a41128067227a338227fc01d038113ee0ff857f0ad615fc07c81ff00de376427c84fb291a22d2277c10f1a25127e120918c89334574413856887d71b1431b4303a3be00241f5426d8ab608b461642298b1e34c20bdc54f006e0c22037c4ff09321c840bd8d3d1bc20114136849f0c5222141c584ef045223cc6ce8caf19960bbc44c854f008e00b418187f10fe6506c8a58767030235546d28587023619840548743281a1a2406a889b112a1d840b091c100de4782479c4990e4209b424f836511f91cbe27c84fd1909126624f867d1bc201141368885071613e427e849915c22b7422e8d9d1b7e332a394c8f30aba4a34a864721893e2b92136c26d1a3a13fc6e984990262332224cc49f137509b607c817b04da221425e87290e42043c12684990e0513fe902869b02f5127e0bd849f07fa51b46e9449f82f648046e64499876a1cba0bdc7210e5212f413686fd02f6524c27f940b1aa6071c678426d84da2424573426d89f209b425f84c715fd09b627d84f915f21334579417b84da05ec6e69479093d09b62d58885097a1ca439084f909f613fc4848ae70e0217141528db915c22b4456f8ae309321764ba98aa305762a4c16684ff15a2176427c8ae10e9213f456e84ef25aa197c3338ae504da29fa484c4f909f64f2c5704905815617649424903806a4aea24fc49f1a3923f627c84fd141e11c422f8c7491e300448ac449b8306126a477c8570f065c92471c07903e206ea46acacf09862b1a45ac8b51a5a08b468848b5846e08ac6bc4885916a13ec44288d3958e12fc56148bb8a7a14c42e548b5916a36e41c68d97117622d46dc8395278e33c2468c77924a522d6a3188b4919f011c69e48cb8c4e151a463c00f288122ee45a8de9072636e245ac4fb09fe471ca4388b51b4e0e7c67248b587320e6c682488589f213ec441cae115921314579487dae5a182243dc2d509f21d4c35b922c90cb0c44187800f0a5a0cf2424c0ab257d203e26e925c8f93489c7d681c71d811f1e33395308f87181cb3647bf8b7a170c2a3464d8b7e171c8d246458c9a19142a346a58d4a273c23a8b348d4b119c23489d28bd711bc2348c6c888f060412e942d018d1116111821f04764a8a14fc4450246111a100c14f0d824a8c14f96cd2336427a064c8bb0402234412a80a90192042c15286a5057e17ac46b88d503561efcafe87e323821f740f0926d0e26239c94e814124be4a7c46f47bf8e8e09d447746a591e222ec352820104e22342352c6c502161a943df82c51062243a3dfc6a502160a9446b929711d11a9635280c9003e005404b8d4511ae239c0c3810b054a1efc46392608f7f064c93746a58d8a064cb1a9758869b0cfc6fa4201844a042c1a681f9058e0b043a88541003e03244188193032a589c0b791a70bca171410045098d6a537a26cd14b0ece35541289458893704746f84429ad7a09e2213cf9b22763dda1a6c25503b2042c12bc2e703f9081605491ea84030e1c3da4145822a0e22064c2550d4a051445d80c903c706243a487c881931a9445d88e3249634fc064814511760624352874909e2)) (q (ReplayFast.packedGroup 6 0x103c83157978e8e0b7abcac03d076652d2bb5d76b058d5e4e6728dd2af235804a6a53eda6ee0fdca6c4d7da7da19246be54a594b25292bc7c609234e4742bc5ce4b2f160efabc6c03d2a195e2eb6682a2a8c30e9ca3052b383064acabc4c72518615e1e2a68dd8a64f0cbc1989326896b052425a4d5f82e2357a76bc1cf038a3b5aadad5b5154500be204802eaf0b0ae453182b714ed35269db8d48af0702840e2813eaf030fdc78946458d261912bbfc2a914c1400e150814719ae0a72778d003038e3bc2bbec55f0ca1551e3609546a3230b5c092802302fa03c41324ed5a322073c0e28ed4aef7157cbb84d4999be071c6a45779803a4efa95cd2b9232928ae5158a2d098628ca322c5970c8952be72591bf23a652babbbc86d02195dd677c81c720115bfe5ee94b71895234eb7f88d2aee7035c99d801706815dc646a8650aeb3122c1b24dd58736375233ac6750af55d5e2a38bfd8cea2ff2baad023038e3caaba9cf1f038e407aba8c4e72d4d5d2e16a817ca00b07440e4900480b700ac02d4cf1957233c455f54d58e461cd430453e9839204fa57cc4bf15f140962b794d51aa93eb60e481d11f5939068128e409fff07240e88ffe989b1c749f44a15942a3132ba3c5350681083e16282c7041e0a8ab96c0392db13b660e481d31db138ce0e481d11c655c160e4901a9ddf3c740e790809a27344c7774ce599ca0b12b81c1d11dd95bee29685370ca15bb62978314a04b071473047fb8ff64092b75d01d038a4202b65c31d1f1d5b0e04a8022ad83139cb5fc2c7058a08eca6c4fb39f6607147e156b9a012072485955f5839238e254dd5f505632a6c54582b1155d5ace5ba8c5516a55aa62d2872e9a23344484756a194ea276423a8b74ad3306ec94e89d28533560c16a8def053248826f7c0451bde05f2a6fc4e525be13b2a5fd4bf05ae529c14694deacdf098c0be54bf85ae06f44e985a5297d439674c912b27164392aebc1bd037614bcaeb566d982a4a5c5e64637a94e560c16a8a592b060a3431b565f837e58e6297830eac6b14d40df4a9b85520adc54d5583837a06ec29a95829933235445a824e85730acc15c8aae98db16ec2e08f6128e92f2637285990b9d2ce664c8c6d17924b5c59c428183560a02b18cbcd1fd230523cbc11b0f2e0972b17c03f2c01498e85a92631ee152ce04094b2ac53091ca505621850e087429e8d30ac2711d45c0560b836a0a1cb02d35504c955ee21e872e98630b1cabd82c48a87150c1f88c308d1b1d0c3465543aa8626aaafec8d50cad1afe15186bb0d7d3e969b68fa4abf311b45c055d780220c4aaeac079013d571611d824701ed510658184c315e94e5616a872f110b2214a2050d1a07e434485e93e71b57164c6d547cf9b561f3c9ca55a58d760a8aaa6c7252a99493e92789d2ab2f469434f557b84760a8aab7c5970b91529e2d294a6aa9b16a49aa54d98d825362a98c12902f954ae92f859d2a9205f2a8bc55f27fe1722a86c8fd013d540e2e385bf26a953d60a3817d01da0a8a2a0c5410a66172294ec0172539537e0be94bf84c61cbaa57c0450681529e14781bc96ab23cc8fd40af96aa2c2c05789d499c310dc24543cb99c20f2c0be54a5808a0cfaa4ec8d50cae524e296867aa91b546455553cb8dce4f2aa43d51b07e551e62dd87510b821b94a3ad3550e5d51ce2968636a8db011419d546786c20d9424195bca8cb113cad2429fa3360a7aa31c41f125d516649784232429515e2cc94418d76151aa19d2c70cea151a228c45113762fc422e8bf497fb0cbc2bd445188a211a422b8bfc99fb33f402f542d88423c62784c34f1e1124ee0c2893aa4ef49dc15186bf8d7e151aa14d27705461b041f952c18a6a4b02a06c6b92add3dee7d38f7b06aa389a9e8c43307e53ca620684231e513aee479889b913647ea759ceaf1d76102c75953cb8de61cba522c5b714894ef69a39490a71b0a34162536d8832106c20a90caa6b7296419e535985820b1c3788cd72c4d4d5633b86730a8d4c9e35c92fb829212e296dc1c10a7a088a964c5a30e5d4b0629e867a9c530bdc71452bf8d261a6439750a19ce64e2c85052b18cf61cba94fc59d0a8d4a7600e812aa51b08b477152858df60b1a92fc28d010232a2927c28d02f948b637286f10e5d489e13c92218d2a1a743974ce180a23382834d0691dd94816a7a94a71ce60d1c73d52018b9e1ac42a351eb9cb247ac83f5069a0fa41dc7b2802f20f1417e047894a9cab41a472a905ea3d70d3c83751e18af63d828d0c59713f2173a8b2c36108720d928b1c4330cf5456633d89f8a2af459c8d850458d6e4112034c06500d1452603c974703753dde7bb8948a28339742e450738b2e151a828c4352e821392797cf2f20c141163258ff98e9e1bfa7ccca9d056e2afa271c8cf233a138a7becaa3056e2b9a7bbc2b712b93c2e2af8f0a9cab41cc1aa8e549ee7108c7adc23719e934b669690829e5f41f41c690769cff419c836840720c539768d288949be31ba446a4def88720cea6f4c54f1cb9378611b8ef49bb3011c2b794289ba7033c066817c9b9b158cb7d4dbd92a224dc07f89469b7315442ab8f389b4f05bc0ba80f69b3b3d8437e4d97ae0629d26c3c149096d0fee00c83fa9af31ae42594d7581da04aa6b6c6d10d9e445a6afc72b09710c762ad831c9aa7) (q (ReplayFast.packedGroup 6 0x12141b25855886e60babcfc6a1254953ce270979ea40b48140e494f2a02f19ac80b58539a7657946c55349856e4d22979d27d25e6548a215c42b0fcd5aa6b6683ba9c830adc4e346c3852a1b0a719ce331c8102f609380bcab7710c4ad14337a0c241dc1c79080817b02f419b53b9a7725aa4698407f80fe0e1a9dfd5bb277d61466f886dd14b25d8ac27c6b7058161367f48a9e9bd315ec9ca4523860a148c6f4584b831224da74bccf52165285650a8e9708d2119c50e49f397c62f7c23a89f2a3ef47dc2c3584991e60fca27cc00f067d0f8e27c83e2b08f29d4233846f13c16116060886cb0872b0c0478950b083112c508583f8ea61bec28946c38b4a1b0ac1ec46315b960ee076821ea93b52743975839849a195272ad20503a23952c1bd1fb26ed60d61988052b0670904a3f41b7836e07aaa15ce83221233047ef53fd9b4a4ff43d9808f285560c66498b1d963a3692a42c5f12909405e336833ea00344240e490168ff71fec0e881c920013c267848e12982b3cb47638c151c25521605f81eaa7eb06f4a4281ba982b1544649856f27e905560aa8c14b05f1cbc52c867aacbb003cb2e582d82ce142a50dca1b0b66287ac15c5b3148d60a6aab8dc301ce03946e9930aa9c353845f04d3d81da088a320c7f70d0634f2229c453145918ee2ec8c628a431904290863a9b1336240014737819a1cda8fccd3f015647e2a1cd7c32871609e03c982583ce5642c11cd4702a56086159920cb03f116423989deb03b16cc2fe581b8bb617e2c0cc0ed0441605e78b9815839e41eac09c46b1a2160466a383ceae7f13ac0a782b0ae5754bc17292f919352be62668af885572d3c1558b92a9735cfc5514d139a26308a89dc22b20593e9615a8c86884f44ec21384152971109e89d972b084d28aec088a2a9eeb3e947ba581188ba5fdac07c1cf1e7157deafb9096895b0f0c1de84ad0f115f0e29e97c2b01b08ac8244d1398aa2f42157cbbd055e302a688cd1103a6344a817d02f04563d92aecc2332bb15576317955cb0171544befc56f092d27ee4fd9507aa0e5f7ac04c41508263e425f6cf1b03a6444a5e0cbed164e301496b8bc0b00f16cc5fd57038836440a030c48300c13bbe77781d32e05567e2ad91348397567c0e55805851e0b0abf4d0b5045a40ea8edc5db0bb229422cfc59f23b60cacbf4580384be0a240be58018466089c82057ff88023beabfec0ed1ff95fee37486dd28e956f62f895bcaff34d8438355078736541abfbcc7b098631cabfac75926c61462bf9ccf5215905260a484baa4ef051c93b57f18d7212dab58c7310e461a7aaa6c72d2a993596b58848a81db03b46b248ff91fe2aaabf7d7a70b9948565fe8f6093eb1efc2f1857a925f4854497842113e95fb63ac87530ca95fae2af85970dba17225c4cb9113c611745c457e98b3e0e02bf3cb6b1fd22d4281cd2e50a7a40e2bded259232d5d2eadc861b298703c4076974b04394b262cf83869bf7530c6fd97bc8b3f167c96457e58f12474433757e3970231545ab57e1894e0fd2befcef9072a4292bead0b12faa43cabeec06321865ea244ac895245a042a033c45700cd5f6e2d285a1257d5f6637a9516af9b5f34b664cb7a1f6442c65b8f889d5f00e47574dfba98637ec20f9130afaf1d3c380547585ae51d2beac3911e355f4e55189bb15c65dfc52957d19f923b141c88fdaa83b0a4ca0e8222af9f0de41a057cda68e459abdac5a526525ed40e057cb899a2afa757c031006a3ababe4c727009a30c2be3c7250e361a7a960d2c10e5d518ea3183c2af8b101488e57a98e9e5ea240dc5db1035191634c8644af8714c42e457c185f60eeabdfcd4707a95ef68678421218d5e9e2af86e90b2e172a81ac04d24593da67b48231044e3d727b4d03504563da27a5c1851e95012e178804aaeff060cb9356178306585ab9ac2b32efd53963a39734a28f02c48a346238c465e9a9b1c03d29c920ee30d883a985b1d54616480f8ea6203a76dc03926c51efebde87be9d9b3b6c766491180a22442bdec1fb01915eee25383a50a5e0e1c00e853107f15d8e2e085bb03f603242a3400d85e60032215c45708555c9e2ed926aaa530adca94561788aa585a06ac2cf01a95bf6b7e927a920715bc48156e9a00e15ea98ad3150b0d4db62688afea3934d4457051578716455a860d1c922113e962088fa49eeb3dd49b696e89eeb430486284211ee9518ebb183bc9f4b105c7d250f1a10641842118f64a17f1ca485644ef88ca13ba846cc0b17be13445fa49fba1e23c641c890ae93eb1024a3190be93d71894a809196939727ec4f589fd13965c9c4fa4d6581e205f254acaa91aca2a52838cb5d13c22e4c5a7818305564a924f7ca4113fa5d3c4f7505da0ba3d9c11590309cb7423472d938b20e155763a0955cac6758cc682558fab1e4412bdcc70525be1392bdbc9c1157211b457057b5852a093aa2cc8f31af148962e8844897cb13345f243f180420fc290ad21528b248944975351a6a22b0c2668aceaf67133c2658bfaa17317043a890b91ec24b1abd8d0070e5d50cea19872eaf5f060c170c2b505c15eb66e797a8af5700ec04f57a9a34a565c36e872eaf4f0a2c10e57a581060e0abd1c619049d5e86abf82e4af3f1d44b4f85c52f3b1c9c381579b8ba621f2bccd0811dda0e7483050638846) (ReplayFast.packedGroup 6 0x173416b83cd2e6624bc0fe95312d7a09940ba889aaa630b5c82083f713d60794a9843cd85ae29d4c3798471502064404e88bb0b560f3458b96bd317e623c44d98c383ca3b521e6c1910b9a22ec1e65509811e251a1e6c26104be0b5c27286ef13f244a40f4904125460884c0c801d01e25d041e6838483d30b5c0f49509303107a60f49548b18300ec04c811090672d3c5c68b8710662d0ac5fd88d1e253bc629a867a96e727ec5b98b709daf3b5c7784bdb97b62f7a5bbd84716ee2772769c1cf038a3b4ac4ad60f09152c5e58b8b0b312a2d72944c71d251162f60c48962b177278cc0d89c8b17320ac1114e758ac20d925a2d45705412c1e583981b168939be73a8e6ea2ab003c8aa58b7acba0d027d0c0ed043534767d08d1ca0d314ec83c906916b63a062048f64846b384411a8e80b16b1254c59ca7514da52e2c58c40f1e2941de11b908297e71c4c0814495a0fa420c83b9079080e12545f943d1879e0f4438f97bcb15f1ff4853c013007e429aa2cd44b197e093a602cf431f1a3014af24f679eca41ec72c81311ecd30167c48f910d063e325ffcc0507b22ffa7b3c53b1ecd4df619585ed079d357e29b8d5f28b144a616b82610b2d446688c8a669ecf3964841937d1f81347668e8f66a233130453751038f6a0f442f6833e8bef440c21084071f0d00be7ed8f431d8a3f840178fdc885f118c32f811d0bee10ba87ed111286e43f25add10321fa103c7c54b4996922d6c59f883316b129b653689ad2c2e298a881cf91220610248884f9b9f3644a42079118a6fb156c9be58ad84f245d47884c418ce23102498c93104f1419e394906685170984145872e9ec73d8c11b906c93bf277c53a554585aa086a50ed54508e211cc50e58ab9b86512c91258a3b14629ca7a2cf45112940bea6e902f29b562a6169989ca8db3684a3658a78ea64972174c2e90ebd629654f89b715965dfc52758a39492298cbbf89acb1433dc47c683551c3d627ec0d8a4ab11329d431a957a92d325a44b350a39ee208dc85a4fd1a146464c7e857bd82ce146282cd0591375584ea2b9889042e0a8a817c8fb24d53d668178231044e3d626c4cd8900bd35968cd892e976b2ed493e8c94994f329cbde8d6496ef584c53a48ef96ee29c2281c8ef0a056276862943296ef2ddcc0d8b0eb1371d0c2ff47458e8a1a22262cab1156a131455b50b791e642daad2c1632b49570e6c895c2b13308f4b485301821e4c02c4bc7592b2d6256c0d8b5e9107234c4415893af662a7ac48c4c1156d461e21883f69e972d5ca5b8b80823f047c93e91871e95623e137988c97c352e49d78be1125d6236214848aad77398c84c96bb20d931fe9ff8c61ac0a09e25f9cc6113262fccbae8c7eb11752dc5e8588982da0a2413255a7ab4e62241a883571cd1622685883531d0d24fe23b845f127d621e12f8261052f0a5c0b9817ca7770f241b04bc1a3b617e24e5c8af178211d44e540b981724eea546c2a71519621688a90b506aa3a2ab9bc53b1c065702b93c71f2e6d2c5e7f48b912e4e2c5ac41c23d0c4d5cce38e9732a0234044a1e4335866a19d2bbcc3f323f65de4a8d5881a5121122c3fd1cb03d5570682695c0b0fb385427f8d551e8161eeb5e904122e95e8653a89dd17062df45ab93170e865e84a8a557b96c22e2cb0b89e492d324e44b1961712d142de90384a92af642dac3cc0870ba161deb5e917509b63a42c3ad0f306aa39f2c39ce1509fe61c61aa926285df0bbc17a90aab0df27745ab8cc91701277e22a846f13bd61b6882910b083a42b25b9cb7317c961ae7b08700a05b40b4116906caf8b2d7458b89e12efe2e4214bc17d052e6062ba2cae315462544bae8ad0824b0494132571588626122b85c21d1ea5544635a970aa4875834ac35215898e2ada867c55d0ab615448675123955e2c144e38af1ac2e2bc2862c727242942de47991fea12b55fca8a5085a2464212492cbcb1249421685d8407219d415e89890c70816447a749d085212939d67498e6b080e39d25bfcb8509862dfa5e5d7451796107485b4bcbae8a5f148624b8f897e13345c74b73a0ae2dcc25f8b7485570aac157c2af056a0a9c5e55121a48654ba7d2cfa517e9432e5ab88af17010aae1558b5c97c34a8c7488be0924b5c5449290cb07fe44825f0c29d05361884a804bdb97c25c7c5ed4be5a1fa444420590ae974f132c5f24a19943254445d3583d95fe131c57957a39c960452b6dc6b7141d551e0768cd6a987101c85554ab847a32fc4975057899613145c650419d224a8c8cb5033a0ae40ca431c22710c608cc2029040a487490c2fe509187e622b4c245059b07a2b92826c2332099415e119822720b140c68188233044e415a818d091045a40c2944c7250e5a1cc4a194ccb8b36332a911d4c3043d42de20390b6997f32fc9e04d2d94b2151a4e7ce912f460fe229dd5d91a5913fe29d92231f2e102c7bc44998102126214ac5a5052a13fc4e74f298d7212ea451cbd11826261461488a318393ace7598f2929563c1254bca97153d47de951928922ce053cb4882112a8d397e023856f23ed38ae72f8e2b2db6394ac34caa9056e2bfac33d3c10d823a42c32c5b70c7d618ea0f8d92b0c307247a64d719ae21e9aa4fc013293d617eaa4924eb0bb5364b66909eb0b73bb4c2cd05f1561390672089b2b0af)))) (q (q (ReplayFast.packedGroup 6 0xe9c616827103fa54140fe870705b216ac0c8902f277e0434c61886ca77f07f416c824f1daa167491894ad01da1b1496189cf196d40bea6d94dd205e176451085eb144e119c5114c2d879a07a41da85610d9e00bc064945923aa07b4616810f1daa32145bb93bf2f865782616d2a9185a52b2a2cc3cd03d21584367802f03fa09e4a2c9505adae14542e494ad305951661e68561076a07f408783a705b200bc0c88ed30b3a48c4a5696fd0d8a4b0c642891b196d28865108c631992319a961d2590d6a0dfc654512397ce2fdcb8f8bf4a0ef2bf458284c315ed1b3e1e683b103d30d94017c1e901920f342e3802f0ea613843808f612e664ba435b97272e86059c42d86cf06ba15ea367c1fd06c20cac0f594912c360eea0f4c1e9005e09c423f83cd044a0e2c1a181fd2b965f0c83b94ad061609a433d92c3141635e41e786cf22462b9a961c1e705b211fc1d5850d0e0e63141b098b7049d41de1e681e9005e11fc13881fd2b963b4c1da83af291641da956c3b71da541a67a08ba11c293cdea0f8ef8805f54140174d79a83e42d2505d41f215d23be0b6817530f100be47783cd005e07a4134848b06520cbc218949f2aae0edc1da892f049e0ebc2d580c9141635e424a8f7d0b7e151c55182131e470aa45494a0b875e0edc2d5852f0a62171c1118f7d25861252477c3cd005e0ed41b048cbae4e5592017c8cb091610940c881e9079a0d0c0fe81d904d2282c2b0835d061a0e9c477802e9d6f3adc79b840f1e4523be16c944b086a5164127859d24621894c3380532ff900be11280c9005e08f4b0388ee805f00bc83495252559282e245960f03220eec1b091650862282cb53937723e23b4a8f0ccbf0b3a5542465c3cd0762122c0f480c923c2093c6e18361065e10c421b97350b7e171c37188caae6b139c7699691195147861e6848b03d207f416c83b104d20d8421b91e1315e27e28f0c1fd05b21d7c8f056078b7e171cb9397330af63d84465550584e207a2956c1cf1e0d498e7f0952521ad478676981e731890f3ea0f906083d30f341c58343079e11fc0f4885b09b60ec4270810f2f860fcc29d8a6b07a3507c93141e9879e11fc1e680c903d215841d8835d074e0f44a6992ad0b7e5c9cb99875323c251d2956c5ab2f864ad4a8d83f3316a0cb6087853a83d30f3c1e680c929a607a427092e90b7e171cb9387532e860594a3a86b70d623d849b88221003a527cb0341e9821e5f0c1e7847f079a07a41db949f23f624bc9568a6b2f863d4c1968220a55b522c1d795cb267a41de38391e2865b0cb438d871f054205bc6d8432dab9614640b192ad2a0907a61e7847f29a607a419698b321060d84c4483192f410cb61e683bb01923d4c1fb907723e20854020832caa0b07f4c3f836083d30f3c23f94d30a1a143c0f4829794ea29b453541e9af860b5c7a982612252097c83b81e9052e07f283bc2b920ee54121e7c10f079d581eb53832b06c10ab6b9a82ad15154c2619683ba97b752140fe46efb04a1cba196d1f1010a5b349bb960700460cb49a343cf889e0f342d586ef07620d741d393092e4e0f3c5ed8f5314e229cc534984b2e3d2f6e5ed827905a61d546168a0ea6130f3437783b50ac223bea568ed28ddf0f3406493090dde23bc2e397270eaa1c047b08bfd091523be98488ef09165f0c98495e184d60b4c0f682eb1ea6466c10f821d3076007400c80f102464cec06082a10e4a5782377c6ef261223be2d5844f03da23ba377c48b079a4c2416980c930de16fc2e386ef0dc650ccafdc1ed2bf561bebe184e704d607b47a9820104394efe16985bf2e4e1d54c4e48ef94e229cc4778a48a6134c2429d8a75091661bcadf892ea613113c1e684bd076e122c29d97e306c210c48788ffd839e3aca653c2b315512f6e653848a879b3ff491d8365079a09c45ed847f28221734ba18ffd1b865aacb2e923b23c61c1c0fe4bdb879a09c4540809d1ffa48ec22785cd117616ac1b0939731765c9cb9993bf13f64c245ed8fe915914efe91d93bf06c162ee45d9397013a13946e193bf213e32a476953bf9b864efa853c59d29da4aa27fed8bf06ca0f341349411117617347fe875308fe19ecc5d85610ffa172c85382d50b2d631614a872eb17722ec1e6826928223ff423f867b0b9a5d0c3a9827103fa0b641278361013a5fe41a0801924521cbcc57c1e71da55fe6bfc94849ffb0f347fe8561279a558413882690b9a22ec0fe81eb02de20acc574ffd960e4edc1e6824f04e209a445d85cd03fa07941b0809d03220104076822324523ff41498044b0371bbc371985513f15c46c3f81fc91df176cc2585f8879b043c1e6429783ca0a5a1e6c5cd079a0b4c45d88ef031e09ac0f68b072a9316749549549307653b2583c09d1da523beb8883cd0b5609ac53a81ed14d629c45bb984b317623bc58384cb318a48d4c0d9542b0970614c2558c9843e087407891f2b18f29c423a89acb18b25b49578b18ae230f3445d85cd1ea609ac10f821d003a03c48f9859d2e210f361e698bf8ac20274a98d3cd1da73b4ca7343cd9176173429d83cd14d654c413c5847ae6a298aa98d743308e54c2ba1c75309ba5d0aa98ca752a625af41f958478ea6611c49787010d6a3a42c23c4dd308d3bae67a8eeab08f29d474895319e2611fc53643cd84f229d4c3781911176) (q (ReplayFast.packedGroup 6 0x5eb439d84f50cbe54542ef82d10f8620d43508866855f0aac1b083650c0e18140fc82af2eb20cbcc4682790f7e0b5c45a44d1968e49f45c544cb8586566c7a988b51a76364cb968d8a89930b0cb85442b9c2a00acaa842af83e2032430286070556170c1b28361091610dc197939525521efc0fc8343055e092c123823d2a8a1cacc148ed2855f08941c582c530c63262155c36106320d9422786070c0a07c40fc85ab06865064a0382ab04de09d4c2b84830d365dcc26484bd099e138c47d86a708560abc07c93970cb6218c16e87e70f2a20d450c84d1176910ae26684cb2346314c2158a1e8d4f138ca8c850289c74234bd98ba717b9132634d86950cfa113c26488fb18aa138c281887d18aa0b0c10e959b1ea60b744f780f90fce2ec49394503945a31d46438bab25364d32271c5f52fc61a9c27193ed07e650a2264c6950d36113c28184c90f9221f627193ed07e62f923e4c2c32e6d13264b88bf516462fec2648bdc8a072d845ae8b5312c62c2c264c73f011e02a428142aba80e50641b0836503e207e42fa83431b564cbc86782ab29a611fc1289773099212f4163809d17c21f22264d41903e20d841b282ab08fe5dcc6d581f909920b1c04e8ed6899316ac0fc86050c0e0d942278361063236ac70482ab08fe21f426494d3280e4cbc770487d899224f415982dd0fce20d44b482e110fa28c463c871126fd25a66468a332a2a31ea264ca7512d21d1c0c382e50fce1f9441a888d1c066224abd94550e221322701cb7d2a2a2772157c92f23360fcc7a993ed05850aae70494071b564cbc8678365089e0d84303860503f216ac1a18279311a122c47d825105ae19e421887c30d420aac8e488fb17ca31545c08fa524190aae2fa84bd09c631541558e03055e38ac9064e09a80e36ac99790cf28320d841b281f103f217d41a18e0929a611fc12897731dd60b1c04e8be10f923b5a775c1f906c20c646d583651c1211fc217863129a6501c99786070c0a3b86087850f05ae094423f90cf0bea0d0c715971507ee581c7a94e2b9e8213fcb16987c8c6329d44ea8b6116b26224b05442f96ae2fe45fd8bf113761cec318842e9c13501c6d5932f06ca113c1b081f103f23b845d3848b086213b45f247c98f925be4a9e856f0b0e21ac8a5932d1c563822749cf1f046e3ac26d5d40706ca113c1b086070c0a07c40fc834304d25df46d59397048e3bec23f8437259a3bac957809d23923bfc0e78e92a55f181c302809d255d3baec168eeb013a0adc7f496f918954b36a03977d1dc202749578be5174f2e9c84652af89c64aa47694efba8325dccac48ed29dd708942d597ad127a60b43e182b72f3d36aea03977d04d208941b2844f06c207c40fc83431b560ca423f8431086e3bac77d892f1dc23fa44ca8c872bba4b346254efb854a501cbbe85f50b5612f404e91392aa25eb477087c311f6315435095e09dd7501cbbe82250c0e181412784ed125e5eb42cb98c51dd646e4770982d056e3cbcb7f4ee19dc225ea775d1c91dad3b865fa8bf916464abc5ee4daba8325dcca038225219e5ff404e91391dd608ec16296bf04f60fcc497984319ea06647828ee11b563bea775c09d044a093ca558f7d30863baabfed4192ee60274bfe582d927a32344cc8a33175e1d1cba487e7125524f60c18187127955468679550affb3b4cbefd6bf09d524ee0c4893aa54b0adc95257ad99ea364a4b8c97112f5551619784310c4e1efa66bd54519ad5d3e24598a904f134b62cb8d2cae6b258c62a896aa1470e2c1db91392e5a428caf25429a19e39bc0159429033135e66bc96d5941610742108f70a0e70b9c0f44eaf91063b5a24bd0cf2faa3abc24b4991993219ec8394971932a25c44c8966fa536468ab05c73b085d581e23f875b058a0b5cb5f814f0b3a0114b6a919d246259ba906d20d2bc34a9464355afa93e555aaa8c4ff2fbe3d02a82c59930aa165a9b6c8f3305d4c96b5f84e88cef19dc49350718b2a371a22ecb8b08ba2e4a5a7cd9113651a9e8388b930d4e2d3a7c5cf8b221a45cc82352f185ee46944935119a23229c2369c4c712a915a657a8ae3098e2c0a264c73b0da512dea5b9892896762f45ae43858ad22b2457f84c915e5020e25b8d870966020c9788384a39347249a8936d15912de69928b0496e32d4c94b8b74899f133c5c08b9309a22dd2267c4cf16e213345bc44cf8996133c5c242ab98aa0aaaa2cd11108363e2aa14c7a50ece147482bd08520ad50763a1873d1609369e0f58da701754a7ead78afa89832aa42608aa6a4ef491444146d98db2623a5c7c779000a017a5c6cdc3308a0432436c86d171e2e4c2638b8c97c3043c5f042ab97262d745a782ab2e9d31b616b8c6c86070e4c18149058e7a24127bac44f1ee9039e073810c884f113c2134c2d810250722f6c02124ed0cd61fb8c2c836f17b419a40b7816e06da6b0c2bb1ac138a60c9929e859b14dc7144253859a094a9dfc74f2f594a867ba9700833f08bc0cf45438a62150a828c16d20a131b63a88c6ca437064cb054303880e0c0a8b6c46322d942fe15a92a0928308bc4a0502f8abe486a1e5c731079530b6079942895f35f0c95a875f25611e463c88af9307918ee31d810296ff17542eb885e90db2dfc5c046cfb04a63121e6d86d217d07a6367802f079a07a42b083b5061a) (ReplayFast.packedGroup 6 0x545c16995fb1be1132ec1f91d5058d047e1b2811f0556020c064847f03d20b9ca6982d709961d4c37286fb0582043c28c816506c20c6452c81fd0b3e140c49783f71b3629b453a4503821e0b0428197a08b3f1b942df85c728ea151c90d956c8a071bec37288bb158602744fd84e32a965212271d7792021134617382c6823f0d94265808303d21bec152836120e607f422782ab0b56122cb078431023e043c49744cb8556132c163808303d1132e041907289933f9c11b8f42896713245af8b5d096617e2264cfe902062e42261cec3038e3eba24bcb8516ae0adc7a5442fa062196c68e43e1b00240b21e8d4111176558433d922c855f52dc31d42ab81060324138826904ea0aac157855f0dd21b7432381fd06ca0d8416c90c330aa34b2168c32930210abe155808304ea09c4112834303d20a9437886e5057a1bec12382af0a32144c0b4847f06c257fc52c834100320b4449791fb11760e2c6bc42d18b565d12157c08304ea07a412382ab0df60af415282710b560d941b095ff089e122c08f8431125d0aae04182752f865df41b2808304ea07a412382ab04d209c41128343089e11fc0fe8361055e0c6415285cd2b965f0ca4a82d11a8a0fcc4978aa315ca5cf43f388350f910b461a080170032522cc1b96a6855f572c8e582d9054a17341c597c30b560eac287870711360f44ba242ab86ca020c13a81e9048e0a9413885ab089e122c0fe83612c1e10c4155892f023f047c47d893b17e90aae2e683ab292a139cadf909e823f534489194b714425d744ca4083819207e4302836506c2047c04182ab09060cbc63682788557020c08f85c10b76181c30285f50686032415582af04a25feca3a90cf2a22043c71542af8556020c08f85c506ca18140fc85f506860abc33e869b0d2a433c46782d107c2630498f95c10df648b46c98039085e0c143f987670a3a37fc20e8e04885f3754676442b8cfa39744fc8567206639bc84288631b7e40b21f0c2c10a750b4608786050d2a233c34d867d0bea10aca8892211b2600e4160984730a50aae041811f0b8216ec2e2836106ca181c30281f103f216ac06482d105ae09bcbfd8c6d28f24d54a3a89f9091621ec1959743267e14645a68f2f02fe0aac5ee42d18106047c2e28365089e181c30281f103f217d41a194d3055e19f434d8695219e233c9548b4d1e960b44c60931f2b8248b46c98039060e1fcc3b3851d07af33fc0e38d5885a30b047a98cd7141e02646a442af86ca07e404194d3023e17042dd86070c0a0324ba74083823e17041b083650c0a17d41a180c9044a020c19790b9086210dc86297631b2600e4bd6864731065542041c27504d2089408f85bb0b8a0d841b286070c0a07c40fc85f50686122c04e808305a20abc123823d1b865d0ca76838707ae2a5c1e743d7a19e5f5458f81990f4a1d9c2c3856f2fa10b462dd85c51e165a3cc2842af844a10aca8883f7049e1bec28c816926d9020e08f85c504ea027413482250c0e18140f881f906865eb45518083048e08f48538cf528de4182155c98b16562f140549843266d020e1b098510b8a0d94245809d0b8216ec18c844f0bea032402082ab054a1b9415e86fb245a5cf4c17861d0fce1f8c04188350fba0abc353927d17590abe5988bc724da31ca155c09d044a0d0c0648c9913225d0c2b385790b3e125c561411f86c20c641b2844f0c0e18140fc85f506860aac157826f04ea615c241811f11f60b441eb83e11fd2290464a82b325650f865c984d12afe468a1ebcc87175e59bc63d42d18d2a1a6c33e838b089e1d0417287e70fd620d442c82d12a46043c21784e307ae2d0c3e38b8685a3113c168850318aa130c1f0919d021e132c26443e190fa5fda168cb7d24fa2d0208fc365055e120cc2b827504de0d8418c844f03f20b445b08bfb18022e8c605811f14050b461b282af0d2a1a6c241985704ea09bc33e82ab06c20c6422786070c0a07e42fa834305a20f8408784e3885e466c7a993ad05864674c24442f925e3d0485184fe87c32d7459f8b5909664bca168cbf117ea2e7449d873f25c249f2157c2ab0b8616f41b0831906ca181c30281f90bea0d0c06482af08fe0b4432a94d3058e043c867825126aa51d41f084e31c5652e4217973d2afe25a2271c3f7121a1b62217c5f5058e043c12883e11b221d0417287e7106a113c2d58ae505c2380a1f0c655219e10bc3188e2b07ee3d4a168c2ab055e0d9423f8361089e07c41a182d10c4209a411285c307160c64303860503e207e42fa84e312c60f8429b97730bbd0f86112865108560fdc1f9824f09b60f84b5f4963b05a32344b482a52afe570a271cd91044a0e2c18c86070c0a07c40fc85f50b56138c29b97730bbe1d0417287e7106a09a411297ad1efa22d464c94952d7e1aec15181630a3212f49308c7310fb49f45d444e384d208942e185f50f7e19442bc84e31b221d0417287e7106a0c6457287c995ba1a9e93e951513d10b460f882d10c43091c6e1930b26763b4a168c2ab055e0d9423f838b06c207c40fc83430c420b445574621844a181c30285f50a6e5dcc55185df8bbe618cbbd45df844a10ac31288f30c42093c0b88c3085a308942e183610632181c30281f103f217d41a187bf0ca20cac2bc82d109c710ac1fb83f3049e4674a4a42d197f22fc45f38b231376))) (q (ReplayFast.packedGroup 6 0x300e1a78f06978308949488b38977b07ec2e6822501862f1c5c58c1718b6286c5be970508e63fa40c286cb0fc2303a59cc1fb0b9a030c6fa8c1717152c2e7188ff527163f5a47dc1fb161623ea597c01d042232a24f9d891157123c60fd8acd1562160c62e44c197822cbc55444a5950207ec71589ed098223c44e58b39165e2fac5de84a5180523c60fd88f1252e27ca260ca81098207ecc524e2baeaa38ac94f84c1a3b64d4c2604e2bb09a23c2597d5d326a6176c5974be3a69e488230ec1fb1eea536c50a861d29b92dce3f08b73030a27c42c18a0096e730242c18bd2964f3fa457d8b730b062ae23f0c7e10b0658c45e98b2516411f865f18b27164a30221acc5832b521f841ac4d2184be3482701d6bd02523486520817c8dff1d4c91486fe99ab07ec5a88b6313ae2db45b2818304e52c2e0fd97c5115e27545858185242d311671e888f1bfa54cc2b6804900ba1544b674bb39c062cb67d58cf4942f43945d98d2103a63c224f6c1fb18ba2bec94f89ca939b27cc66a87e3159a470459694a913da285c9a089cc965b3114a178b2c9c4705aca6c4bb3a1ca155c0e98ec71742384a5b9cfe926852c0e0fd94411606301c5d986cb28a522965b9817c8fb71f6c31d88a5173529162db85b51605286e0fd8a4503f6286a704d4a7249e4a74c1292c1037d38162e880791861380e85090cc9bff305c7b54dd58cda33726e3c5b52d652e465af929717210aa654882a9154136ae48095cb020d362e28697149af31744ad94d6580525e1a6acc48b2b7e1242696c4351135339637393cb244233823b2c0d90ec91b0e45a86c30e5d1d9617880490ec90fee1fd8340993754fc34f8cd700325b9264ac5090f121bf230ec273144110f621e85790c3a19ea648d5b3089a0fbc0114c8da94616225e1c1d31fc92d2e5e88bc305522be200dd1d3003603423dbcb0d16da2d2c5a887b716c5321e38f87270dfd31ee8708e8f223e3e54827822b271531e645d941122b1116e6cd845a97ef601c5fb4c739b36432a62bc7110d0d2f760fd80c3182e3e645ee4c538d923e6435b8c378ea61bfa611cf212ffd2eae52c833e95f330945e88af91755304eb5e937106812a365328a8d1539302e4418bc6980302c4b6f8b350a5e14f49f8468da4321a325f0c08917c12fee29d8b5897c34a440d78dd297bf622c6114bdd9cc2425c9c59074978f4434742938b21ad2f1664091490a7a488a5dad24723de1ed42968338975f2ebc5c54bb1a2060cea5d7cb7d2ede101c0e490149757574c60e4ba9881e101c7d18e2327163e025d3d7851ea6487cc234a1fab66287a5d1c1c9204d2e765c98b9d226a10847d34b9d8aa22e742108a991c4d2e76753938b21d92e4e74f90e7271644ba5c5d0db1d124e2c8894b7d8392407a5b9d5b319c92d867ff908096b341fc72c938b20dd2d362b1967e968f37d48f593630e0a5e125a2d75f2d86220a5a1c10b16892cc65f28ac2965740fc7e790bd0ade371a591cb9b1d9e0d5431d4af9982616d4612406f8a5a01ba536c6b52a350a4e55c94b71539020604080ed05264b6a520c08105261e34c0c4a338ac648ba157c1fb0db217dc1574a2da5121132157d4d1055e2a8a456c0ed1159287eab991909433089c1198e509417457c0004a038d9247f47cc48f985662a7247ace8b045a391a22dc8f511f2116ca5b49fda14e52b2456d83b115a335a1a2c7db1c760d1476749ef83ee0b1a4f4c1bb037a005cba3499183d65214ad1498b9c9646fca36497192e23c0479c83991e6525c64b890cd073644ba4b8c39f073a431a4b1c7250e365faa156c2ad308d23de15b8b0488b729d447b845b11f124ee7508bd5226523ee5af88af172123c65ef8c572ba63112463c5832c1922562e688bb279a62e243ec561279918ee76c8f0c87a30f4431d486383320bf4acf47c9ae0a444a3e3ce8b046e387a3c5cea5046e389239fc17d01da30b236ccf19038e406231dd5652b962be222fcc371922117c64d46318b9a316cc3490928c4314042608a9e8c2b20d49bc95148bbf23ec49d449591f612540c0897c8a0705d407b80b88967072476e44978af20d0224ac8fb127627f2215c1c91ff50f863ff878a85570e2c276429f8bc62ff208fd27b053d020e2d5834301060aac08f826f04ee0d941b094d3089e120c34a869b07c24e640fe842b245a0a9437d85d32b7a17c400c9181092a0e2c24b892f07ee366c6bc4497854a5d1224ac5ab1176087c6cd84b28857047c1b286950d3a020c1f093990b2e1a6c241826f055609dca6983610cfa16ac1a180c9092e5c9c38086b10d6e1ad4a8895ff043a140c1c585c7112a159c19985df11e25b8c24a8e6f085613ec8428a0a892b2d3424a45df925e3d4c5a683ce8a0750448f19011118e57045b9449784ee07f49cc89f903ce56f495688c71da50f8608f827705560b1c04182ab023e0d841b284832b961734be1869b089e09bc13b94d3068607f4281849707c2196c6b243e18716177c9cb91810682496c30a903307c2218c20e90828c2b507c43690ae8bbf0e2c7a98d78892f5f0c24b95c10cb614ea281c38b076e0eac38383410032597410f8f531e6e073c1e7411f86ca047c04182ab2a2e1ba4bec855f0a06216c32b922f29a6185436c4503823e0aac2af848b245e10a4041811f0abe0aac24586570a7a) (q (ReplayFast.packedGroup 6 0x66c5ce45f7955e0b7c3f191c1285e29722b4c5b30ad112be0618b8b1546155c25785f717322a622fbce471c3e241c8b944afa0923f8c87f956b21b112967459115069e437224bc3a90766497438d82c524b20ed404a81fb018630c40b6849706ba11fc45288ed11ca12bc2d984a5172512be49a8929119a585c48b44a5898e239a24bc09507660b141d4925924ba1c7c3da816d0e3653d439c83b501260a9406183150a6214cca808023114a010c18c816b156a2af455f862f242a24ea0b5c1fb02d50f4656d84c715a905ae3e4807515460b7c3f587e9101222041e8858302d6319a1e8cb33250e31921e5cba3225d05ae2ec92871a822cf203ac5f716b5006e0f7824f04e209d4112801b097a05ac1e895a706ca0f4c37d82bd009a59a403a83cb27f2509a1e5c2a5284e455cb364075ab4e0d941e986e727961bcc37d84bd019e5634a1f93ab092e5a0403a8153095e0f2a24bd5a706ca0f4cb3482a503f6030c9ad8bb3285659b4b828b7d0b6a43221e9d0cf03f6030c2e68c17165a18721e8c16b003607bc12783d10df601342b283d30082110402693cb0de61bec13a8269031a203c9eb92ed086a02c41c191b116462ac41b0847f0af252ba1e9c6e7009a4f2c15e86f30df64e0cac693ab07a611069e58d9f19ca0d821e9c04d04ea09a440784412d020f4c21b982f0a7a46ba220c275238e16a4a19848d092e0d821e8c16b003607bc127827104ea09a41e8844109d9110e21a9426888301040c6850d2fbe10d672595590326529cc2f88b901a214d429e872f22c657121e8c4ed0a1a0b1406783d109d611fcc2e814f086a2f820b5c01b03de093c138827504d208940b584a50df60af402693cb0dce59a422086fb27ea509a220c2a50186033401e94b5248e5634a1f84c10f6a04ac220844309762e2c31089ed039216d44e64621ab6250aa252c24f094a13b4aac822526de4f5c38e84b7068644e40fd85cd01863014a158bed1a961a0c20d8ae4898b2ef41cb8e1119823b1225bc865089628440fd85cd018656c460b90e4894b00f4a5a93832b1a50fc26095d502563814992871b26dd05ae00d81ef049e09c413a8269018605ac1ae84a50df60af402693cb0dce12dc24584e5084a10ec21984c12272392c25d97cd0fb5130601e94b51ba512de0c6847f2d32509c8bc9493062d1296276824f031a11fc28683d12ab20b1427594d930ba1b04c2f88b911e63bc439743d1819a3824bef416b84ea030c9b183111b5249a4187848d227200449eb852f084a21940df87da803707bc138827504d212dc00d816b07a20d94227824f314e2a0415281fb1ab2122c49783292dfe53442da84c087a3093c15e84c51c960d741a198a7057a0a9411281fb0c4216ac81a92a90ac20f4432e843d0652045425246219c96629c0618621110649143f0d6cd284d18868868e8517ae3f82262d8a7275600f492394b5248a220c9e3976e82d7006cc53827502d613146d495a708d6563c55844c582d6006c12782bd03de575c3f0416b849e006c13898a7054a09d49488da92b4e11acb808bde803712dc0f7824f04e209d4134822503f6173400d84c50c42229c1b288f11ab205ac59848f19c9655640c6925d08fe1c6ca578c310a6a617a310d13906860d74310416b858a23c40b588828c435a540fd85cd0186188462d8e8922262f5c7f246218c424d44a2c91048c43301431091051d0a04c47c54621b1264d5c6648b78898b0d0c0fd85cd044a030c2628621219e0d946ac892f23922b0c57185b511a50146028812a8c431314127803d2baa1882478d6bf1105234e74f8ba11fe118860fd85cd2d7e18841c28c5b221d1886b5f88d32edd13161a1969508fe0d74262461d9f9e2e8473944c5849e089406780cd03f61734162958d287e04ac6e9924f029e0fd44978e9719165dbc6278b7c803712dc0f7824f04e2131430e80410c42392caac818d2d2a262c00d84312b8918761278271098a12dc0f7861d0c430b140fd85cd284e5b3492c8385221e074c78c461da7ae2192262c24f096e4a440fd85cd03de09c413a8225098a36a4ad38c1708d64422262c0cf019a07ec92e96950e3e4a4426283d32d9a1874a5a800f2d7e46bc29a833f086224bc55a813f03925f4a30ecdd308721232262d695252207ec2e68def296a4e3400796bf2d720cecbb797a5086213144979875071a1ca225bc1ef049e09c413a8225096e18741b0862103f623c4be694270ac246a2478c0c3178e392cc5392768c43629c061803d248e52d49228c0a8c3b0134b4082bd044a1874aeb86210fc349a4a13461db14e0134b408a81054a37d424881fb0c3a5c0457c4621a756030cc5381fb178e2a04981803d248e2e2ca5a92452e0a18844f685b511e1188659386210fc2301a25bc1ef049e09c413a8269044a2ce41b08baf1c960d8c227834303f6173415280c3178e2e2c25b8c5b27ae4bb423f8c012ed22a7c50d8ba5120e2e645ea4baf844a0334067803d2baa0d8c22781fb0b9a030c5e38b8b175e316c5be8fe90d9653842da8c0e975f030c0fd85cd17162f1c01e83630686497423f871f0ffa5a0429785312372226c5de839316fa2ebc6274bbd9fb6330473e4b39849e089459c8bc117791dd63ba8e16977b0b1411280c3178e31745de816b0709317672592ed24ba1c6c61896392461) (ReplayFast.packedGroup 6 0x9d409f8491091606e42208361078610dc81a41b9a51e12441a1824f044a030c1ae81b90df62fb46a58b8b052315340e9844283734a3c248835d0616122c212804d1c9644e412782bd044a030c0dc86f10dca40d42df92a9074e12e4219989d2ebe09fc63d8eb71752071c81441b9877e5b343ed416b8fc20efa09fc24f022e006c947804d057a07bc13a8225275604fc6ac849109161104497834306c210dc81a8cf52d7104fe1278117057a07bc9d5801b089e09c49478275044a0ed41d483b30922122c1ae9213012a024c94780c32ede2e2c5be813f120205b4648816b1fd2235a0b5c2551246242c2108a5a827f5d7c2e88dd3089a03cc0a84117803607bc138827504d2045c09f816a833f0d940b9d5a708d6066a0b5c38b049e089406182c502d6433c1b295a7033611ac725955926de4f5c976871d0e3602c40b996350545066ea0f8fcd174239b20b5c24f058a556411281fb02d61d7c0cf8c85033611acb6084e7061a0d8c198819330ba0fbc1f680230372578a0cdcc8503f6392c0cd9559077e5e2c2d187250e4e112c224846b09620c2c1f8419f83f6392c16285390337572c2b08541295a1afa0b5c2c504f6392caac913901860634b4a936f27ae4bb41d883a50e3a1c6c151819330be163c29a816b02e60d0c18680d101a617dc0cd8551232a074c3d187cb033e3fdc5d08ea6833f1a0cb6e95e51f71066e0e9886321f2416c89a8ff51f4e1e8c179806b0ab6067a0b9d593308105ae061816b068650aa0b5d593142d04fe12782a503f603340678093012a0b1409f83652b4e05ac3af817311b65b040cd8e0882e7388c2358cf10c3905aeb4a84bd136a2af430e846f156904fe12782c5012a024c06780cd044a0ed41d483b324b2145409f846b190a0d0c1b1830b065e0cc41e881fb018617b45a2802307965d6c2a888d2827f089412780cf0766145416283a924b20ed404a8093019a0a4409f836306160cbc19883d10bda2d14177413f819e1454162925905fe0a948f782af02e614bc29995b11902489418c872d02a604fc386816a8523033c28a80cd044a0a4415742efa24e0724811429185fe0d0cad8831905de2ed20b9c1fb019e14543af82c5019a0abcad88319087a0d6421f8dd305220bbc0b94359ab620c640fd85150ebe1c84177c5d3027d0abe061942a827f44248828a8120ee0d645814117803607bc127827104ea09a422781172ab2392c09f804105de3564248848b2b8a0d8419482a5058a617427397510786007c2d59309055d0cd619a941f0986071c5d08e34866b507c2618ba11c1d0bbe97680b301624f5c0c68e4b2ab2113c15281fb058a0bbc25e84db0a1a10d415197c9095a150401195c5066a362c23f8df50c3904fe72595592272093c11280c3058a04fc41894d930ba1b04b6684b90762136c248848b06860c341ae84250866324403285f70c2a15448ca81d30f462c2c3b18ba1232639ea30ac1d321d6416c7d387651d4517de6dc84439c222e84762413f849e0b14aac81fb08861d7c273849109160c2c1ae813f0e4a1c9c147844d17fa17b450244438bee093c16282ef0a1a0ec425e818d089e0a9430a84430c3b2afc55a8a9d2aea0b743f387e5112e223455e86d70e22557a30ad3d7031a093c1a194270c6e074ca7d45f7849e0b14177850d07624f5c0c69559227207ec06185f72122109421884330fb6529c45c872e8bef093c16282ef076214340c685f708870c3422145f7849e0b1413d822503f6123421285f70c2a2aec55e8abf0b663cf47748f270c5e1f3a30ad3d7031a509c31b86148bef3c9475c8f3b081e17da30acc031c2117de7928ee70f9e3cea2b4d8b11d610bbe0c68e4b2ab2497438d8c312a565e2a09fce4b03f630c4a56978a822f006c0f7824f04e209d41348093058a045c09f94d930ba1b0493884db1ab104fe134827504e207bc00d8117012a093c09f84e71ab21244245892f06c2459447283312f2504fe134827504e207bc00d8117219e093c162827b019e033422782a5044a030c09f834306c211fc18c891b05de0edc257d069092f0d0c06185f703f62fdc24b87e705ba5e5c854449783f620d44b485b3145e31dc30a8c8885df0c6486780890186497449787390e3e125c17783af0bee07ec5fb82df0fce20d44b48ae50b661a9c63b42ef871607ec06183b90f6a16acae5834100860bba24bc7bb0f7a20d43f482df17e21a9c5fc42ef83ae507c54c8e711c8638b47338e6b0ade41c209fc2c504f6025404980cf019a0e2c2468425092e493c2578431027e0ebc1d6892f156a4fa4379413fa19e0e2c0fd80c3027e0edc1778abb157e16cca0f861c85df433cc398568827f433c1c5892f156a04fcc428729114a42947b88fc905de40ec2ca856f1281229685d87cf207915de2bb89f68de71ca485945f799ea18722b4c13f0e52438c0e48b2b219912be6fa88db1149125e2e884392ec1045e12782c5012a024c06780cd044a030c1da83a90766496408b849109160d7424b8dd32b66051c5a28bc6892f07ec06185d12ebe5d6c5c943d18326066e2e8924e822f0b141d983a924b20ed413d8095089e0a94061925d0e721c7c3da849703523204927858f0a5e14f408b83151a5a0d0c1ae84af033631ec5d490e922624e2c750419b83f6030c1e885f7098e15a45418a551616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e415093c1029207bc3fd8f67152e272c3bb419b827e006c11d81570e0a59a40268275019e11ac11280c30336569ca15419b818609fc3104157827e0134362801b047609d4134822503f60cd40ab819b07da07bc99e958d287e22eca0884452452088c9ed882b281e054c03b8025007a0d84c0d834108622d14a5590fc87e33dfc7c6938b1c3d0fb6138819b1502006c09f833502ae113c026823b04d208940fd80c326065634a1f88bb282248a411181ef267a0a849518ccb02a60cf46fa963115760fc425e83ed15710fc64f98bc68337006c09f833502ae013411d827504d2089406198a7101e1d4c9e38e911932433cc0d83611bea41a455a4157889e013411d827104ea09a40fd870502ae2a041f8848b09ca5b440cd91651ba6053c54b877711fe0aa42da971e87e308ec13481571b510fb65928c5516410cd609f804d003608ec13a8269044a07ec19a958d287e22eca089229044607bc99e940f05424a8c01e8ccb0142054c1f6836130363cbc1e743ed81860cf45ac4335827e006c11d827504d20894061870502ae1244245834303de0334067819b219e459439f88c3174238ca0cdd24720a213020abc18d0dfe0334076413f827e0e2c00d823b04e209d411281fb0186055c19a844b092e0fc47be83ed1daa52b42a485610335125e83d843508d5112e13a8271027e055c2258f7d092e0edc1da92a0892f3df41f6852a8897089413a8271003608ec09f8157066a110604a8093032a41ec2358c8506c61744078c331004603c46e94335832a0634b4a936f09b61c7474883352ab211241ac8f7d07da3c4c1d88d1086b30d6421ac3431ecd0d66aac80c31316284472d4335897a024c04a83b3244a0d94ad38a111f3218720abc01b047609c413a81fb02ae10d47258441066a3df415883590ac235647fe4359ab9652b45a1433582ae09d42458441086a0d641a181fb04e21d7c0f7813f0716006c11d8269044a030c22590cf06c210dc194956f26be631419a444b8186110e1ae8b58888310d400d843f84763bba21ac35902ae04fc00d819504ea03340678093012a0d7e076802309160cc46bc435982ae36a2157cfbd1742394a0abc1ef027e006c11d827104ea09a411281fb031a0abc23f914706b2392c1af95cb267652bc1b0830b16860ac40ab435fa5da02cc9eb818d228e0d7c1ae81b90a6a518a1afd559032a0d8418680d10422274c54d4359803609a413a8271027e07bc157847f07ee06348a383430476065411280c3019a0254076802300860d641db83b5125e433c7be8cf51532394a1acc095031a451c0ca80ed0046010c23f83f70686030c1ac831906ba433c1af8f7d219e125a1afca991c290d661b083b306b2055a157c23b03f60abc97693d7016210d4ac985352b960d7a21ad2ed016255640c6844f1dde4cec2468cbf089a1c7428c84bd076211046fa8f98855f063411d8195019a024c04a80ed00460abc0228c2d086a0edc1da94ab1efa028455a4435985a065404a80930046010c227838b044a030c65f8435087e12f42208f7d30e6314a220c0a10c3910fe4978f7d20ce4904b5d80a10d9630a221ac3b316c20d6603a8f7c855f56cc093848c827f0d641348275003608ec09f843506860d8c1b283d109da07ec2e682250186033ca1f803d248e54343fe816d00a210fc2a49741070a234c1578a4514290abe11282ae886b006c11d813f044a0f2c94883d183f617347774359827e4dbc38e9695044a09a413a8271003608ec0fd85cd09d60d64aac93d707a20d0c7b383f19efa34441f6ce4108de0f4e47b8aac87a312dc1e54359a6de1c6c0ca958d06b20d8c1b2803d248e13040a4843f1ae90d669b7871f2d2a06341ac827f0797569c1e9427fa48e45c4bca815328e504fe134827504e2006c0f7813f1502113c11d81fb04fe4724248848b09da18c41ae8431065231544978bf7224509fe11280c3239213b45e3413f83f6173411d813f25da4f5c05880b304fe06e429a835f837e072a13fd3d7031a07ec2e68195044a030c13f835f068611fc1b083f71efa0ac410891f701a213ac0e88b0b0eea011c5ce435fa5da02c40fd85cd044a2f746fa965f03f617340e5427f844a055e0618b58827f063411d8225019a563413f813f02ae11fc1ae8d751ba61cfc7be973f2955055e112823b027e50fcac6818d1f320d7c0ab809f25fa00f4bc1435f847606e44328def0a6e30b422284eb29563df209fd58d031a04fc1acc1fb0b9a0d7c5ee427f83f6173411d8225022d06e619e847f068104fe23f83611aea5e3208bc0c316b23f0472c908119820d0c0508865007a055c04f401b84e209d4112824f054a07bc00d8117057a013409f81b906b20d941e5827f2d9a0e9ca13427fa51e32141b2830b0686392c02682bd044a24041e886fb05de09fcbaf945887a34a3ca6d9139054a0efc25e8d4b252e301420d8ae087970d0c15e822507960aba1acd28f08d60d64b6695aa86b34a3c127846b009a0af411280c302a60d641e5d2a92b550d6671d9583142d0bbe37886e50b7e50ca0dcd28f15024eac0dc836306ca0c641da83a90766054c17794db05ba1fac40494db2ede60245708a21250e1a92177c343055d06e6947838b018611ac0dc90cf0337569c0cd41b9a51e11ac9d583b5200104fe00d8117251e01340f7824f04e2) (ReplayFast.packedGroup 6 0x24c1c59577027e0254aa390cf1ea62e9c10040959f96045a049c0cf019a1d3c0fd943f012a024c9118cd71176321a049c0cf012650fc0448f53013e01dc05786b7243e045e99e8ff8815f433c0fd80c302a2611c35a80a12fae1edc25e84ab06ca113c1c2409f9ea650fcac680cf019a374c5e2812b174e45940508a64812b50fcac680cf019a1d3c0fd9669101e10b461c86950256374c47e815125921adc8818be31ff1024e3a7803d013e543494e842d278e5ee2022c0430216014c00d81f703de03340678279008a3484076825f04c2374c47e8093015e02540118a1f027e045c13f8d1d30f6321208bc11704ff122c198849084030284a0f82ae827f0ed41d98704815f011413c8d2104be23f4049809f007a14ec0578117ab4e0d9453240af83f629d497c844f0916045c0a791192f0629c45328c5506c20ca418c80ae822f433c0619847232e02841004093b14e5e544f5853b219e5e0c13f404584f25af47a982968087014c00d82a5027e07dc137874f05821adc0f780cd019e010c0ca828901da488c6e98cd700c6045c9478093012a0a142f485d1008a149a08bc063089e14c429e819503f6563445d8d75059a120424184391bea0a4a021c0cf019a0b0435b874f008659a466e866d022e0a14ad3836507c60a6208bd6690582045c01e95a706ca29941f18d0480870b0435b827b0e9e4884ab1945b2c4e536403b8313251e025414280430b562a040fd8d9b089e2c5a021d0cf251e0e2c227874f0cfa030c37e84bd066a0d0c2418733070a223c6fe8f551b7e51dc2b780431d9a008a1c2d0692fc50cd62448d9b089e5f8cbf38df5310a4fa47bd8431006a108c868431385821adc91095632c4e01dca6c945b0d2a1d3c0fd958d022e4b24012803d06260cd437d934f2b6e0e14241891b168a24bc6394385ab1a2eac218892f06bf366c53543358e9e4e02189c2c10d6e1d3c33e82a5018610b461c8bab220631146fa8cd4850b0ed4768413f854a014c00d81f703de033406782c104f21adcc0196bd027e1bec99e98a72ace6234189845b2a0504fe13c96bd05821adc09f8313066a1c743969213297e0ecc1d695a706ca1594142954c866b0994ab3819322fd0c4eb3482c1022e00f4ad383651e220a6668297e6827f09e4b5e82c1027e623208bd4b5022d04fe94798a7101e50fc1fa848d068604fc8678d9b04ff030c100d06914d505ce03c92fc827f00f4bca8117813e01e4b13405383ee03c409f819500365e1408b81ef019a033c076817301260254011820104de5f1ca9f919b24463e8429b853d0c3e320491282a102da014c0cf924702a610d419c4201803604fc078811702e609fcbc2844082e7006c09f80f1022e09fc06780cd03de5e140b9826f1f420804274838520f905cebc2827902e6097cbc6427faf0a0424b4a827904be374cbca819fab4e0d949808ab482e70d94ad381fb0b9a37fc1e54117803603c409f819503f6045c049809502e609bc34e869503de033406786cf244603b47d088ad0d76008c05e82a102da1f0424497852fea028429d8a6482e7045c00d80f1027e09e412f8dd3019a033c520853b07165e140b983b516c1045e227801b01e2045c29d978503f6173426794cd2af2420208bc53b2f0a07ec2e68116827f07dc078813f00365e1483d819b9ece055e72c835720fd04fe00d81fb027e27bc7a985cd03ee5e141c583b502e504fe00d80f102163d4c09f826b04de5e1406680cf2d7a055c8bf82650e3a19cc246819b06c20c6486783430186226c257419b87664974c464157b11a5e1408b413f81e23d4c00d813f02ae0e2c0fb978502e702841e74157a19e113c0fd80c303ee09e4bc2869d0142045c26794cd2af2537c469413f81e23d4c00d80c3248e04fc04981f703de033406782792f0a110cbc28a65168e2d843319825053104fe01e958d287e027c03b81f704f2374c0958483252103c64f7801b827e006c11d827504d203c4aac8e4b03de10fc0ab966902e60d9418983a707622404b998e9108923214c0b4173acd20894061819b0716067c8678172833f59a4b00846b00224cec76a419bacd2392c11281fb0186067c86795a708d6066a0abc01b027e03c421f85ab03de5564026823b04e209d41348157251e09fc19a90cf06864a3c11280c31ab241a40fd97d2866b171c1ae83b1125a19d48f09733089909fe9478da882af006c09f80f1087e07bc026823b04e209d4134822503f622ec0ab827f06260d84c0d848b1ab25e8c44196d1202227ec598431383f6392c2b093ef112909fe112826904ea09c400d823b027e013407881ef087e055c6d4419f8ac20c4c009889482af07ec45d8e4b0186629c40792ed27ae31e4c0d8e91016211fc99d93a723e6433c6fa9069169505262f58c6281e304fc00d823b04e209d411280c302920e2c9478093012a03c41da90cf033e006c0ca82751b520334067835e81e30254049928f0e0a12f426f83b31d2203c41b295a71e2611ac68940f1832a1244245836122ca03c20a4c13f003608ec138827504d208940fd80c302ae59a40a4943f117648a411181ef267a503c951803d219e569c1b28ab90336279c0aa9891115d066e7ef8ba11d050526138813f02ae59a4026801b0476065413a82690e0a12f4ac6943f2452066c1a18365248e5e5401e8153013e)) (q (ReplayFast.packedGroup 6 0x1d2c165866127123c0a17dc75b03f6032422482fb0b821bd42dd959685f7112417d93a7280e1d6c8b4816902ce47540fd84eb094e5a0cad388a3274e12ec2af8693095112ee7cc966123fe3db41acc275058d0bee0fd875b0cd245a40b182fb274e569cc2c806d15690beea0c940703f603242af82fb06b112a60fd80c90c3212a4bd8444994221d6c8b4816903f6032422485c10b761b8c3029432889349a427591d50a4e1d6ca0381fb0cd228448b4816502c616acbbe8abd03f6616425e8449094e12ec558444983e2112225dd7d50d063c7a224cf99089201b43928c2917a2282425d86db2d9a1a0cb5f953c8a4f4e9cad34507874e49a2281c599240113e600e8011036602ea274c56323dd000e20a800289cf15bc2a8802b008e162443881fd0ef24612272c029046e50da264c561074e172a262c2251ea6130e39b94a0898319a41db86fb25e912de37d83b10b9912c6a198baa895f465cb5e44adad8a3c0a05cc0b90c05125e3a886088913481c224445b818e5c9424a42f98e3a0be2228c30f062214b427c444b8a6a14bc97b8d9c888b430c0fe444384ea1232149c72d0e6a5c9cbd3829281971a6c917406d819601b2220cfc5045a3ed221fd887244510d66cb97e687e3466c9bb932287db0d8c18743d188e6244a1e5c18112090f162f39564870b060c23195da870702a42ed880286fb060402c84770e8e587c9b943599e5213aa18dc0ab233e0c6c3bf4335a4d61fac3c28809078a031a185c37707764c4c9be830b0d710cc62cd9706862746fc00d418588ea06142838138859b086c10e801d0f190abe99486ee853342cc8528393215d0a5e1cc972085271c7cbce40c5a2860312148c72f04c2283a144c241102908be11793e480a310e4028427f848e626210ac4310ce908060148d88833705bc281413f836e42e208bcabb12962accbae8a9c821330945e88c1d2eba2612065d0ef18463c12059c75309c2171cc354095acba06e200dc0b3003607bc06580951b864cec068c2471da5025600d810f012a032ec14801a8167043c00d40b18bb651a204fc46b1da902560f78e4b003608f412381cb1b865b9a033ce4720920d5481d40459bc23ab2021c715292d00863a78c872db63fe200dc043004207bc0fb801b1dde16ac29d80b280430424227801b008607dc16080b103de032c0228e4b2ab203441b283630616008404a8067097a137c08b8cdd0cda22bc2284021889e0b0435b86f10b7e296404f826f00c654fc72e8e2900424d6204fc44f04f2562c64240678036010c0fb80d10686032c0f780450212027c0334117889e09e409f8c84812b0c2c22786b7077e584404a8279190a085c10a91752dfa0df41fc4067889e27845bb8b8119ba19b403340d18212032c00d804303ee0b0405881ef008a392c0cd811701a2113c6cb8cdd0cda607c1f1419b889e1adc37885bf0b8e066c0ca959704f251947888a592b15066e22782a30326565c13c96bd1e21045e0fb80d113c257e45b54109822e006c02181f703de032c02281090b562a0415281fb0402066ca8c989e84032a040fd8afb1552295c0d3c5db26a5045e065801b008607dc0f78045022e0d0c54081fb01862c5c2d58d4b05222fb208bc01b008607dc05881ef0196011416086b7150207ec58b85ab24de352c0b5947f2d9a14e425e84df18e662341de92212b22004400e83150a620fe40e985688163006c02181f703de032c02280b10686045c04fd139018613243e3812b1d26011c2b7876f013e05463bd825110e609e433e9728822f392c0fd81170b561bc45408b17089e0d941b18561279a172cab0976b0b3644a40a98c9b04f1045e1a182a50d8a44e406182c104f61adc08b8151089e3014a138d4b17da51fcb66854d22c21314825415195020d0c0fd80c3162e1f84262411796ea2d4c5b88fe9097a5844b5040b18086032c08b86e50b5602c400d81f703de01140fd87c702a226d455d8a4d2efe2a720a8c12b150207ec1ab819b02a23e2411b910a8337523457d41518b560a942c181512442174c2fc935315510546af48b7282573e3411b9114822f02c400d8043021307dc068cd9b28fe509a058c01b03ee07bc05885ab016707ecc5140b18036010c0fb81ef01960114aac81f705821adc15281ef03f602c46cb9611097a2dc45c885b511f502c616086b715020a940fd8b17284e51fc04a84bd1b8e533204ad2132c2251f2022ce4b2ab244e4061818d2cd24a3cc53880f25da4f5c94282c1016202cc1c180d101e204241a194d304a202540228a6a82134f5c97680b107060c3c8d88df5156103c643d81b8808b030c1f880452e9a2762068c6e703f614bc9af985f2796488408b976a8197010c00d80f1019614ec0fb978503de3bbc068844f033503462d58a8103f62c5a065c0cb008607dc00d80f10a764bb405993d7031a5e140859559021230e413c812b06ca0d8c1868c1306b25bd4068412b87165e14061834317f60d741e74109af0a04ac084969520f609e4c3b8a10827f5a5cb5e412ba5da02cc9eb978503f63bbcae581b923d6299208bc26104f1032e02180f107a102be1439426813f13243e380470195025626487c7008e01743b9914b034e355486c4093942238ea029cfe517423a22022c4c51715010e00d80c300a6010c02281f704de1d3c0f780cd019e) (q (ReplayFast.packedGroup 6 0x235e0bb803d00220b5416c81d3039206ec66c48d382ee1c8c0b483a50a31110e2b48442919b05dc01e91bf273101ce2ca8072914b05dc01f803d004a34ec6588d0719fe334c6738cd919e6153445285950c1e01ca461c55b116708dc3e848a581b2036c66d93c319e51dc666781c9197115a61a188a50ee208949cd80c30ad11dc645282d505a61dc416393af1afd1dc616b82d304f21cac16a877105823fe23b8c77102ee1cac16a872305a64f241608702914b1dc49e381768ee333b48df939b276e071c6a74621a62e2d3a0d7c3a50c4105de45288b3035e05dc0b482d91186333c3b881c71971230e0e988a49173153c98248b3914a368c69d80471b260b5c1698ddd06aa22e406188b30cfa09e41128a989173364c6d181af1bba22e416c8256917334ec1aa802d0bea200c0478dd8835f06bc2d588a50112226a459c047005a153c2b78355191906be0d7808903a6226a0d7c1af0bd2337c0e88d02915b06f46a748a599da17a40d7489b839e35246c648958862508243dc1d1038a3d42215c42b123921961ab9252905b10c4416407385e601cc9864831894e4d82416d7e1003a59ea407c49307f1200e1aa96d88fdf418c84446758cea1fbc210840922391fce8f896cd2d224ef23f0d3612d2247c23edc047005a0d546ec85b528ed10ae0e8842a8f9f61847c747098e12315a3e3d21319b91f062a38f610b2e1c0a379c3b301391886bdd87fd0022004c81c45b78aae209c44485b6864f1e8c3d4876310f20c9c29288b281cf1884879838f21621f1c879838b279200f46ee91150f9e441c9b1917906860d743798f8d2aae039c07287c08de73a1c86c804900560bcc18e87a30ec6575480d80730ec21bcc21291931fc51f3e3e393c9222a155c1c5929106861f3c7c6812b08363a1c09887d1806a0c749d08b8f0f551f3e6ee98288b6f16dc60c47c7a1e60e4c88647c19ba602623dec2370aa6183c20796a5104e2224c3247bb8f5221e43d58035046e183c41681008c43188478d45438a7a150a399c6f70e651bbe20f86ee816f007c05b45df85ea504a2a2c54f2b910dee2a2837a852b1c6c14a40f78ea603da254c72d0951125624a85010bbd1ede2ce92308e6307ec39844c38bd2130a3c6c7d118fd09f6298961284a709f41294765889e62b2291c54b0a451cfe8d1972a8e3f140451546a585b25f72331c2252e6d185616a90028aeb158cafe45438a8a150a1f4c4df25850dee29b861485531d44c2842958e4e0a5210cc5e9305105fe17b961081ef1ad4ae740f181e2138413f93b701ee05fc10c922082ff09fc07885c70b3a064c0bf9289091908660f3859d267a1d920bfc73109c2216c3a980f101ee07f49db81e70e5d03de270857481e31d4c13f93b70e62121407887252fd61b9401740f1a5d2058c0bf84e110b61d4c13f847f090a171c398859d032616ac07881bd23e21a9438380f704325d1447f82a92eca2a8a10cc3e90c5232a400e83f51b8647c42ce81bd0e0e216c3a9844f032616ac10c921111fe0aa42ec82ad3136191c43f8547112e249c32e914c843341f4740907881ef32a400e83f51b8647c42ce81bd0e0e1cc42d58701054a01d4ba240f181e20e9c398808281e3138442d873103fa09fc270873101e20eec1ae830d25d2059c0b2819303664c44270827f25864ba40b281630ea611fc24285c7276e0dec087821901ee079cc2442198e620a1c10c8657005d03c699e80792b2a522c38380f106c115d635b8517ac3647c439f8ca884ff5b5c13f437b803a2cbc8c48ca884ff0dec8ea87310b5652b473a85610abe569c3bf8f990a2e351413f82c72602042213fc5ab04fe4a84084451786f652b473a85612b4e157cbe18517240e4a8455a4517924a2ad21bdc51702ce05948ea83b10756138426d94ad2f8639d4ad3871f0f6a198c1bd872d002e0074a7f85748e3f3e6439885ab022d145e8ea87310b3a16ac28b94ad1cea1584ad3851522d20eac38f92311f321ed408b477fac3654da1fdc43107f51dd694491a5091d1cc69db873100351dc62ce93b730bd1d960df96cd0e7f0044b014733a76e37c430d81e7214d1cc60f783e90abe52b4398922f13f91cc632581930abe1d3c2ce86dd25e227f40df801d04de56e2390c75308fe4ac2386c56128c11bfe5be91168de7034c06d91fb21fd1bbe1c6817a8db700ac01a8e1e89cb103c272445b83124a2c22d46d7804a025c89c46c18aa2157485846a783923d3a352cd3123e236ac1df46758fde3e6a339c3491c6e1dc4411467180924f8c9d246379c22300c78d4631a1be3a341a7911a8c430e5c879461f839e549a30ed785014104fe0fd80c9027d1856338940c8c07384473483911cf9013ea42804f132117de2e196e90f7d17b65b6896516ca4b8c5b5457586ca2ec226cc7f109b21fca1a9c3530aaa15d22f4c5e91b2635ac01d944b2b12043c1c58225286a1ca22f4c72302d217a428c85eb876656222f4c5e90bd605dc398803b0922122c1ae944b089917ae0b4872322d2373c2f48731007659f4c558c848bd309d408745d1a78e020a2d1d15b1aa9166608f83f689370acc24d45699a7637745eb8cc4887f22d421f45418a82074c0e88ec08a833f0c0e78ec88293052451144c98b36132205bc547218602da25dc695091912a638e826119ad040630781008893) (ReplayFast.packedGroup 6 0x7f428c816701e207aa46ecb5712ce2e0c4ee88dd168124a6a9a85c709c2158c3a986fd0d6e34bc297928f0a324bac0b3892b125124d67488074925734c46d84929877e47c4a1349278dfa1adc382953505811136351844c880f19d47cd8f91080e3e4a492cc930056505a491c789077d247637b88f88e433b141ce8fe48017002c39047c180161f0248dc00b1a79245e0059776827f002c09f44b1801612c2262c00b09890abe00582ae85df002c177473780161cda010c00b00410a460058290922b002c5d5490f8016348221fc00b087d242e00598029213002c701490180165272040c00b010123f60058a408d87002c361428b80160a2a47dc00b2a0923e6005977a91ef002c5c646cf80161b3a479c00b303523c600598c491db002caa448e780163d12472c00b2e29236e00590b691af002cc2442a980160aa214ac00b052915d6005857491ab002cc1748d380162d52466c00b303122fe00592c881db002c07648bd801655ba45ac00b12c522b600597da914b002cbf7489b801648b2449c00b2865221600597a890d3002c927486780165dc2322c00b0c89203e0058c988fbf002ca5247d9801637ba3eac00b27951f1600592268f87002c9ad47b580164afa3c9c00b24411df60058df08ee3002c72e473580164502397c00b23411cae0058dd28e47002c56347098016296236ac00b0f851a5e00586968b2f002c2cb46a38016281231cc00b13f117a600592c68bbb002c48745a3801624222cac00b11e5161600588d48ad3002c6d044e7801622d222dc00b1125114e005872e82fb002c0be444387c6110c236846118e9110e2298a3487f7002c75d43d786ae53c21b9d057310a39bc1aa94c317c90d36055845a866b060494c4303b192487a16cc18325b90b5e0c385d901560cd478142d58e4a2212164c1f70591010e8ec858300850b261358a7d136e09dc56682d504e22b2c1648a6685ab06044a642d383da2c3a164c66102361d0caad8ac2852f07fcb5e4281aa3a4d94a7242538c8e193c2a341df821e1954ba68f9082ab28740aa41dd801610c443441db882e10647c841c38e6202720d8c343069906b614b90f5071a443a0cec3a92cad05e646793b88037002c00d417791f229920b8c171039e074c84d41719e7a074477a4169901e0dca080c60f081e036c68f40d58e121b52056c56f0b4502461aa911280e74af41b040258f5221e4080400b82ee002c2b1856905aa0b6418a91ef0022235c0dd80251a0633640e181c51a9100960e3889b0386356a005cdeb1bba331403988db004a00ac0b48171069e002c04880ad045a3464a188d66815b34ec2b781990f461ea43d288790ece161405681771a3236b46e4858d0862110a056c56902ee0bd4307863910be16b4b008de4812334ec2b788db2caa1e943b38585237e0c0a005c171069e34ec02388db004a160c340800b012208dcb2a805b0f46452c6d280ad0ad25e440bb40ad8ad205dc39a817905a627fc3ef892b01aa28f2048c00b0d0205c42c1867d069e34ec02388db004a15a40bb873502f20b5c16c82d3012202b43ef827913a228f4112805b125603563f58809250e289418888d30f6902b62c182d313fd02462b481771a3258bca6a400b8d0201cc0b885830cfa05a4227802b1a76236c012856902ee0b5c169805904f208940cc87a3229635546d2811b0016024405681ab2dda0b5416c88ac815b0b541698bbf03f625da048d2ff1b31002e69d802b03321e8c8a58da51aaa1f2c3d68681008e15bc09780d50c22036411780ad05e6002c04881db03ba094a048c1990f561df49fd856902ee0c441c58090815b217c3b0819d0bba06c43568143015a328c45e40d5825e34ec01581990f46452c6aa8da50f5221e433f8681008e15bc169951d0fb21f543eb87c50fc60b941eb81ad059218b4140871703be03543cd42c98592217c2ee81e102be02b443387610d4603f431f41ad9a76077414081ad10bd0f5e48a81fb117d0a06164860d0c1e219c65693c3194905c60b4844f005634ec02388db02e20fec0cc42539a7632ac129417185ae0b4c1128237045a08cc9d482d31a76011c2b7802b0ad20b5416c85a30b12139c43885f50ef23764a6b805f0302046c09c87930f2a1f543ee87e704b60b743888281177105a669d856f05ae0b4c6e796b106ae1a0c27d822504f101ce0398cc50ad205dc98185e9004a1cac391816902e24d8c1eb86fd097216546948d230d9630d46148519097e30ea2cacd3b008e236c11b965507f72a643d280c30ece342c181c5f5273101ce46d802500e6373c1ab8cc480e715a40bb93030bd234ec2b7936307ae0c0c6918e01199a3704b2a834f05e616443d1807310be183c6f943038ad205dc98182d505b20c0c9d5877086070f5c2b48177260617a41a78073060637dc6948dc50c1e59549ee889087af15a40bb83a906210c0e36585e91a7615bc03983031b76139468b430386063722039c72b02e205dc2b4936309721cd40bc83151b5a1ed4296853107f5009646b88cd02ee15a439a87230c12141c0bb803f1a321c8c39a8609276e236c0128d3b114a359c11580d903321eb41eb856f00e633446618cb90c220bcc2ca87a080e734ec6f58d4f1b6a184403943d782ee00f41eb48db8aa24f7a452c177007a004c16a82d72786086c452823b1135)))) (q (q (ReplayFast.packedGroup 6 0x70c6f683eb06ba33bc6ef8cc71b5e0c7c40288010f5a20441f6923b2caa346a1f6c38b074e0dbc6db43eb838637b46778dd107d60e2c1d383b11b6e375c1b78413102621344e943eb9ba2070c67785610a0e37b41f68db700d6236c1f586831bbd0fae1a184f709e613d42788479107a20fc8ae888b2cd60dd46a8851f0a520fac9e748db883648ec68d43ed9ba2070c67785610a0e37b427984f509e2166c264870d03f61d440648ddf2b2e1a0c1f688db2d3a0e041948c8e91b7316404789a287db15841f64507939a36542838ded0ab227ac4c6841d1bae274468d850713d637b42ac898d0816247c4ec8dcb13de236c4f69397086259e4be149ef9bda156428389eb131a102c6e5891f072213c446d85cd11761bec90397431591236e303860511b627b66ef83471b5d27ae0e18cee93b3141c4e681c31bda33bc6ca8dd10ab2105c4c645078a0e36da4e8c9cd0a0e070c4e88dec8c8313d4278864093a713cc278839509a927466778db71b2a1564211898c939b141c0e18ded0ac233bc6db89cd274e375a4e6c4f309e20e541b78813109a59fc68d842109a9141e0e18ded19de27342838d94939b377c4e586c51322375c37d81cf1b01272e1cd8dd70756501c4e584230816346c5848dca939700cc3dd8daf13961fdc44c8cc6939713d4278876910820f946e5882d1ba21a0c1a88478873713cc278820b073610743fa499189e613c4105839b083a542a4c6c39106de20349c9498b99de375c1cd8d948f770d1cb8b86efa3060c7a320c3510c825c5a1c6c55b0f75070e1c68ded03864f1c6a88d951bbe07146c08cc709824d9c1aa8d1b13163d6a1c6d3c71b6e36546f6838d0816108c6e584d3a89a346a1c6c1c31aa259ac409884d1bda1bbc4c686c5071a375c26081c51b010e3627984f1071a134a4c6c5cd07160ebc1db83b51aa236dc6ca8dd7083a59ac8ae87f11969262e20e84231a491bbe9e38d951bbe070c6a881fb12ee36dcb35915d0fe207146c086692c52375c3778d1a92ef07ec1d7809c83874cf439880890b561c5c27b84f302b2057c387898b03860ebc3838977131a4734634498b83e24cf24bbd61b0e6219a492c49698aaa338a190c4f709ea01241a4832092c70e3cb2549419c96021a495c2c70c39026604c91fa925321842ed87ff0ece4e8c2c491bd250d1c863908fc8924711cc22c8a2892331b2c209826c8fe732ec1f947c1a68e07f23c4cdf51ade434a35ecf913142309a357c1872bd5178602c818110aa215c3ca8783027a168e0ae833487eb174c1ea429180c635f2011c02307de361a0bfc5a50d2d053623f936e821b1fcc0e54085850e0a42017c02f12524a3c06484e10ea60fd42e2851902c60534186971b29e6469cb4f86af0d1e021408a9491021905361fa802f0ea6138495380110b8a13a41df851902c624a494780c92d3e4bacbc785e30bc21abc0a6817f0d1d0fd6b6b802f0d360fd427492a7091a004400985a30c8e09240178929251e032427087530a32058c0b281670d7a24643c485bf074e28b46d596ee8f1313843a9876b12461c0a35ec43708621f0408a87092ce21e2445a83be8b4700bc1fa869b091a24a4065953508510fd6017892901961a6c94780c92a6a4ba40b283f525ee5814a6943f586ba00bc49480cb09c24a3c12483f501e21fcc08643f5a51e24a4017864725d2059ca9a8123819207f48618db0810b00bca9a808523da0b02086c30d22d60efa075d1f1077d02160178929254e5c6c32b402f89c224ac94795350ea614640b3802f074e1c1469782bd23e2168c6d8402f89c203ac3a9851902c60594494851312564a3c042803f2b5e59fc08683bf0b465c6cae2802e810b13840758075010903ae3a98123074e1af404280eb09c2144c1fa843108fe24a4b3f892b084a0ed411284e10b8a03c44b1875309c214640b181670b8a03c4043928f0dae3e442ad81990f461d8c70f8f8d274a3dfa075c12301d6138404283b50b8a03c44a0896392c650b478f4963838e1b64210901e92830ed42e280f10d633ac40e38f4c824724a494780c909c21d4c28486fd1a5e1acc35895110d46004c091831508fe578a49ac7050ceb613c37e4407880e19d49158f909257168c042810f09c254d43a9892b0d6e1c0437e83a701e2146435e8163126a5daa49dd47519ad24aea9a82c11255218e8ca8862924f3e9c0e98eb8894b3e7c0e98eb4810b168c9479535010a16ac1d3892b054a07f43839744810b1d4c270851902ce168c2528929251e0324a9a87050dfa367415e86b30bde07044648085077d2466bde97be8bdf17bc0fe45a3ab0a5a7a252d28f01921384a9a87530b460e9c1da85c50a2614640b1816502ce249c252830d2e360d7401780f10dca0b040438919262112962528ab4924f129455a875309c2144ca9a94d28b4713842cfc753124d1296494928f019213843a98343094a0c54009859f0dfa34bc6ce86b70b464ba40b293708b3f1d4c270851902ce05942e29535251e24a41a180f123de12940648ed303fa0b042f7859e809f013c0fe44a589c21d4ca9a892b05821adc37e83a7251e17140fe87070a32059c0b18513089e16fc14283431252032407896272cb617bc2a384e704f210b446e95a3094a08dc71f812b069e3dfa2f7c5ef03d524ae94784e12a6a1d4c38294f32e4e) (q (ReplayFast.packedGroup 6 0x26604c80b90eae1a4c2cb869b0abe07ec0648643200e221205cc09904ea1c8a04cd3c70c0a1d5c0fd809909ce09d4137949f043d026613a81fb03f202741c585c5058e5e1449584c5079d00de21f8f52802b02e46d7803701a6365400a809901e700f4077c35d254d00de6638037013237446ef869b06aa0a2468d80ef1b96186421883f71ad208aca0f8cf50716107c6eb882d280a36dc0798de681df1034b24889881a7374401bcddf01a600dc0988cc6806f034c0778419006e13d4278835123ce0632077cd9501a6005404c84f509e24f242b1803d1bae10540778343198e04c423d883d0ffa4f1c89b915d0716379cb258db681a7346c06980150076026427984f5289636549e4949b24720ea46638dd71b6e379c6e5810f07160ff46a98ddf044a1e8c64940d381a6346ca26801481e7473c406896281a7346c6ef8cc706a203cc2a7802d060e1fc4413801509e613d465982251b960f9c069913c81e70ffc6e540b9998e377c05c8d9506421d8c43587f1100a1dec0248349005a1c5c0ac815f0e1e363c02e81130a8902e605c80ef8132158c8f7801481730d0c00a803d0132158c66380b9278e454489b88011bce0e2c0778db68067157c37485bf0e12151a00ac0151bce074c6774015813203cc68d817b049a13d41688dcb09e60c2404c80f31a3605ec1228d6901c60f9c3b487f719de005401981c31ba206346ef42d182f60b446ef430981e605ec04c8d1b002a0ffc6e881c3049b092c9d841c38d3602620bdc17b1bae005417f898b09e613c423c84d482f705ec6f38dd701e6346c00a8099080a372c30c81c3049a30aa0e1cd81039e33ba0bdcdd7002a03cc68d809902f610442028dd11b9618649cb8daf063e377a0bdc01505fe375c4c580f31a3633bc04c889f0fee21340e1961d1b0103ce6778015006613cc27883091bce0e740798dd7083e1fd4a2740f3802a0c246f38555013205ec6e5861919de13dc2798ddf063e36bc0798dd108320d444c68db72d8e500c25391c506523082079c3091bce377c18f8daf013205ec6e58cef002a0e742aa861905fe13d42788895086203cca01890d1b6e0ef448f8c510686143428787de863f33bc00a8033068e0e02184cddf02f6372c00a82ff19de13cc278854f05a2262c6eb841f0fea4e1a168c0150a9e026467782d11b6e247c1aa8cc685a30eac2cd92e5003a5b1a0bdccef002a0264206964710521da4408884b0fee227c6f3830905a205ec1c88db70b363c2a0bdc17b1bbd0b4600a840d2c8e20a442582ff09e613c44c582d0861313cc278838b06de36dc1d582d189aa375a00accef013200541a18d95169a158c1848d1b1bbe0c5466382d100260d3c6e88daf112a372c18f8dd7274e0fb218fc409072a36dc1d383ec861302646ca85632bbe0052168ccc706ae377a00ac28919de02646ca8d1b002a0b44b4482d1013213dc27984f506120c7c56a8ad308fe5a6a18fccef1bae026427984f52c2a49245628ae91b6e0e7cb4d8de72d2658dc264430989ee13d42788ad715d60ca46d789c1198e2b8405c80ff100a1eb46498dde85a302642b184f709e613d427882d1061a0c2456b88e915e62bac1bb932725050c266eb80990ac613dc27a9609005e4f146e5840915a2585456e42d189ee13cc2788ab31572351455b4015802a0ec41f640158132158c68d84f722a20c24b448013002a374466381312c9a372c30c81af28420b444dc43098132331c2b196931bbe36bc18f88050f5a324c686869b245e3d62144c10f049602620e1c4f309e21b4426b418d86a2153c18340ef9022592a05cc4f709ea58ea04cc4131bda33bc19380990172372c0778d950846134a077cded082633bc1938099007a0ecc1888ddf01de141c68d40ef89ee106c6e8835d198e36bc24e96548173102c2078d950bd6346a04cc327082633bc0e18de71bda0c246ca80991b960f944138889105e1eb430783b3007a13cc1f587bd1bbe22c468d8d810512331c9fb8d6881330c9c2098cef061236541d9803d09ee13cc27a84f1035e1ff418885330132318c63e8c7507de02e204cc3091b2a0c9c2098cef076600f46ef83111bda13dc27a809918be11fc21696731ba102668bc83b3007a0c44b0a87f323f6026425580ef031a15a2184c3271bda070c6f38553082633bc2798039082e372c24f83090fe245744b18db7075a0e6a24fc4171b960e2c1c78db7106207246a84417807213cc1f2884f0f7a16dc68d822d046635a424f8d80864f37b40e18de71bae105c1938d950732594423cc84d0fee32d2193cdd7082e070c6f38ded0d96104c67784f709ea00f42838d1b0a3e0c4411b8ddf08f237441ae8cc71b5e595402483268a3f0e2c1d496431b6d11e6663868309ea13c41ab8479108220fc437888b22a5141e209821919dd105e6f6841319de108410c8d1a8827070c1f6c1d31bcd0fae27b84f509e235bc6218c4b2c2a311a1cdc4a718910e5603584f709e60e54b2289d287031bbc4b441c39bda070c28383eb1b2a15641a18cef123e36dc1c083ab0736375a1c0c0331bbe0e046e884170c810e061a1803323ea372c2ac891f1b6e166c6ef84131a360fb420e8dd7094e2c24416838100fe46ac45d4413868600cc8fa8dcb0ab2247c6db84231bbe0fb601987bb139636bc362882d1322375a1f5c5070686) (ReplayFast.packedGroup 6 0x9645678efd04ee2a7a00cc01904062ac43ac96770a4e469a00cc1fb129a26dc0c08203156201642278481158a047418d8ac10bca09643ac91a700321a44b4685970b9d00661018759136e07ec4a68181156201642278481158a047418d8ac1234e49a42f28ac304b2096c0d880192cba234c70a425b83f625340c08ab100b2113c08e831b158250648d34259936e07ec4a68203156201640c0875911be0964227848115862b1408e831b158217948d385bb0b8249a48d286390daa544436e837284b3080c55889b7158611b446f82592a7e5a24ad34259892e16ec2e093be8407237c242963f04060a442dd85c10c0a469431c420383f625340f88a4f01524f4c0c78a9f090a58fc25e89b703021d645679541056e1f8c27591c104060784389979a840706a40d58a8f06b24a8a09ac94d15961d2cbb38ac0816b2b3456489b7159609dc54f874b026a30e4558826f2b0e29f43f387e9106a2204b698ac508c2080c93e927f06322b0430080b507e9080e230811d0306199cac387e70f2a20d4919813c826b2b2c5668ac904ee2a7c3a589b711c225341ca8ab104de561c53e87e70fd61fa408d87d71012220409a931904b6096456285730cca58545608685249634fc64e97670b2254942a58928826b2b3456489b7159609dc54f95870fd620243f3879504de29f408d827514ce25341ca8ab103060b2c470820307362b0cba68457026a2b1402b9615158202ac342924b1a7e05840388670873709dc54f89b7247e5d345614395936e09dc54f874b04de29f49a5846d15850e46b5a838083bf060c566952f0fce225c3628ac30c5e11bc0ef94e504d229f206ac73d0722225c06a868711561c54a2243918e7a21fc45485fa870307b4527437781fe29921a4c54d11650d1e3418035046e0c7495d87a90a4a21e4722434582f660143da40c5818a54ea192d6a30c32547a14cc7250cda245212fce1703a2383210fc557063a1b2c6b841f3927e250c230899e835b00ac19240f58d46234c21980f4832b00d418e87ab0f1e08dc8bb4115835a0a6207ac6b908a503b67489374817308fc487974a815f07dc11f8093015e03d413c825f022a033c06680b901da44f491790410a92157c061842b2f0638cc0f981952836011c7d941f39f5a1f6c8024195832a3d942069086832b21ec0e2840d2041045611f80f50c364dec0498eee81eb08fc049861b0d261d3c13780f4815f08fc049861b14661d3c34980af01eb087cc64801d0d9d02e606780cd11fa1caa057c26f1465024e057809306ca024c057861b0486532437c86f7032a158c05c865701ea509410f919b07e25b84009801d0032454439583bf068e05ec8d2866b2f9e0d8a07ac2430c3602de13786568127024c13786f7015e186c12194c9284a4ed414380f5022a02dc71d41158e5638ea07ac0930c921be437086f70c36090c10f8013062a4ed43768019015e466ca1296e1122a0a1ca6480f52b420f8c395834481eb1be437086f7012602bc121919b0c365094b7093b50c92087c0098315227e109c3768019122a0a1c05b83451569024e1218093276a0aec13c4093812609840bd40938dee07cc05c80b701ea02bc30d824329921be410e852f07ee04540498221003a0d1c1e088a10582070469b81551c75024e143809283e71bb407a80af0df21bdc0fb95a11e22186c12194c904be1caca3f8e3a81eb02bc12186f90dda1bdc370861b032a19e48ba927b02f603d48cb870908960fe492c83c903e607ec0f785f283e719e40bd80af24f6090c8ba91970df2186c07a83f924b20f2437086ed0f86005cacc86f70cae158c05b83c2815f1be437680af24ba522405783770c36090ca6481f304be1caa0f9c0af0dda1be492e81fb06ee186c121819507020884b868013003a00641a4807303e61be437686f70916112c33c8ef702f507ce0f982c086931be437686f70dc219bc8cc834928ce0efc8a84381850e1bdca1340af8486453c37b80b7015d0dde12193b505764eca1b7c43711a9087630d82430cad02e605b82430df2186c0ca85630172088410e970d0026007432b915106920efa05cc5630c36090c0ca80b9200e158cb3186568173186c1218563017205ec34986568173186c15d8563032a111205bc2430dda1b8430d836f0576527c10f80b903fa19dc1bb8563016e56521bbc36f293e0aec05c828703fa5214a45809d01121be437686e1054a0ee403d83770f8637d455d894b1566574454e437786ca186c121821f29921be437683610516225408a91d08173186c121836f293e087ca45809d05760a1ca6486f90dda1b8415281950c5217d405c8c4d02f6174c2f390070bca158c89e83b900f65e3c36b811527da10941bb8361112a0d921bbc25107161f0c6fa8599089e29944a58abd136a2ad454e8a4d0d1603fc73296d90b163dba1b7c61b0486527c11043498dda1b8433791992fc90d1e30d8195247a47442b18d46837707940dd4239856608e2193d8a104620282190cb0d16d62594b5a8b6c863f07ec064900686135a043e0425583b2095486142d183ce560200ac01528e10a2600a8448849b005496a4245802a4c3a0e1c0150f39058600a8160831b005438c417b8dda1b84229415f8ade13620acc0e90951044e0f4849081a72ae4be58ab4817302643ab81fb0192190c32490070c11))) (q (ReplayFast.packedGroup 6 0x4fdc74c44eda892093a0bcc75102f1139e0878dbd1eca2524159894689b306642c9822e884f1d3c21344d787660f9a093c12730690ffe016880283771d2c1ff407d80fa06ea0d6c039035913562b1868e810305bc040437b8a620dea005c48500150bee04382fa84fb14dc13e42f185e219c2269c2a51405131629e88fa896b0b6c39f42ef8b8e0bba059c10b0165117e617845e8103058c0404405896a3e8c7bc84051f2d12d6af3841f2e3112ae48d824e894f12f449a449f9e2a074c880429985321a7a24ed80b1d81122617396be88f72f2437d86f71126234c03a447989a23b4a236c01f003a00448be894084bf01e4aca41cf84be074c0e78e6088c31adca3a861488a34aa499d90a70d6e007449d444b9ffe5baa224c55b0aae445a222c563019510fea4c80c0884f192497844178e9e193422944138ac6186c18f43918e46565a1a4cc3b18aa2f6203fcd33117e01fc94e817c865f047491f431386aa00b42aa87b322961fe443583050b6a342a147c4730bc253da121c5c50ff908861bc9810804b009418e41f5abee0744c0741758486186c0498658822304c420d8357069103961ab8cae81a31b7411040c181a20c4c20b80e50182020c2b09565256a0e441b1879309150306041803f1b861c34b89811103e24cec0604111acba07d417588f681cb0c4c041841701a2104c01f8561019203942de86050c0e4a2408885dd0bed04460b28175122d039604180e5007e158438680c9295a0e44477806107d60a3c45e40d18626020c20b8413007e158438680c906ba03940689327065e0444b84866d295a5f0c47784888223021c088860707d5044604180e5007e158406481110b7a165c147c67903d2091ca354111a512151c6e1854281cb092c39140d181a2105c21385bd0626020c3868c1b0c0e17d41ae8087082600fc2b080c9068607e40f889e92ee61c2414780e5044a09d464298151829034621383130106105c3038561007e104c1ae85bd03f2032406880e58e462054088959701ca3182213c31301061584a5695cb2aca0e04b884417862648ec04144138ba20c4e10c81fb0626092ca1c441183be2ad2206d5090031102e32a86351f210ffe3a38741193d0ff65218c3d00b226921fdd39106390fd6074823d26890fbe11d919a87db242c46642e98d3a0ba201bc225006d0fae176875e87cf027401e915100350f161ae926907370f141cd910106ba35ba1e2c35d086211421cdc35d252235bc187852d0622003c19f843103a63c52199c7d509d90c2e7918aa2820f1734ae597c32f81021e1858e7501920d8c1b291d5010e58fc3ad8605076252643978579020e16ecbb18c6d0df61dc44078278820f0d8c8ea8e7506ca021cb1f83b10a36059c302875b0e5e1c34b4193cf0af21c940b19499068630c45a182b1020e5b94a048f66820f45541b24087a3aa0c2c0fe8087078a00bc8064087861613248ea81fd01920e6c19984b70a2614549e3871d0e361d4c0b181670b9a52b4ae582c5020e021c186987f05463a44912439b86160ef42e694ad2f860e6a1dec7530dea144a199c30b019207a43ac9897085a5f1c384859d30fd0c2eb3483652d2a0ec497a429f8ea61732060c6050c0e020c2de83b5074e0ec4186856101920ef41858d5f0a8e0e6c14f951b0e4a17dc19984b511a60074060819107f50ef63028607010616f41da83b10ac203241de82c7058a08ec13a83e507ce4aacad2839a87cf1e44642848b2ea90f965fe928927290f0646b85952ead0ef6041839d876a3b4a1cdc08307620e449558163076a58fc1ae80c907361c942fb439b90b630c4769439592a21b4c4ae439181060ec442d96090ac25f0ca5692b5288e07a41c1c12302de30c21c0c271021d067601e819c86ef1afc162435980563a2218dd0810d9641f216ad49f22d602ea148ce5712650a267588f71073a3e3a12dc3bd2362006212cd3a10f56001446842218dd2114a090c2871a62588429e82212992004c090872b22d5083e15e904483ff1a4c0bd86430c92430a0efc377136906ae76987311ddd053688786cd222104d687d910b081e3e2205ac6df0dd6114a00cc135153e26dc00c80b5158a585c5614135803202d456289b704e2299c0fb894d030207e456587432afa2b0a05ac14d03f6253405a8ab1003204d454f837d136d053609a8a9f003226dc3a3818305ca02d45588477118e2b2a09ad68b016a2ac400c89b703f22b2c1c18380816b006409a8ac9016a2a7c66489b6816b07e44db8acb003204d456480b5129a11d41c84135aca611fc09a953902ca483c0b1875b153e02d46c880190e8e26dc17287e323821f9c3eb96151582253446f81f106ca293c42481a903562a3c0a692eb0ac20b520a6c01905460a840ff951d14fa45d4b7b820f042e5a741fc4135953e02d46c880190e8e0b943f488810fd620244a69615158202ac21288e1159604d42ec8c9d24ca1a1469f86af0b2215f42c08319274a01aca9088010ffe29f440888610d520a2205ac0b5159226dc00c8cc903ee2a7a05ac9b703f62b2c00c867d08fe0534b34875d159e077c54f4019803257b400c80b53099080e34d801a816b07dc4db8019129a02d400c820307222b2a101c1f900322a7c7f495ed003102d62348ac280332b3456480b503f625341018ab100322b044db80590156) (q (ReplayFast.packedGroup 6 0x6dc05f82790c9a14cc5ed8109014237d4ad1889a836f01b41c580b30b8e1384b6b92e902c6059c0788083029604943628275105612345ed830b044a020c2d581091bea1b6cc428431286e1ca4855414ba5d2059cb6b84e10ea6043c6e18d35043209d42939743091a59c4b534125810624bc5ed8db10246433c46595bb0c4a37d4bb5822504ea1234212941f035a06643d187632daa3f4205fc2a50a261c02059c0bf010602cc11285ab03fa09fc39381e7024a0a946ab823b292a30c413d814b036d09fe0fe80bf010602cc11285ab024a0a946ab823b292a09ec27c81b78dae09fc08b4125817e572c04180b3044a01b41c581b7076e136c0928df52b4e028404a83f31ef909fe8678217b10a628426c8066836f04946fa95a70142025419c8431025324bc7be41259f320f3a05fc0b304ea020c092848d2b9604a46fa84370862532c03681fd17b657fc38380bf0be213e41d583731efa028492f82af033f14440be4129816609d40418125091a01b4112838b156a3e640fe8707268e0eac218892f283e34d473f412580da09fc5ed40b38106043c16397851eca0284208404f810601b41c5826904de049402797850142309c83690990aba398c7e2807382be208a027c125016601cc227804f025209bc134808300da16ac3a985c709c2149cba18701021e139c9b885131eca3a44a968d83125e5cf4bae8109118e319a092c04f0cf209a4064806d033e171c17782c10192095c0f38124833f09a416340b3809e09a4064806d036e085c027806d033e06dc13480b30c39067e027806d010606dc134829f01662dbc0cf429f8192085e16385c70b7e4ba437282c10a8e058c10b80f10545067e041806d009e09bc13481b70166309c841407384d201b4b6b84cb2f0a067a027c26f04d2020c24684cb00da09bc041848d04fe01cc0278e7880e709bc0418a11091a09a4039903114ea2d9c5a889d72c2e2da2039c26f010628442468269021e3474bc08b6680db01cc2af852f0b9a0a7cba185030ac2020c0c78531061201b404e808303fa569cbfc8595287a05dc1f98225065901b604e8083021e370c9038225070e0cb4ad3985900d90c26039855f0b9a0a7cba18503013a1584041818f0a6214b4184822503fa5fe42ca943d065a0fcc90380951bea6164b9743f3849e3a447fe432d813a0064c2197d50c0632cc77c4309ae86043c196830907e63a442168930861302742068eb314d50a7e18480730b9a1bec3728503013a15842af853104ae17c414f842d09c6521c2cc429f80e6173437d85610106140c18482570be20a7c152809d0abe063c2d5848d0b3210c46fa81168b3340444fd8018861301cc2e686fb053e0a94281855f0ac2020c0c785ab11361a5469a848d086e10cc6fa8309125e0422281c0730abe006a039c0730a0617343a986f524b9140e00d80728217021c24281e880e717349e694111176169403980830216063c5ed812302de564c2ca8b431bea1b22085c7530dea1662039c5a5021650442819561117617349348087090a07a41ae800b04d201ca2d2c5cd11764f343a986fb314e166642d851902ce048a2cac09d0142616a0c7c1f704d609c42cc8595031e07e417381ed117623b4583459b912612322cac2770b2a1664138826b03ee07e417582e703da22ec47683030cc6365cbc183208b331654138827703ee1714a9a82e703da124423585992b4e0c822ccc10f1a391656173875524d20ec413897270b7e4c0c2b081f701923b4c0f684508b272a7455f9261156d162e34d88668183020c91d85c5018115e62c2945e8ad30bac0c845598ac248da2aad2a319960a6a2a9c8ff0eee1b2402192108a9322d43da4513855a1adcbc2439d873a5e0a14fd63f053e144a205c6c5081515168ba8278884f1b74213454380a205f229bd36f24ba343400d4533890259da262ce5920fe0d5c83d44b3a7b2020a24ccda703f909662ab813104b20bf2236c5c10b76469444d42f785ce3b7a149c183212a514213ec27d131207dc149427d852630ec23a81f9187e4dac42e87ed04f90a4e61d8a1319922f6213ed58717b207b4b5a8b288107013404142538b4a12620a9d11703a612ca026c04d0035049613e8254809b14cc37b810b0dea629c2af81fb0186049434d804d2822172c45d815306ba0f9c97b8e4b044a40bc60541538a661bdc0fd804d06621bd4149815303ee22942af85cb024a1a6c39880af0dba0a743748361098a24441348c13055a5634a73404d824a1a6c29986f702161bd4c5380af0dba1ba42af85bf009a122c0fb8428824b14cc37b810b015e1b74374855f0e6207ec1b183650e12132429b85bf076a0c3417b82531f7607dc236812504f114de1b281fb09920d8c29986f5314e1bdc14981530dee07dc0fd88a512221bd414986dd0f6a157c2e58731015e14dc13493c7087a59d47574537a472135413c91751826563476a8f591e9101360268893091514ce2af81fb0a66042c29b95cb2f861914328453783f650e2299c1fb049250e2293c10b30d5147ea4583ba8a370ce419d85372c9d0b6608d87b129ca0b6412e8d651b31066e020819a8a2f0e2c04e89fa8a2b60ac52145078ed6092407b44f7ad1249a407b44f59f32390423b83d286370c6c8414233a21608cc83d44f383f602642e8848c81d7145c07544f1a0aa) (ReplayFast.packedGroup 6 0x2cc0fe81d901d2044c2ad803b005606643d187ab22961fe40368fe3008e38dc0d081a521b2094429285730ae204947c68015221a12dc37d814b036f510c2e640159fc6011c6ed855b005606643d488790f561de40278421032a18fc31e90ff0d8a1cec363867d087a0fac00a88bd089e494c2b095a6824b013405981fd03b203a4089855b005606643d1914b00da3f8c02381a50ace068412887ab0ff200ec0648247098635ec78d910d038e082c80d90b10b3a079c2b0873504f101b6074804d016607f40ec81130ab600ac0cc87ab0ff21e8c3e5914b007636940ed8fb7024a079c0db806d1e8635ec7f0962f0986052cb158ec480db4fac64b8fdf04a201b437287c4836f013c02680b303fa076407481130ab600ac0cc87a3229636940ed8fb70076091c7a193eb1b523f7a092c0e9009a02cc0fe81d90226156c01581990f46452c6d2803b1f62049412381c71d8a4c0c0db4125809e013405981fd03b2369409241db81d2013c02680b303fa0764089855b005606643d1914b1b4a00ec11d8191024b2f6c7d881c71b4a16ac76285ed26060d540a541139fce4454c188e8a81d30134059803b03fa0894089819103b2049411b80e91c3e38e426181c71c2104967f391151d16407c6d281c70f663c7c3fc812483230a1c0c88ca9003a12a2092d303013a42d41c58d8e81d3044c112804d016607f401d8237024a3d0c26180e91d8a12a40c881c71f610496089804d016607f40ec803b03b63694092914b10d603920edc2250256130c0748f1b0952071c0c8901a824b08dc02680b303fa07642b78da5229621ac0ed94150249076e02680b303fa07646d287b30ff208dc3198899024b0494856962f1f1104960898225024a076c74993031ee1076e26183f51df1049602680b303fa00ec04481c7024a03a41fa84a92eea06460f3889b2905049602680c9009e3dc47a685610b3a079ca5687751135045e218851a81cb1a0c0724113844a013405981fd03b200ec6cd84c31af658bc08588f5044a1b04bf48117045a019c08941179fce4ff488a4113a0923edc823815f2c55042e9468f1e80c70fd429d403b8166013401d84c9009e07f438393030ac23b4c43e81e70f6e52b41d8973300c6605c085879311ce064412987d882170134027811280c700ec2b080b3009a52b42ce804f03fa018c064844f0d4a365cb3f853a80c7013c13a846b00764c0c0ac9816807700ec08b803b021609d40278063024a0e2c2358ed322ce1244aaa412584ea08941e7849108d620e201dc10b044a01340598063281604940db823d007619a4a71851709a60f3a0dbc0b3009a049411281fd03b2433c36d815903321e8c0db914b029506de67a818f83b65c020acc04f1b51052e8588fc91b4a39a2092c04f1b52569a085c04f009a018c86785ab024a0224261853b0db617b40cc87a30f965e0c02684c331426214ad3804f0b3a586c918827b045e019c0858569121d0496027804d0166018c86781fd024a1734769811703ce459c0a58bcd00e60acc5b1414b93f6541c31c959d2b82056429d4125871602cc8678117017f05dc039ce5920fe3f04039906080c70134027806304de044c031826f009e02cc13495a7086a11ac1194063809a02cc0fe8bdb0e0e013c03180bf0fc20e2c1d783ab024a569c1e683cf02ee09d42354125889e36a4bf381178c3e028205fc04d01662f6c031804f017e042e14a804d016607f40f3804f1b521f1205fd5a7017e09d411e846b2e025fca05fd19b2b3a2f2c5b34063809a02cc0fe81e7009e0894ae0919b052a1f1429d82330cb61d9403197c28167013c13b849104ee013c23580bf05ce02cc2b08117031e1734a56839c817f07b4173827104d609dc026804f017e042c08b818f2f8610ba08bc2eb03da0b9c059930304e209aca1c8ed50e6623b2085c04f04ee11aa059c27104d609dc026804f05ce07b4ad380b3031e5f0c05f846b085d02fe6cb8320816709dc05995a703da0b9c138826b009a5f6405f83af01e35b3476940bf8776527c261883b1eb22992059c04d0b9a0b240c786f50662145a036d8050f890136398801b016608fc026806d116a092414e8275044a4c0c0fb804f1502154c05080bf07160f3a05fc225009a4bd4198931d0dea3cbc23590648167006c2af9439016615243be86568167006c03694390dee07dc39880af116a0a7415687371eca013c54085ab0ba654b49a98d82813f105c13c406d8036392c02681f70e62013c05986f7015e47f403682ad29cd01b613a931d013d013e036804f251e02ce059801a809f01b405f802f01061384a9a804f0dee157c1de92e90d36058c0b380cb091a47f43bf80f10c8e10a2078c55f024502fe02780b38abe50e4be182750ca1013e036804f0ac200bc1d8885b256a52b4ae597c301660d0c0918bdb02de564c61882a1056247aa059c0b3021601b4027802f0762216cbe18561295a4ad41c140b3809e158403683b110b600bca568bdb00da013c1d8885b005e16ac7cc8116809f020c027827704e2063c05f80b3184e043c0ef8f908167013c041818f070202fc13b82710166621431a89c6817f013c138810f0106013c4dd818f016709c413582770d7a1044a968dbd14be45bc6c2404f81060324036838b0b56013c05987530b8e1384b6b92e902c6059c078814b024a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c4b66804f003a181c0fc81fb01425e141588275047a0f4c2aa829b00820eacae6404f809e01b400a81f101e101b64bb8014809f013c00a801d0106181c0fc81fb00da3e64bc28df52b4e09d41e980410a32059cb418099086202e40944099803a020c00a860503f6571c19d851f283101b600a81fb003a013c302860700da026447c801503f60074041804f014201b404e860720fa034cb1f851909e605940438431125e2ad2043c0150b8616f40fd80c92512181430385dd13e901b628b83bb0031013e00e8083002a07ec2fa8669163e013c0508eed20fe3f04830905f2db1013e00a81fb0cd2007404186050c0e07e47cc97851bea569c13a88f9091a3df42188ffc808b0114026401d817e16742b0804f002a07ec06486050c0e021c9e7801d0ab207c40de93330782035c0d480b9087e07e42d580750c423df403640bf802a07ecb20801d1da502e600a86050c0e1c8c13a88f8810f007400a81fb2c8216ec05f80112e1e3b4a00ec01503f602e465082a5009e15840f886050c0e07e406485ab010e06a42ce80d7267606f4a5383e50022007405f93cf0ab20dfc31088d300ea01b65298aa300da0b743f191c110922b4205fc56104860052043c01503f6590405c91391942013c1a185610c0a181c06485f52ea6021c2e285bb0ffa004c23d98431d623b140398f1a810f013c00a81fb2c821584302860703f20324a4a8489017e1b643c880870a320d740b197891bd102fe1d884ea8173013c00a8d7b018101b61ca8aa3132649844cc404f802a07ecb2085610c0a181c0fc9269274e0c54b3f85c50b7a0044009970f009e58fc28c858b02c601b47699495091230c435d8ab507f201d2039c237301501b600a92690b7a158418a80112e1e0e7493483a7002a181c9d3804f0a32059cb4181630b8a1584302963f0b1616f418a80112e1e004cb3f81fb2c8207c40fc80c90b560a94a4a82c7091230c4a2b86bb04ea0fe439286a10af60c6436c862100da01d45298aa3104a4a1a036c62100da2a8c5f484c717dd01b656d8ad1098e557457b404f802a49a42de8561062a0044b8785c5274e07ecb20804f00e601b42358ed509121e44baa4073802a17140fc8da9058e0e72027c01524d216f42b0831500225c3c2e293a703f659040fc80d3009e36a41638ed6809f005493485c501a607e47cc85bd0ac20c54008970f274e07ecb2085f50b5601b4027846b2d7e422a036c0150c0e07ec06482750721013e3108cf1157a013c8928feb1e563a541a48551004e2a7472f97af3015013e4f3804f08ea09f49308c32809f284c9308a0c809b127477940419c8261a4ab4828f1eed00ce796980b1d8d005602680150106158402793cd0b9601b412b850b02de0104806889b05ce00ccbb584a9002612ca036c015009a174400a80830ac254c4027c04100660054041804d0992013c1d883b500da01cc76992ef0f6e0fa4059853b1eb215a405c40b394e229ac25f8a6e813f3eec06840738066043a036c01501060c340208033009a158437b86e504ae0b9c036858d00e61cb412a8d390c4d01ce02086e50de216fc00a80830066158402680c928ea027a036c04d002a020c26480330762010437282e700e6095c37886f7054a16fc2b080c9009e01b40c881e71b360bbc1e084171e9201d47a54073a4b20b02036c0150106013412b82e700821bdc15283b5076200cc1a1804f03b21b6471f86b100da5d4c461823702623d2a036c07508423a446cd8112808300cc00a80830ac21734a5683b508f100ce00a8083009a1584027827504e209a401985cd2b965f0ca5685c92aca1d7c21f9447061a165c0f4867b04761264219843d06c500ce00a808300820d742278275009a00cc0f486f1048e12dc152804f04e212541128343019216ac0fe81d9022601b4212926300e60bbc2e980b308423d0ca928f7e81672a8c9a98c8280e715843fe9411201a172c441801301ea59d2036c04104ea013c245404184ea0054026803303d2091c04193c7009e09c4112913903fa0764089855b03321e8c8a5803b190a0054027804d04e207f40ec803304ea07a41238083044a4f1c89c81130ab606643d1914b00760af4aff849501920a942d594dd29b64d4c2e985d905de05245109739003100ee7ef91071b4a3a0a019c04f009a005413882750106158445a82490dd2191cb208033190a122cc0b4033819207f476982550b3a224a00ac04f002a157c0199303007609d41248ed308d652b498e9816807700cc2648015116a4c0c2af80b3009a032402794390dee1ba40fe87071da616740f384270af2224cc0b845f26ba29e456b89571ac62ae2019c033002a569c34d804f092100ce00a80b3009a00ec360809d071600cca1c86f7017d00ce00a8275009e013405981fd0d82076445a80c902b2511c1c58647006611ac86a8e831fbe19cc856403b809a02cc0fe80150192013c01d82750492092c11f804100da157c37a93c5295a55946d3406d820e4c74235981680770134059801528721bdc0bb8eed20be1b040394015809a02cc0fe81d901d2044c01d855b002a01b470f8247098635ec7088e85006206643d587f9041658bc734406d809a02cc00a8e871c5e07f40ec80e90226156c01d831d0f461eac8a587f91f0600140368e8508421e6a036c4b70df606dc7344015809a) (ReplayFast.packedGroup 6 0xfdc2b792b71dc5009678f8025081e3c540a180051e39009678f8035232a1e943b387a30ec6154404c8f072a1e508c0028f1d1c2200942a887d127164e946b9812f26d202ac940883681333c7c1a38f171df200d48ca87a910f21e8c413855101f20d7404c810116ce3c548c3824e81330d1c78b8ef906ba0c6401a91950f5221e43d188270aa2040478a84311c22307c17387d101320a4c5e841439df200d48ca87a30aa2108478c81af1e1e0bcc2c88ec50ade240c316885e80bf3be401a91950f561de43d185510ac6082c00280cb1dc6083402f8a99025e04b40a18f1504123bba0a1c7cb19d6038c2ef8143014a070a106c0050d360d0c31b92a70026225478a84091e32553c777420b9e3615443cd420982623c5c124869b09a907e60c3962524a2467a0f4c3d71cee0d2c74341df8aa24ae20edd80d1f1900962a6860f05ea08dcb2a84e5004a1e8c2d69552838f100c2008f90837b1fbc7b2409181223a220dbc0dd06aa2fb20d2c4111ec9066e2358fe883230114570418f8e06144c7b2417983660aba0bbd0bf056a2fca0b7c02d060d0566af785fc829b2cdc6358c07285e470c25a414b8492006a0a4c1d31e6104fe7b28d110262073a094c0e729dd049669a8107800a041a071c0e309f9045e112945c822b02e469a803f2c02041e10c8eee81eb001422592091ddd03c60028eee81d3001429540df9ada053206ecd771c21035e0518e1081a30b9cc1940c18482596a05fc45d13c901a606c861100d21d8205cc0052166030405c9009017e08940689061024240ec11580f081a3089411884c31ee102fe05c9009216239a464987a3229602fc06b80df01a21be406e40d1817240248588e6919261e8c8a580bf0b4e035c06f853d0a5e14d4c1390b501d20344078c2191ee1034685a8e6901e20b9c06882c681e342c408890ad0a7a1b14b4287d509ca4f4485540e98172402403c98272162064c04e97ab2b1a030cc118f712716044484e90ad068206e421b833281bf02e480490b11cd2324c3d1914b017e169c00283b9022a006206ec8ad289102fe05c9009017e3202069d7970fce225ca7240d19cd2034485882250492324c00d87a304ae452c05f40d1800a42c405c900903f6313473480d304f607c4068982702f23204b3180d7050e482481d8f710456324c3d187cb045e42d412493fe81af001485981d120c1034e05c900911c6034600290b30183074c77c40bf83b2052a05cc1c9000a42ca051c0051aed027e1ae81168137124c1b640998aa213ec292863c812b0d3c4924087ae02063c85a841b1ee1020e0f388f080ef14f430b861b273d007e00f807900ee0dda036c44b19023bba033ce8903a60724a7c8e10809f00f404d404d89de110a022c9c101fe29c2020c337238e5e62019c26709550076bcc91af066d005622c94b6800b0054002804d0df602e46bd8041003a020c25e95a70066013c0fc80448067005400e80412b4e001402686fb097a0a9404181f903f616ac310803309b6164a019c005009a1bec00a81f900820b1c112801d2b4e130458f808303f617d417d985900650106002804d002a07e402082752509010600e8083091a007400a804d000a343486784c1163e35ec37d84bd010607c4302860703f207ec2fa85ab012a089411d80670d42529c036827b29b21aec27587bf042a085c020406d800a013437d949480cf013400e8083002a07e43038605000a1bec04a823b04d2089468684c1163e35ec0fd80c90bea1b542f4843b06de10cc6fa80872aa2228c0cd83d4809b001400a801d0106181430381fb0192013403680670b761704372859a812b09e4161828b2d79019e036804d000a005400e80830c0a181c0fc85f5091a24741638d35292a089411d827b219e06b40cc87a30f960254c428067045e628204ac1990f4a1d9c55a8dfb125e602ca1184311f8e3f5420e8fd880db001400a860503f207ec064827508da0b1a026c0152c7e0134027c015003a569c00280830c0a07ec064846b07c611b405c9660809b00540fd804d009e171404e404f809a005400281fb2c5207e400e80832c7e569c15280b925422f7a026c01503f207c400e80832b4e58fcac796312d5256aa022d7011a250106aa88bd1185224f49524005802a007404186050c0e07e40fd80c90bea00142e285bb0b82027458f804130b201141128275009a1b2435b88cf112612ec5088032808b005400285c503f60074041804130b2027458f85c10b7618140fc80c90bea05dc04f810f0089010600a80050b8216ec00e81f10c0a181c0fc81fb01920284020845108c20ab2020c041000a0054302801d1bea0aa4ad381fb0b8a0274041860704ea09a44078da9049e123447997431d2204fc2cc4041800a0054302801d1bea0aa405095a70b8216ec2e2808303e2181c0fc81fb0192043c6e1965d047a36a425894ed2e861b8c54b96ab0a2d001600a801d03f607e4310804f01f201b404c8df52b4e028422782191ad65e1415c82b11c822c7c867988504ea08f413d819907a6019c3d180410c22452c3e5820d0412001406f80dd059e1e5c12280a32d0602542b381a501523dda04cc01503f200740418f99009e07ec08782252b5e0262036c015003a020c02781fb2cb201b40fc8f992cca026600e8b1f010600540fd85f5009a417c1e7406d802a)) (q (ReplayFast.packedGroup 6 0x28c8009109115a074c64080088147006c00281ef0016030c05188ad190200245f680dd00622f0c2a883571bb1028e002800b0cfa030ca1387c9004e08641ab87cf0a3a04c45054027abea3a22005c1f703f607bc002801b01f6033c06680270146052c11f806d0896452429a93ab02e6053c0a3800b0202042c9749669139e56340dc87891575042e00580fb03f607bc00280a30296112c00d823f22920504066817304d2009c55d810b089e13d4262410b83f6270c55582cb030606ec17287e70fd61f5c44b8a8702360a0459d8160801703ec00280a30296112c0f78fcb00da168400d8269001604060fd80050146052c22581a901f607bc066817315020534a6e8fe91555002e29e85352892002cb3440a38036040405185370dda1342051c00503f607bc00d80fb019e033413c8101020a028c10e96bd146e623480041059902609c43493ff04c605ea080c01b000a07bc97b806c81f707ec00d80050146030c00480d71dde509c5f6955900622f0c1528249043a064c2a88dd904f25af43c68343036e0d5c37c98a7022a533c2478cf880a7030c02940a3800a07bc29780fb2d9a32040048bed0036028c2b18bc3017246c41ff40fba84e07bc297806d03f6006c013814b2a5a1f3a07ac18702b1025e0988f6480cb019404b40e7800a125a040c0812966093a06fcee703a6416a026c443009a248c1f14099800a4baa00fc01f000a026488987c9304e074424b966320fe08647c680df017203d488a812b084607c439496cd01cd03d603c824927fe5c3a06fc01f013200143e481fb04bd036eb6591168133007c0028bec809f037c18d401f83e20014027801f284d009e12584c2803f07ec013804f003e02741c581c9017217d471c83ff1f61007e04c804f000a112c00f93c92ede009c0fd819d0392404c1c985911a6a3d34975803d01b6158c2a885f5293e03d436284970b720c7cb7788750c165cec80a40f5800a4f243c8976e803f158c9e4800503f61d6c42d860907ce56542f18413005e007a06dc0c929164bea04cc099009e009c2fa80db024a1b6c07d80f5017103ee092802703f617d40ce81c91e9a407c80c90130b220e4c10f40f58392407c80c83990d96148a06dc2190132013c00281fb0f9e1bfc3798f730171026602781fb068602640ce936306860bfc08a80270aa217d406d8b7d046e0c743d388772eda1b2c1fd8529039216e41c9901281b700143e74099a7d2009a027c099000a609cb318c4d1902116ca248099275632040028c4d08b6609cb3181fb00f2482406d80f50a5e5b3401386db05fa1eac3fc80fb009e02e4c50988506aa46cc8bd40fb871603ec05c98a122f6621207dc34323dd03d604c800500f24eac6268c81304e598c22d852f0b1e5b340fd920901b6009c2a881fb0bea1b6c17e980b0f461eac3d28fdb1e8638bc41387f90ece473c2c380b90a4a013c1d9838b1fc2087c4488fe7278a3f7206dc22527fe552c29d4099804e01ce0e9800880d307a4ad84039800a509a013c039017201a4013406b845608dc8258445222d01a6002803900d20d0c08a8f8f00e63a242a8806b1fc901a600280731d1215440fd8fe500d20262039c005221201cc7448009006215440fd85f51fca036c04ccf8f1a6a03d2039c00522123a240028357005615442fa8fe53016036c11280fa807315440028073013200e42a880050bea44241a88fe53016342c11288710ff20c1c20c80fb89863e3a039c07306aa3a22039c0051fca026401c85f5301608942618e8900d23e3a035c005005217d42b78069068653ec1aa80b909d2445c11b819503be440433e809f086258f42434069800a00a42fa980b204a01cc112823104a2445c84082e72765009e00285f5001207c4a138eef01ba009c0e996cd1a6a3e3c87a82f300d62f0c5f680470aa2036c884806902d60e6ca7d93151cbe602c07d886a81b70d5c0988e5e80d300145f6855101ba00240f88eef1786011c2b794272d9a074c87a82f31a6a3e3c01385f51a1a352c11b831d00e61e8c3d483432296209c034887902023554825910104a20fba065c41b04b102660f880050bea0024a138bed1aee074cb668fe5236e0ffa02fc35121810026002805f00120bfca1396cd04b5017e0ec80091c22001478e8f1b1d8a00d61898da4804b11dc2378eda8013009478b812f1d6200240988e108013009478b80351e3e00243418f1a8013001478e812f1d6200d478f831d0f561e3c74980251e2e106c08280d91dc600243d4887910861e8c8ae838d1e2a3be429086c50d963c640d78f0f07ee3a44212849308fa477c28082aa806b00147778ef90ac604bc75880251e2e05d477180d90456082c20184151e2a3c6430c86f904921962012c0251ad63be475880250ac63c6c70880351e0e01240658ee30456036402f40359df23ac40128e111e36158c0778013112a3c5406d80cb1dc608ac02f80471d89009677c8f1b004a00d4112965b1d2500d678d8099004b3c7c01a810b004a3ac4097cd3501e1026678f8f1b006a3be401283f51d6100d61a181151d620c743d18827046e156c3d4887902023c5401a8099086218da04cc31d0f5221e411b855b07ee3b8c68a938e806b0d0c08a8eb1063a1e8c4138ef9046e156c3d4887902023c542108f19035e4e9c7878f1d05e6164431b84311d8a) (q (ReplayFast.packedGroup 6 0x58605b864b14c502de13b864b0c8619240d2831f04aa1be40308161039a02dc15989b2816f11a45548a950256295c05b81a7266907364e1846915f5058632586490c860694121831f04ee043c27084dd003256b40b08af515b254b41b48f8482c3138400c84dd0c8619240d282550556090c0e681fb02c202bc0a592c52ae254ba0e6c6490c86069412182550c961be40e68aa114a20a9c99a8a9103c306a41378302839b138400c84dd0df212f4321864b05ae2a9c525826f06d24b5c93a8a8b034f06a418141a58dbe1ed204cc64b021d018604c87b504ee2a8c0db80610c92190c121800501321d3c19984bd0e060a9418f8ae304ee2b4414f95d12be20e7c55a971b003101863248643000a02643a78333097a1c0c152827704aa0c7c5718a530ba62a04570874900c20b8c0d381b70fc602a493c91c1039a0782030c6430c920c7c5718ae10e920ccc25e827704aa294c3258243000a0694ada8be703c6492c69f8367063229b40308d8313764b4c5e84333866609dc3218649063e2b8c12181b715462b4414f8187249a1d2c17195d12be22b843f58ab510125c6c925839700310cce199827705662a8a199c64b14d50c56321864905070c7c07340998c9629ac14187dd0fc61adc37082770c960264155831515c60ccc92b428384ee1adc32586e1062a1ad41378282862b043c18a428385060cce1538a9285072a4c53f828315bd0cc600294bc865b00146b0401b830e006a192c0050a0d08262978208864300148f4431b8d260d1216cc36f08a50b3e1a1878885970014bdc4221846e0fea042c23b0109082e1c582ca841314f411041bda6c613a4382418d921e07aa09ec09d027905b62c194c6827b0b2c00440618cda0184131848302da584425c83248273082487b820a823757048c6853a80bb1c44aae40298fae54743ca811b03061d1c44e8661059e04e409e94c528f61a2416c80d9008e00a42b7854d0c2201743b987cb16fe217cb6e86ad0319007600e81bd09fe3854c388a8c803b006400e91b5151a26ec02c81b6862b360c5dd8f6486272a34005406584a23572000c00100c90c2e00085ee8613000490442fb80020d32048c0912fe10bd6000832085df00042b442d58122105a110c0910441097e000825e8597000420642c980020b5215cc00107f907ce00081f283ff02440ff42b580022372011c0910045048e000812285630004c2142ab8002188212bc00104ad04260008108855300046d842a380022f6a150c0012e690a7e0009744853b02443c6429b8122620214ac001293d0a2e000948a85030244bdf427f8122224a13ec0910ee1099e0008dbc84c702448dd425381224692125c0012bfd09160009316848702446a3424181223eea114c0911ec1087e000916a813b000404e41fd800207f210ec0011189085e00088c0842b00044b3420d800225ba105c00112c10826000896a840f000449c42038122151a0fdc001128907de000895e83e300044c741ef8002268a0f4c0011309077e000897883bb00044c141bf8002261a0ddc001133506e6000899e836f00044a841ab8002265a0d2c00112f50676000899c832700044d0417b800225fa0b9c00112d905ae000897282c300044aa4151800226520a7c001128d053600089a8829700044a44147800225620a1c001126d04be000895a825700044ab40f38002252a071c0011349033e0008974819b00044d340c9800225f2061c001130102c60008952815f00044a740a380022572048c001019101ae69885a12771019e047800880a716cc00340318c5e197c22a8206803706044f8400b821e0692003c01f15750006033800b0002014c018801b0296001c035805b83a241fa005c34300ce001e0618001044a014c660814b03a23f02000c01b00023f8c74380470062130c7c686290db6014c2ab800b0186033406780070332330402d87a30262452c0fb91070d364ecc53a825101620682003cf8d0462076c095907e8003019c0188053019e033400584c30db6155c06180a31e8602440798fd3025e066454c87a30f561eb400387cb0ef200040988fdf0d36077453a8fdd0afa02bc7db861301c637e43d0827b04523ec2057c0af28b904be118822b1f823edc095c61b07da5d2a079c03109863d0c02980c3271607440e4822b1f823ec40908fb68147011c01884c30db6030c04880a300ba09443bd88732e5207dc9d4409180620d0c035c35509d202e2029c031000a3a248898053044a130c7c78237222e3f94035809106ae53ec05c80f3221101ae0028053006208942618f8f0456412c11b911722263a2401580c30146033412880cf2e95014e018800500a608647c74053800a3a2401591130aa206643d587790186014c884813106ae0002029c0051d12444c2a880c3171600c403580b906aa014a035c03d01de006a018c005001600240d58d7717da074c01883430122160c1ab8115017244247c7806b0296080c53a406b800a01aa018c009000a35dc0d58bc3008e2fb42a881d305ce00c4061805301461dbc112815082170a2421196ae80cf001474480670203074472c406783ee006c1248005020207bc002801b04f2019c01388ad037d041607d8e58820307bc00d80d704de033c0668105004d03ee00281d11d11028e8078d54801707dc0f7800b000a09d4137801b2766) (ReplayFast.packedGroup 6 0x1ea48ae8879032a0aa400090f52226026c02793c722260f9c1d490f5071600f4044821f1d12027c80e90db17160dc41e5809480031084154831d00021e8c8ae81c9044216bc305821f052a05a48094195832a44040e4821f2029027e04f870704ad026e1548de30a4218fc13687430cfe14a4306904b049a3a442ec809a81b73f9406d8b1d22250a663088220810b08ec04294830eba0a62035d2cf259601aa029c053157d07a60ec80608323022c05286ae823f060c17287e70f2a4e149b9410d88c604741c293691a1248fa05ac0ff08ae0cba00bc2ad00164bdc03783ad09be064437c86f5021a047c14180b5002e0cfc21b9812817b119c0f440178dd61b7c15684df00164bdc086811f002e0eb40c886f90dea02f42438f111a21005e1c480170f850a0e1e494812315047e15683a506ca04340058191023e0a0c67080b4823f1be415684df074a0eb40c886f506ca002c0e598952921043615683a5075a064437c86f500160d8424883611a223c4408f810c855b027437c86f51ddd0646270809d0321007e00f830a8553007c57142a7803e0bd2151c01f0a290a7e00f952c8533007c174428f803e0ae2091c01f0245095e00f82568213007c084428d803e0aa2142c01f05450a0e00f857684c7007c25a424b803e2e22121c01f0495081600f8a728407007c58c41ff803e31ba0fec01f15f5067600f819c8327007c0c9417b803e05ea0b9c01f02e5051e00f814683f7007c4f141e3803e30320f0c01f1385038e00f80e2819f007c06740cd803e03320eec01f1729073600f8aec8387007c58041bd803e303a0d3c01f176d069600f8c9e83231bd437c84dd09c24d840e5418f808e21920bec2290b52080a0b0c00b0f8d02de15280b682bb286472c4033901e00ca0a0c2610d8504f6257917482770a340be41379c660d5c3fd40ed9d7e08ac75440e79a563862038c071038502de00e97848167060ca9780b303ba160c23b960c81670df4559405d80ba557a033c2c72f0a16cc8404061803e07f202fcd012a261c54346404d8b061d0c23b804d110e2274b1195a8809b1e1c3cc833502ba4caa010c08f0716019a007c2750686002c3a780210166018402f83111ade3754a9f800f0026013446982990c61017e02f8061821e0084002806100161d3c28480b700161d3c6ea953f11ae3c4c4dd40b78e9e0014005834301660084be38dd5050a013429c405f8032027401080050172017cb5640b3804201841a1800b021e02cc017831119ba003c0099017095258cc4d640b3821e002c04389ba80430014030801d0016008407b8481089e0a944d982ab05ba1f9c41a89bd137626fcb98826f135d01fe005874f1269019e04e800880c301fc00f806100b20d0c00e82a500ce5b5c57d8aa90e964dcc0ae97b7120d019e00c809d00cd01fe03f80218686008203fc07f016e09d400e82c10d6e04f4005874f016502de00e822505821adc3c940b389c20b5437e407f80b2002c00294c1013a035a030c00508e60914030801d054a11cca5b8059003e01fa04cc01f155501fe13a826f16be4a5459f4061844a002c3a785e1094e1412010ca8100c20074152802115722aa40958225089e270402c82dd0fce1e540c8813a80431d3c002800b00c2089449a84bd1502113c00e82a530422a740a5850510aa215c3ca8783004226cc02c85a3026d0186227801d054a09d413b8a63296e29c2022c27504ee120c227801d054a09bc02280212fc60184a5b89d5246a2cfa030ca81170e27848d68b5c808b0014005874f097a1bf435a80b280430644a5b8d82803b002c3a7800504ee09d413792df1ff21c1417c86b7097a3374227801d29a6098c01097e3169231544194021801609d413780050042570200ec00b000a321c07382750016001413780212b82001400e81bd1ddd007613a800b000a1c1400e84e104ee3fe435b831305f23374227826f056a12f408790f10a7e2a543a482a118aa0a3c4ea401d80161d3c16582750016001438282f919ba043c7fc86b30d6e1d3c96f826f04ee10b4022850f2a2201fc00e40458902002cba18041005e15849488d6f0fe6127a005c27700150106017830e80171a6c04c8041001600143a787030d6e018432582ad031e41f420a907a80830c540ff81fc8017190c3248283016e1bd437c80610c92192c005810f1eca54b48408041083202e418b95f28083192c03086f9016e043c7b282670dbe190c324907b0d2e121412a80452d6a550a005c0b70dbe1be432580410d2e13140054041816e1bd437c86430c92192c1218255021e002c7b2952d01da138426e8019061e0102076c0610c96550c133804508ca5ad205bc16100c203b407f80b70c96043c34d8f8881db050c0d281a709c2137400c86430c92095412186f9097a018432589ab137226fc96b92c506d226c440f927501da211c0d4830323e6050425083d90d3645d44de41a7816e190c32481a5063e095412185d3097a19f44e089c3135626e40c48749040a350cb5b80a90bf220842a58db282c302dc3218649034a0c7c12a82430df212f43258a73149229a40b08a7109c2137400c8a6f25ae0da453081e124e9058632596b5029d02de030864b016e05840d3846914e1069e05b864b1359058613b84e1016e190c32481a5063e090c3258161029e29cc53482d70031)))) (q (q (ReplayFast.packedGroup 6 0x136538802f2e4617640c4874923ba4b44020801f009a29d400e8b1b16f6583c05f404d94e200bc8ee885d0fda5c8c2e992030cfa1a0c8d18a6305da113c00291170b0a4af41b2402f8082007c0178a70801b010400f8a71001a00be106801d14ea00bc8c785db03ee07b4150404b88e205b2006c74923ba5c8c901808f228a214442987130bb2175c2ea9331108a20640ad80a5014e00ac1d083a306aa153c00684a306ea012c40b400d85e601341ba800d22ba1db43f8879f07be0c1a026c36b0fe20c1c1ee83db23ad012e3d68c92808316cc362801f000a420415b8a63029e09dc0028a71003e16cc8408749031219546b6911723ba4b440f68b12804729c453b8023099a29aa011ca770e9206248ee925525a2008cbc2402f88ce0852009c10f0025007e173801e804707b4524401f854a29c453193390fd6216402082a514e2298c99c87eb10b2244c1528a7114c64ce43f588590e9a001494b84bd318e29d40b0802f003e27744908b66803f29c4531874d054a4ce43f5885900c24a5cc638a75097a00140b0802f04de1fa444087e5111a07641a1801f0046092c05f85b32a5260746a0854d0bae16242bf886b0c22452c7278da51f71008e13784bd000a058400f82c300c2012c0d9980503ce079418d8bfd024e21b492c837b0046482c267830d0ac9012e25e800502c20b0ca6c886c8083113c489402f899a0f1c4f2401f897a0fc4436401783da298a009c29f08160772008cda5008e33f2007c00f005e138400283b900264ba40b196d72a6a00443a980170a6611fca74801f0cea1b840208df51569010621884372de60a0c229401f8022003c087802f09c200141e183b900f64ba40b396d70ea6007c6978509192a24bc47283d4803f003cb6b801708fe13842998011002654d40498930802f003c01784e1000a0f0c1dc807b00264ba40b196d7089e54d415580110ea6167c14a828b0c52002c03786e11c4250840d8848d2de6012c9dd845312021974128801f002e0aa40208d8313762fe49f98bf080835154572401f94ea51545314017803e043c15580171b0603fca2a89c4803f0aac0e194550131005e20282ab1f0e387400b9455015a3d0a00bc2ab13662ffc3a1939d1549004e00784e1002600143824013801e138400980052595004e3a98011001e00bc270801d002654d49748165002e171c967947d052a523a00bc01d00de08a40274013800a0f0a007c0110ea60014009966722d2043c0b2800f003e002c97b8a3b0ac6135437c80170cae0a6c30d801920163d644ef806a803f0064009800f0022043cb3380050d8a007c04e900b035e32da00fc013008200448ea801f021e5a7482c85451d220d7a00fc0410026003c008810f2cce5a74002801f1d2206bc02d804d201650fc8bc83f880b7043c6cd404d94ea11bc4d6404180e20044009969d0ea63754a9f88d7021e007e09a810f038e5c0c7c3400f80220014009801f003202740878087001e01341b2805a801f0d94007401f8022004cb338005002e027412d401380260064002801f013a0ab4453401f8026004408780710032001404e810b0171004e0098011021e007c002804100ea3a4426a87f31b3611fc532407580020024008810f00e2001436280750ac6127c0488cbd1c3d01d600080090022043c00286c50ffa01d411a809183a63e3c88b84e5220101d600f800100120044087801925ee4af4120861b00ea1be47ac820a80eb00443a9885b0a320594a3e404180221d4c26e80f70a3201bc2b184d502c60242009c07100320d0c18080b900820c441e2853100260b3c27b83f8809b0aa4087804d0356099c2c18f8c809b0aa44dd804d15c901c604e806b8562002200fc019000a0044242801f013a003e13b810f00b6003c133828880b7043c2088288803f00440878005001603dc24084851ade0f143f982cf08223e1a008c00500b6004403586f9003d01ae02d806b186e0a9415e82bf00320aac04e82430012023c0a580af04e6051a035c0110dce016c00fc09d1ddd00463a9851902ca599c02d8325013a004423f801f114e006200fd68906220f149098d2f00261132008d66700e2123442d87530a32059c03a805b02c6599c192806b013a191c3278fa90032229c8a8835d00c2007c008828104aa2cd40be407580b60274b338325044a4d8403a80090032023c8d8835d178e5da45c5407580e21234b33407180b602743a9851902ce216c005820f0dfa544435980710382370c0048075056101c6005806b9a5e0a3202dc02f09c20ee41e192e902ce54d402d806b0c8e193c091406baa6a5304146405b8ea647c415e806a809f0014381404ba5ee051432a40018002012c6b586da80974f1c04d804b02023a22025c09b009e00042748343007a03bc31483e707524f1c2278089088a3d64025855705fa1e8c3d587a50ec61de43b3805b00e207448374071a8024e2c0c0950f1ae64e94a1180ab0cbe45343c080c680973e3c6f190f52226436c8258b8b05e64654024809501b21e8c3b08181025a012c038409b80020f9c2b181750d36343c12482e7005e6232027cd6b0003049400093c7222e0744841825703b2044c5be82250242366a000c21907ce0ecc01e93c70002087cbb74001807a4f1c000821f0f9d00061f383a907160ecc01e93c70842112411b831d0f46) (q (ReplayFast.packedGroup 6 0x14c00280768093003c11281ed00020014024805300ef02747cc838b2481012600a867d001e5bec0008075013a0a2c19e80a103a2012203ac0051ca901b60f680790612005433e81c10a7a01b413c8069001e13b414a822280db01e40e0853d0a5e07b400081e50612005433e826900da003c038c48f05de2422036c00d002a19f40028653275e3dac83f8e591ec60d540294069a7aa0052033c179036a094a026c00520aa074c7724033800a249a00ac04d00ce0184019801504ea01c40f3831a809b01a42278015009a09d4006807100da043c0204069802a09d4087806880db019ca3f803280d30134037801500ce00cc03081e7063600340369483300a01a2036c01500ce00cc03081e706360034002874f126a1b9ca3f80698f263412021c0050a7100de0a594b7025500ce00a804d0066131413b8275016d00ce0788015009a01a400080050432010c01b8d3105a201f40bf803280d301840008015009a001434d869d0d2a09d41378037010600342618f528083223c6fe83571a090056033804d008201a400a806d00b2030c15b814c80db280415b8a46802b001400a804d00820a3c034806d210101a6026800f002a01a424884c480d3003c248846b01d101060828015809a0054020806b00d10106020807500ce0a9402680051d1201dc03d80e303c607e40d2407b8b663044af8814c80ef07fc2d98c7080eb019c02682a5051e010403a80c3028607c40c192570bb21fac9a9885900da0f4400781ee80eb016450095f1144d01060338061268e00560338071002a01ec03a828f054a01840ec804d010a0164500818705ba1f944468041033628fa020c0050a02003c020806d00ed021603081d9000a030c0a1818305ba1fac3f28859111a0f440f7800f00da053403bd5290c52036a00ac075054a019c0268077010a016406181ef002a06e2042ca011472005451f407780ea0a3c1528067009a003c036807703e60d5c02c80f5140101de0268067054a0c6403a828f001e01b403081d9000a01dc02c8a01030e44841aa9109022a01fe68780da80ef030c0a181b903060b74081811d0fce20d496c407580ea013403b95a680f7091c068842880ef01c40338061000a03740f3803d059101d6033806100e2079418c804d089e01dc17f83c50002123421c843700f601d4157850d0a2204ec075407b95020d6c40588070fda215c13181e301864dac6044077891a019c038804d086210e421b8491089e01840f3800f19f601d499482af010a1ce428682651cde2eb45188bf9269606aa03ac00f03660b12038c04d00df00143e48027284e0d541ab80b900024002036c5b3054601640a6406b801e1242033c2e7009a07b4138826b001a0e040358043052a019c10d8f6880d70b9c0784067800a4eac01b8001026d013e002863b00b60a42026c04f157a001413b827500c2003405b81d9009a0b1c16086f900ce34d403580db0f1501ae37c800d08221c2c3534067957a02dc03081d9009a154469a84111c3e3d0c02dc06103b215bc674404f957a001413b827500c202dc0ec804d00fe0b1a026c005003a41fc72c80531f865ca43d78da48097010c9d540379c6610ac1aa900520fe0714815403385da0bac01b8033001901261c5832731421c1c05c8005075a1ca420f910e80870b9c13b804304e2195408d800c80870cb40f682bb00ee09ac138830325ee3202010c02102850106523800f147d008e13a800c802f19fca584013831626ca006ca6b000a0034007801714c609dc53a80130c5e29da009c00d002e298c13b800f0026195488b85b314ed005e0068205000a0b6c0078016803f061c17287e7112e20d43ca8463023a499cb0c838505264da491f804900ae15f419183e122ed005e033800d001e29da006ca71003e003400b8a630046332453a801d03ba4d241544023801a07ea00bc00d03f609dc53a8a7103da00340b9820301520624a5d88570f06031c044801f01e100360a7801f00460074538800d1e925ad400b89c903da3fa4531401794e2007c011801d001a3d249b58855106a5ad40208a7500b2332453180172a2a0c640f6801f004600747a4892d054d005e0f68b14801b010400f8023003a29d400685b514e2012c9b596b510ae1e0c00b80591992298c1698043009a074c973404d83da2c42021c1ed003e00141538329041201b200bd6b5031229d44e4801713b6583c02189d6802f5ad44e4936b10ae1e0cb8e94b7002d012e00f8023003a2dda020c01f004600745bb801f0046007453a8a710082081c6648a6304d604e2020c01f0046007453a800d14e203140ea8e58805f000405c40238082008c106400d94e20104017820d0312003402596b52e3e2c6c5bd84cf24b621b2025c02f008227945388469170900be00f801d16ee007c00684bd000a1c143148a71003a29d4017804b14c63324103404b83da07dc40d8206805f007453a81892a7617e442a8715112e1d12006c04114e21d2400f802f03124774968800d003a016c58d400d801a29c401781890e9247749688a7500962c340f6959c801b29c401791dd03121d24968800d009a013c16996b2809f29c401791dd03121d2496897230bb2013c588805b83da22bc531404f94e200bc0c4874923ba4b440269203000a443c8848a491d124d1c383835d075a02e400493fd1fc9) (ReplayFast.packedGroup 6 0x16601b8343013a0e2c02bd41f00ab08941634027868601cc10c809d0716507c0258e59044a00140138e1f0242014e1158e468097001402180011c4200dc152806103b2041c07d8017035a01160e88fe51f1e369411894fc80870a9407840238046050a01bc2e7000a07b4225804b1ddd00c601180292b0e1f943dc87e7106a1d2c0308007089e005408f81910062015c02a94850352075c2d885af11d62bf4921960f0afa04345754031804600a400a95d115ad00a6011844f0052062c0188061000e625455040318046113c014874915020becb8f81d5002900a60188098804701840038023032605ec0148cc901c500a60c9874d089e120c154819d2692033402280ff0935008e0308007006e0324014848315c2008c0dd4029806e03243a5821d00c2001c1a1844f03de561c3f387ed0fae010c2458053001a09a40b5802904b9014e3e980c903de2a0407f8633298a08e414b816a808700dc0a84023816a008a01bc14b0063113c7f4401f82a22fd4ae88c62802b005400f89c100c2001c00a800f090a11fc4e389c5055626ec4d980311379007e00a844f296e26ca00cc9b3296e270200ac01f002a2b8400a844f296e2a8a00ac01f006e023c00c808d011609140448061000e113c00280150092010c7f4809915424dac3a485d9172e5c7c990885510a229ec2a585af06ce20d440e8d3f077e15b41a184bd09be2a9c029842509060bc4556811901fa0612029c8d9089e122c552867d023a04cc9834043806e023c00c801f002a01240218ad68093018400385f10e0e583c9a3832b06f2122c1ae833104f9010e00f8037155207f40e9975c802b007c01b808f003209140448061000e113c00a80431fd207f457f8ad70b665d92021d34706ba0c8200ac099155e0054554401f806e09140448061000e0d0c0ec844f000a003c242847f003e010c04c8aaf155a2a94a0e85b30c5e55f49ce80d522da03e403f806c8087010c5788b0480870b743f3889700862bbc0e685b300b9010e04680052c2e4acc0e185b3178657940ac401f848a0184003834305522b945738aa315ba50742d982e12eba007a01bc061000e00dc007848508fe06dc122814b014604bc01880b0806f113c01b401b800a0034123806d03e90056a5b931b1545001e00a801b000e010a01cc1492259001e00d800517da001c00d835701ad006e00a80072b4e001c12f806e802b006c003801503ca01ba00ac039051600040038005002a5214902918b03d500560f68049007209a400080050492159414a80150cfa001c46498271b5212340079495271a06d413f85110a8637d2024c1ed0036005433e806b058d00e601c801b03da012411d947e8093005433e801b009200146a5801b00a601640068007002a160c31982a880b3001c00a85830cfa01240f682a5089e09a40f080590d021244154800f0c5e069c0de934b0145016600280e700b205ec06980ce80bf00147af81d31d55014e00a867d0036012400280df00a607b400d8247006644e400a867d00920094248800f058a09ec11787cd0f524f9a029c00d021e37f2024c06b1a1d009600280e08037001c02497830092001400081ca800f07b40034017800a41fc0e89112800f005c029800700360adc55f80052212003c00a867d08d5006e0298017002a19f4002801b001e279c884401b9f32001e029801703b2001c00a800522123f948898e8906b200442378bd0800f01c455f8007002a017c78187e91102006c029874303b200142ff85fd0e2a160403494551fca420488b809304923a241ac904b001a057c008822b004a04547c74069800e005402f8f030fd2220402985fd002e0014034407180a6001c00a805f1e061f943f48881111a005c00285fd2a5201a6341910880bf014c00b8015000e077c10b805f037e003c55f82b72f2e1fa444087e5111a1d0c00285ff0bfa05dca948581001a1a0c315908f16fe08ec3d184f080bf077c034801480a7014c54e805f03aa00540078ab9151252da02fca9d00a6003c00385b5002a19f4038805f097a22bc55c407182aa58c202fca9d00a6003c00a80070e86017c038801b1e064a4c0598a0680e300540df8069817a3fa202fca9d0e0e03cc0038053001e2a04a9787eb0f0a005455c85b503163324b9284ad0012029c92383530171005e00a8007000a113c00b807b03be006c02f80712225005e227801700a6003c54e8fe91571005e2278079000e0014034800f157e005c0ef8bcf003624140448077284d005e0078abf002a001c15b97970fce1f9444b888d002e557c084407180e22f4a03dc015000e58349218f03028501e603b9484802f1c4400b407780ee36a402481ed001e2afc0298015000e1d0c152844f05562a7416f87e7112e017455a4077802a19f40f6804900d2003ca41893080eb00140e7913900221502038c00f00a5012602480f080db60c4028c0050a8101262278015061200040f6804904d20034028800f00da197413097851ea63da472c8f650c520aac89d945506aa2a72036c1e503da01b4024826900a2003c006830903ce005433e8071031a19547a94071801e09a40b2851128fa46740a0405183ca005433e80708093005433e8491002a19f40f281ed04f2089403681b5000201e418481e7001e0124bda824f01020844109807700ea01440cf82d880ef))) (q (ReplayFast.packedGroup 6 0x1c70f831d0f5221e400a93e11c8d00560038e4905323a52009c009044a001c01588630f561ea43c788790026445400a912b20b653ac7d34015801208940038015002e22dc06c9048802f001c8298299224900560038f5d1f3a24647d140138012089401588630f561de43d1914b1b4a00547f6801302223d1a00ac7a3229636940158009044a00547c8804b1fe60d5c01640158f46452c6d28f43022200ea006c0050012092412382252272218c3d48879001a006c00a8007222e3a8c7138e4f27c23a6200ac00d19ee00241238249044a001489c88630f5221e4006801b03a6001c70c8e071c164f8470940118f46452c005400d801209241128005048e44e443187ab0f1e001c00d800d002244ac82d8fa729d644d2008c00d003600241248225000a091c89c88630f4a1d9c3d587790f46452c138801100273fdc7c8818f2259004600b8111001f002c7f6400d803600241248225000a091c89c88630f46452c13880610032074c0ec8343001a249c69380cb004900366d28ec71d960d1c754400b83d23692004c037002a002c00484c300020034003905d1ed2004c007855106ae00ac030805b03b219f4008804908de118c21482b317e10026005800d04320084004800b2792018410c8001001a001c015801d003e00640118197004e00a40ed4027804e0032014c1d90022016c79a867d0851008eb048022803f001c1ab81da803b001c67c400b800a002c0e78009003a002c00f8b4d068600fc0188005001a605c03081f5032e072c2a0805b03ce19f42ba92bd2fda310490e401f800a0034003905d1ed2004c1ab806103b201d409f8131044e017a007c007001e08c4355400f800e00ba005c10f001a008400f801d0012158c0068007005201840cb800f0cfa002c34c804f00ce0b0a007c429190a003c67d4029800a003400384a504560132013c0071f6e08ac7a14023801e158c8f296870539007e006800906862d3400f8021800e014c70f401f80120d0c5a6800d000e076c1a18357000e00245a6801d19f2003200ec009000e1a6ca2e800f3119004e0038e590462089c70d4009800a0034003801300120b9c7a984c305ee004c003817103a600ca004c009002b006c0214009801a002400080050892001c7ab8219111e37f47c88d05008208b4341805b1e7d00260068013000a11240038009003641fc0ae844120620d5c01381708027001c82640099a6a00346cd80078026002410c8023000e003400e853a80270b9c0098023002a001c00e4013802a024c0094015802a008c0048001007a001c40a800d2bb2347472c907f1eca01240ab802b046e3f140f48010802b0024030802309ae001c0908001278e00f40068015003e09bc0098d2f01765bdc6428020803f008c00484d7002a001c0908285098601841528001278e00f4044800d2336188c1f884070552007c0108d4d04f254fcb0880bb2de21c7a004c0090c36001c01c400980520b9c00380090c3600e601c8022803b158c00e4039ad92002c95e4009801200a6003800d00c6008a004c0230182001c0048019008a09bc002802902a60a1ca41813d001e321401c4029800e002400c804504de0d0c0028449001a08dc01484a5050e520c09e800f190901161a1800508920114014404b9fde369474d4045850e0b3200bcf4701ca3e7a003c0230476012c1388061047a08fc0038343278e11240ec8001002e1b6c7b3804501f5012e11d8225000a08f411f82712272018443181d90f46452c0fa81cf1b4a1502024c0971cb1008e011801b06ca001a00ed22f003a50ea021c365003100260048018806b0d0c00c4033845a40da018c4d500163732017cf6504563ed2016d80904b100a65cd81531c7618ec341804e804f1a0c02d4023806e0182010d10b046608dc69a8f888037002401b8019800e018200ac00f05ce004e11d82c68013006c004809d051600040078037000a004c3a7801d001609d434a8049126a519c3ea4013803600dc0078023089e00540f08013138100561a1803700360024044809d002a0a940078023150201840ec844f0052329c00682690916012421281fd0032098c3a587e715fa5d24542401998122fac5cf91f9015654942234015801e00542278018802b003c01481fd00622aa2004c03700860054004401b80420014777801b000a3a2401b8d0f0036001403081d91a6a036a010c01b006e012c03081d9000a0d0c0008e21004e41fc72c906b1f86369401082191ec9009e1a18005006e006c000809d0716009c02b8fce804f000401b8219035a0d0c002806103b2006c7108027219a3a8c7d380471ee6008489a80650341009e04e838b00c20764002856f004e39cca0f8305117208943f8867d034609e2013c06103b236948a587a300aa066200dc073005e009c01b804b00c207641a181d3039200b4028801b006a3af40f38033044a6014a4187931d7e03b411698391d9500ce01b806103b200d417f800506861c84a0f401b85fe01840ec80050c7600cc006941f19ea006c124838b025225c44188eb280670184002863b03ce0894c0294830f26037c115822d006660e40124051a0fe00d4028402d804e00dc025806103b20d0c02c907f006a3eb41848f651ee63f1408b800d283e08fc1c5838f0fc23efa010c02d0f66452c3fc87a3104605bc0cc80ff0041) (q (ReplayFast.packedGroup 3 0x389a001c0110432003400380090022002c001907f000209c4002822503a23fd4895912f1f4e011c0988415006a0802005d3c9076656241274003802208640028009044a324c3d58779002a1e3c3d1914b04e2003c1ab800b0262000c2b58ff08017002c7a3400f800a00440008009044a324c00a87a3229609c40074015802208640e88011001a3d940048007049e4f24112802b002a0d5c12c841520f90056000907a8023003400281cf000a00340fa8073000a3f940048271044a00446494013882a410a006c00904e2001400382470492003400084d700c2076400980151c4a39347518ea505323a7200ace891d16) (ReplayFast.packedGroup 1 0x24000801b04e2010a000c009000a001c00680110016000c00083091c65000672c800103a23a8a000c00100120894003855103a2393c74c8e9f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37723 : (runProg 6 (evenMask 217) (s37723,get4 s37723 0) p37723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h18 h22 h40 h76 h78 h84 h86 h88 h92 h104 h106
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7439,(R u1 Z3 1)⟩,⟨Z1236,(R Z5010 u76 76),Z1236,Z1236⟩,⟨Z2139,Z5742,Z2139,Z2139⟩,⟨(R (R Z2884 u24 24) u40 40),Z6694,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R Z7716 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1469,(R (R Z5121 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2274,(R Z5845 u106 106),Z2274,Z2274⟩,⟨Z3082,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z481 u14 14),Z4466,(R (R Z7821 u40 40) u104 104),(R Z481 u14 14)⟩,⟨Z1723,(R (R Z5190 u14 14) u78 78),Z1723,Z1723⟩,⟨Z2454,(R Z6092 u116 116),Z2454,Z2454⟩,⟨Z3226,(R Z6998 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),Z4857,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,(R Z5568 u106 106),Z1918,Z1918⟩,⟨Z2658,(R (R Z6507 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3394,Z7141,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7477,(R u65 Z31 65)⟩,⟨Z1286,(R (R Z5029 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2155,(R Z5769 u106 106),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6742 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3868,Z7739,(R (R Z299 u78 78) u86 86)⟩,⟨Z1497,(R (R Z5140 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2317,(R Z5890 u83 83),Z2317,Z2317⟩,⟨Z3124,(R Z6880 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4654 u106 106),Z7839,(R u79 Z550 79)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨(R u49 Z2511 49),Z6150,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z7022,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z4898,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1948 u40 40),Z5606,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7166,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3729,Z7596,(R (R Z87 u68 68) u82 82)⟩,⟨Z1320,(R Z5053 u76 76),Z1320,Z1320⟩,⟨Z2231,Z5788,Z2231,Z2231⟩,⟨Z2991,(R Z6791 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z349,Z4011,Z7759,Z349⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5157 u14 14) u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2350,(R Z5990 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3166 127),(R Z6921 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4747 u76 76),Z618,Z618⟩,⟨Z1817,(R Z5514 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2536 113),(R Z6276 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7058 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z4917 u14 14) u76 76) u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨Z2790,Z6614,Z2790,Z2790⟩,⟨Z3538,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3767,(R (R Z7690 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u92 Z1371 92),(R (R Z5103 u14 14) u78 78),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2251,(R Z5818 u106 106),Z2251,Z2251⟩,⟨(R u63 Z3025 63),(R Z6837 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4155 u14 14) u78 78),Z7783,(R u1 Z424 1)⟩,⟨(R Z1629 u28 28),(R (R (R Z5174 u14 14) u78 78) u106 106),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2388,Z6060,Z2388,Z2388⟩,⟨Z3210,Z6961,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),Z4813,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5541,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2573 113),Z6410,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z7106,Z3317,Z3317⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4975 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z5722,Z2095,Z2095⟩,⟨(R u127 Z2834 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R (R Z7446 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z1257 u17 17),(R (R Z5014 u76 76) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2143,Z5748,Z2143,Z2143⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6716 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z247,Z3842,Z7722,Z247⟩,⟨Z1479,(R (R Z5125 u14 14) u78 78),Z1479,Z1479⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5850 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z485 u14 14),Z4494,(R (R Z7825 u40 40) u104 104),(R Z485 u14 14)⟩,⟨Z1737,Z5419,Z1737,Z1737⟩,⟨(R Z2478 u40 40),Z6100,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3232 63),Z7004,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4867,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨(R Z2671 u20 20),Z6520,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3412,(R (R Z7153 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,Z7485,(R u1 Z37 1)⟩,⟨Z1294,(R (R Z5036 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2198,(R Z5773 u106 106),Z2198,Z2198⟩,⟨Z2965,(R Z6747 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z3876,Z7746,(R u15 Z308 15)⟩,⟨(R u22 Z1502 22),(R (R Z5144 u14 14) u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2327,(R (R Z5926 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3136 63),(R Z6885 u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4690,Z7845,(R u79 Z557 79)⟩,⟨Z1796,Z5472,Z1796,Z1796⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z7026,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z1957,(R Z5633 u106 106),Z1957,Z1957⟩,⟨Z2750,Z6566,Z2750,Z2750⟩,⟨Z3493,(R Z7171 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u1 Z92 1)⟩,⟨(R u92 Z1327 92),(R (R Z5088 u14 14) u78 78),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2238,(R Z5797 u106 106),Z2238,Z2238⟩,⟨Z3002,(R Z6813 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4050 u14 14) u76 76) u78 78),Z7764,(R (R Z378 u24 24) u40 40)⟩,⟨Z1553,(R (R Z5161 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2356,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2356,Z2356⟩,⟨Z3189,(R Z6930 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4757 u14 14) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,Z5521,Z1822,Z1822⟩,⟨Z2541,Z6306,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R Z7067 u83 83),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z4952 u76 76),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2015,Z5703,Z2015,Z2015⟩,⟨(R Z2801 u86 86),(R (R Z6630 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3543,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R Z7694 u116 116),(R u1 Z200 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5107 u14 14) u78 78),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2255,Z5829,Z2255,Z2255⟩,⟨(R u127 Z3045 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4174 u14 14) u78 78),Z7793,(R u65 Z440 65)⟩,⟨(R u92 Z1645 92),(R (R Z5178 u14 14) u78 78),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2398 u78 78),Z6072,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3214,Z6969,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4820,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z5545,Z1873,Z1873⟩,⟨(R u49 Z2595 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7125 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z1171,(R (R Z4984 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2107,Z5727,Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7387 u83 83),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7459,(R u65 Z20 65)⟩,⟨Z1267,(R Z5019 u76 76),Z1267,Z1267⟩,⟨Z2147,Z5752,Z2147,Z2147⟩,⟨(R u49 Z2921 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3849,Z7726,(R Z269 u14 14)⟩,⟨Z1483,(R (R Z5130 u14 14) u78 78),Z1483,Z1483⟩,⟨(R (R Z2294 u76 76) u106 106),Z5857,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3100,(R Z6872 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4526 u106 106),(R (R Z7829 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),Z5423,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2499,Z6120,Z2499,Z2499⟩,⟨(R u63 Z3237 63),Z7012,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4883 u106 106),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1931,Z5581,Z1931,Z1931⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R (R Z7157 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3716,Z7583,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1305 18),(R (R Z5040 u76 76) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨Z2978,(R (R Z6777 u68 68) u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u79 Z328 79)⟩,⟨(R u22 Z1509 22),(R (R Z5148 u14 14) u78 78),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2338,(R Z5954 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,Z4722,(R Z7850 u116 116),Z580⟩,⟨Z1800,(R Z5488 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2527 113),(R Z6244 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7030,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z1038,(R (R (R Z4909 u14 14) u76 76) u78 78),Z1038,Z1038⟩,⟨Z1967,Z5639,Z1967,Z1967⟩,⟨(R u22 Z2766 22),(R (R Z6576 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3500,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7622,(R u65 Z129 65)⟩,⟨Z1341,(R (R Z5094 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2243,Z5803,Z2243,Z2243⟩,⟨(R Z3012 u106 106),(R Z6817 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4134 u14 14) u78 78),Z7768,(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5165 u14 14) u78 78) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,(R Z6026 u68 68),Z2365,Z2365⟩,⟨Z3197,Z6937,Z3197,Z3197⟩⟩,⟨⟨(R Z669 u78 78),(R (R (R Z4761 u14 14) u78 78) u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1832,Z5532,Z1832,Z1832⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6323 u40 40) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3292 127),Z7080,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u22 (R u18 Z1094 18) 22),(R Z4963 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2025 u104 104),(R Z5710 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2805 u86 86),(R (R Z6635 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3561,(R Z7361 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3799,Z7700,(R u1 Z212 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5111 u14 14) u78 78),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2259,Z5837,Z2259,Z2259⟩,⟨(R u127 Z3056 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4186 u14 14) u78 78),(R (R Z7799 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5182 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6076 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,Z6988,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z749 79),(R Z4831 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R Z5552 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2607 49),Z6436,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3328,(R (R Z7130 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z5002 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2125,(R Z5732 u106 106),Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6656,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R Z7393 u83 83),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R (R Z7470 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1280,(R Z5025 u76 76),Z1280,Z1280⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z7731 u116 116),(R Z295 u78 78)⟩,⟨Z1493,(R (R Z5136 u14 14) u78 78),Z1493,Z1493⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨(R u92 Z3110 92),(R Z6876 u68 68),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z513 15),Z4554,Z7833,(R u15 Z513 15)⟩,⟨Z1765,Z5428,Z1765,Z1765⟩,⟨(R Z2504 u104 104),(R (R Z6142 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4888 u106 106),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1941,Z5598,Z1941,Z1941⟩,⟨(R u113 Z2731 113),Z6548,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3722,Z7587,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1311 u28 28),(R Z5045 u76 76),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2224,Z5784,Z2224,Z2224⟩,⟨Z2987,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3903 u14 14) u78 78),Z7755,(R u79 Z341 79)⟩,⟨(R u22 Z1518 22),(R (R Z5153 u14 14) u78 78),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2345,(R Z5970 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z6898 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4737 u76 76),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1812,Z5504,Z1812,Z1812⟩,⟨(R u113 Z2532 113),(R Z6264 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z7034 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z1069,(R (R (R Z4913 u14 14) u76 76) u78 78),Z1069,Z1069⟩,⟨(R Z1971 u104 104),Z5653,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,(R (R Z6604 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3528,(R Z7330 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7629,Z159⟩,⟨(R Z1362 u28 28),(R (R Z5099 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2247,Z5812,Z2247,Z2247⟩,⟨(R Z3016 u106 106),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4147 u14 14) u78 78),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5169 u14 14) u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2373 u14 14),Z6042,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨Z3201,(R Z6943 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4765 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1839 u40 40),Z5536,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2549 49),(R Z6338 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1129,(R Z4970 u76 76),Z1129,Z1129⟩,⟨Z2084,Z5716,Z2084,Z2084⟩,⟨(R u63 Z2814 63),(R (R Z6640 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3577,(R Z7369 u83 83),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,(R (R Z7712 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R Z5116 u14 14) u78 78),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2263,(R Z5841 u106 106),Z2263,Z2263⟩,⟨(R u127 Z3063 127),(R Z6851 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4406,(R Z7815 u116 116),Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5186 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6084,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,(R (R Z6994 u40 40) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z754 79),Z4849,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1900,Z5558,Z1900,Z1900⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R Z7134 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z5006 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5736 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2880 u40 40),Z6672,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3639,Z7412,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7440,(R u1 Z5 1)⟩,⟨Z1238,(R Z5011 u76 76),Z1238,Z1238⟩,⟨Z2140,Z5743,Z2140,Z2140⟩,⟨(R (R Z2885 u24 24) u40 40),Z6696,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7717 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1470,(R (R Z5122 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2276,(R Z5847 u106 106),Z2276,Z2276⟩,⟨Z3085,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z482 u14 14),Z4470,(R (R Z7822 u40 40) u104 104),(R Z482 u14 14)⟩,⟨Z1734,(R (R Z5191 u14 14) u78 78),Z1734,Z1734⟩,⟨(R Z2475 u40 40),Z6094,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3227,Z6999,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),Z4860,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R Z5569 u106 106),Z1919,Z1919⟩,⟨Z2664,(R (R Z6508 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3395,Z7144,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7479,(R u65 Z34 65)⟩,⟨Z1287,(R Z5032 u76 76),Z1287,Z1287⟩,⟨Z2156,(R Z5770 u106 106),Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z6744 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3873,Z7740,Z300⟩,⟨Z1499,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1499,Z1499⟩,⟨Z2318,Z5895,Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4658 u106 106),(R Z7841 u116 116),(R u79 Z551 79)⟩,⟨Z1788,(R Z5457 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2514 49),Z6154,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7023,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z939 u17 17) u20 20),Z4899,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1950 u40 40),Z5607,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,(R Z7167 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z7604,Z88⟩,⟨Z1321,(R Z5054 u76 76),Z1321,Z1321⟩,⟨Z2235,(R Z5789 u106 106),Z2235,Z2235⟩,⟨Z2992,(R Z6808 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4034,(R Z7760 u116 116),Z353⟩,⟨(R Z1548 u86 86),(R (R (R Z5158 u14 14) u78 78) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2351,(R Z5998 u68 68),Z2351,Z2351⟩,⟨Z3175,(R Z6922 u83 83),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z632 15),(R Z4749 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1818,Z5517,Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R Z6280 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1075,(R (R (R Z4918 u14 14) u76 76) u78 78),Z1075,Z1075⟩,⟨(R Z1976 u104 104),(R Z5665 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2791,Z6616,Z2791,Z2791⟩,⟨Z3539,(R Z7351 u83 83),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3769,Z7691,(R Z167 u20 20)⟩,⟨(R u92 Z1377 92),(R (R Z5104 u14 14) u78 78),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2252,(R Z5819 u106 106),Z2252,Z2252⟩,⟨(R u63 Z3030 63),(R Z6838 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4158 u14 14) u78 78),(R Z7788 u116 116),(R u1 Z426 1)⟩,⟨(R Z1630 u24 24),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2395 u106 106),Z6062,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R (R Z6964 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4815,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5542,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7118,Z3318,Z3318⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4976 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,Z5723,Z2102,Z2102⟩,⟨(R u127 Z2837 127),(R (R Z6645 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3660,Z7451,(R u1 Z14 1)⟩,⟨(R Z1259 u17 17),(R Z5015 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2144,Z5749,Z2144,Z2144⟩,⟨Z2912,(R Z6718 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z250 22),Z3843,Z7723,(R u22 Z250 22)⟩,⟨Z1480,(R (R Z5127 u14 14) u78 78),Z1480,Z1480⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5851 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3095 u28 28),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4498,(R (R Z7826 u40 40) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨Z1750,Z5420,Z1750,Z1750⟩,⟨(R Z2479 u40 40),(R Z6108 u83 83),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3233 63),(R Z7006 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4869 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨(R Z2672 u20 20),(R Z6522 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3413,(R (R Z7154 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3703,(R Z7486 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1296 18),(R (R Z5037 u76 76) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2211,Z5774,Z2211,Z2211⟩,⟨Z2966,(R (R Z6768 u68 68) u83 83),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z3877,(R (R Z7748 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1504,(R (R Z5145 u14 14) u78 78),Z1504,Z1504⟩,⟨Z2328,(R (R Z5927 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6888,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4706,(R Z7846 u116 116),(R Z562 u76 76)⟩,⟨Z1797,(R Z5474 u106 106),Z1797,Z1797⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6166,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3256 127),Z7027,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u22 Z1025 22),(R (R (R Z4906 u14 14) u76 76) u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1958,(R Z5634 u106 106),Z1958,Z1958⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3495,Z7172,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R (R Z7616 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u92 Z1330 92),(R (R Z5091 u14 14) u78 78),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2240,(R Z5798 u106 106),Z2240,Z2240⟩,⟨Z3004,(R Z6814 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4110 u76 76),Z7765,(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5162 u14 14) u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2359,(R Z6012 u68 68),Z2359,Z2359⟩,⟨Z3194,(R Z6931 u83 83),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4758 u14 14) u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1826,Z5522,Z1826,Z1826⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z7071,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u22 Z1084 22),(R Z4955 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R Z2802 u86 86),(R (R Z6631 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3553,(R Z7356 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,Z7695,(R u1 Z201 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2256,Z5832,Z2256,Z2256⟩,⟨(R u127 Z3049 127),(R Z6842 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4175 u14 14) u78 78),(R Z7794 u116 116),(R u65 Z441 65)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5179 u14 14) u78 78),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6073 u40 40) u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3215,Z6982,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4822,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨(R u49 Z2596 49),Z6428,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩,⟨⟨(R Z1181 u83 83),(R Z4991 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2108,Z5728,Z2108,Z2108⟩,⟨(R u127 Z2847 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R Z7388 u83 83),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R (R Z7461 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z1268,(R Z5020 u76 76),Z1268,Z1268⟩,⟨Z2148,(R Z5754 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R Z6726 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z277,Z3854,Z7728,Z277⟩,⟨Z1490,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1490,Z1490⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u92 Z3101 92),(R Z6873 u68 68),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4538,(R (R (R Z7830 u40 40) u104 104) u116 116),(R (R Z510 u78 78) u106 106)⟩,⟨Z1761,(R Z5424 u106 106),Z1761,Z1761⟩,⟨(R Z2501 u104 104),Z6128,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3238 63),Z7014,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z5583,Z1932,Z1932⟩,⟨(R u49 Z2707 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,Z7158,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7584,(R u1 Z42 1)⟩,⟨(R u18 Z1306 18),(R (R Z5041 u76 76) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2218,Z5779,Z2218,Z2218⟩,⟨Z2981,(R Z6782 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R (R Z7752 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u22 Z1511 22),(R (R Z5149 u14 14) u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2342,(R Z5956 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6895,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z583,Z4726,Z7851,Z583⟩,⟨Z1801,(R Z5491 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2529 113),(R Z6252 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7031 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1063,(R (R (R Z4910 u14 14) u76 76) u78 78),Z1063,Z1063⟩,⟨Z1968,Z5647,Z1968,Z1968⟩,⟨(R u22 Z2768 22),Z6600,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3505,(R Z7305 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3759,(R Z7624 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1355,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1355,Z1355⟩,⟨Z2244,Z5806,Z2244,Z2244⟩,⟨Z3013,(R Z6829 u68 68),Z3013,Z3013⟩⟩,⟨⟨Z406,(R (R Z4138 u14 14) u78 78),(R (R Z7776 u40 40) u104 104),Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5166 u14 14) u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2369,Z6030,Z2369,Z2369⟩,⟨Z3198,(R (R Z6939 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4762 u14 14) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1833,Z5533,Z1833,Z1833⟩,⟨(R u49 Z2546 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z7096,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u22 (R u18 Z1095 18) 22),(R Z4964 u76 76),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2027 u104 104),Z5713,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,(R (R Z6636 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3566,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3800,(R Z7702 u116 116),(R u1 Z213 1)⟩,⟨(R u92 Z1433 92),(R (R Z5112 u14 14) u78 78),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2260,(R Z5838 u106 106),Z2260,Z2260⟩,⟨(R u127 Z3057 127),(R Z6846 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4315,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5183 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6078,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3219,(R Z6989 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),Z4834,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z5554,Z1896,Z1896⟩,⟨(R u49 Z2609 49),Z6442,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1216 88),(R Z5003 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),(R Z5733 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,Z6658,Z2855,Z2855⟩,⟨Z3633,(R Z7394 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z1282,(R Z5026 u76 76),Z1282,Z1282⟩,⟨Z2152,Z5760,Z2152,Z2152⟩,⟨(R u113 Z2947 113),(R Z6735 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3863,Z7732,(R Z296 u86 86)⟩,⟨Z1494,(R (R Z5137 u14 14) u78 78),Z1494,Z1494⟩,⟨Z2304,Z5869,Z2304,Z2304⟩,⟨(R u92 Z3113 92),(R Z6877 u68 68),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4562 u106 106),(R Z7834 u116 116),(R u15 Z518 15)⟩,⟨Z1770,Z5430,Z1770,Z1770⟩,⟨(R Z2505 u104 104),(R (R Z6143 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3248 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z934,Z4890,Z934,Z934⟩,⟨Z1942,Z5599,Z1942,Z1942⟩,⟨(R u113 Z2732 113),Z6550,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7163,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R (R Z7590 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u92 Z1315 92),(R Z5047 u76 76),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2225,Z5785,Z2225,Z2225⟩,⟨Z2988,(R Z6788 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3978 u14 14) u78 78),(R Z7756 u116 116),(R u79 Z343 79)⟩,⟨Z1530,(R (R Z5154 u14 14) u78 78),Z1530,Z1530⟩,⟨Z2347,(R Z5972 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6900,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4740 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1813,Z5506,Z1813,Z1813⟩,⟨(R u113 Z2533 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z7035 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z1070 u86 86),(R (R (R (R Z4914 u14 14) u76 76) u78 78) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1972 u104 104),(R Z5656 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2781,Z6606,Z2781,Z2781⟩,⟨Z3530,(R Z7331 u83 83),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z7630 u116 116),(R Z162 u20 20)⟩,⟨(R Z1364 u28 28),(R (R Z5100 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,⟨(R Z3017 u106 106),(R Z6834 u68 68),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4150 u14 14) u78 78),(R (R Z7780 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1606,(R (R Z5171 u14 14) u78 78),Z1606,Z1606⟩,⟨Z2376,Z6050,Z2376,Z2376⟩,⟨Z3203,Z6944,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4766 u14 14) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1840 u40 40),Z5537,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6342,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3298 127),Z7102,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1141,(R Z4971 u76 76),Z1141,Z1141⟩,⟨Z2089,Z5717,Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3826,(R (R Z7713 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1447,(R (R Z5117 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2264,(R Z5842 u106 106),Z2264,Z2264⟩,⟨Z3068,(R Z6854 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z462,Z4418,(R (R Z7818 u40 40) u104 104),Z462⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5187 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6086,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,Z6995,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z755 79),(R Z4852 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1901,Z5565,Z1901,Z1901⟩,⟨(R (R Z2645 u83 83) u116 116),Z6496,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z5007 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2135,(R Z5737 u106 106),Z2135,Z2135⟩,⟨(R Z2881 u24 24),Z6676,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,Z7434,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7441 u116 116),(R u1 Z9 1)⟩,⟨Z1247,(R Z5012 u76 76),Z1247,Z1247⟩,⟨Z2141,Z5745,Z2141,Z2141⟩,⟨(R u88 Z2889 88),(R Z6706 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7719,(R u65 Z239 65)⟩,⟨Z1471,(R (R Z5123 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2285,(R Z5848 u106 106),Z2285,Z2285⟩,⟨Z3088,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z483,Z4482,(R (R Z7823 u40 40) u104 104),Z483⟩,⟨Z1735,(R (R Z5192 u14 14) u78 78),Z1735,Z1735⟩,⟨(R Z2476 u40 40),Z6096,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3228,Z7000,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z765 15),(R Z4861 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,(R Z5571 u106 106),Z1920,Z1920⟩,⟨(R Z2669 u20 20),Z6512,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,(R (R Z7145 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z7481,Z35⟩,⟨Z1288,(R Z5033 u76 76),Z1288,Z1288⟩,⟨Z2189,(R Z5771 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R (R Z7741 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1500,(R (R Z5142 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2319,Z5903,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4662 u106 106),(R Z7843 u116 116),(R u79 Z555 79)⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u49 Z2515 49),Z6155,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z7024 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z4901,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1955,Z5619,Z1955,Z1955⟩,⟨(R u113 Z2744 113),Z6562,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z7169,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R (R Z7613 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1324,(R Z5055 u76 76),Z1324,Z1324⟩,⟨Z2236,Z5792,Z2236,Z2236⟩,⟨Z2995,(R Z6810 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4035,Z7762,(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R Z5159 u14 14) u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2353,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2353,Z2353⟩,⟨Z3177,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4753 u14 14) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,Z5518,Z1820,Z1820⟩,⟨(R u113 Z2538 113),(R Z6288 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z7062 u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z2001 u40 40),(R Z5673 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2793,Z6622,Z2793,Z2793⟩,⟨Z3540,(R Z7352 u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z194,Z3771,Z7692,Z194⟩,⟨(R Z1393 u83 83),(R (R Z5105 u14 14) u78 78),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2253,(R Z5820 u106 106),Z2253,Z2253⟩,⟨(R u63 Z3031 63),(R Z6839 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4162 u14 14) u78 78) u106 106),Z7789,(R u65 Z434 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5176 u14 14) u78 78) u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6064,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3212,Z6966,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),Z4816,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5543,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6420,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3319,(R (R Z7121 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1158 88),(R Z4978 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2104,Z5724,Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R (R Z6646 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3661,(R (R Z7454 u40 40) u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1260 u17 17),(R Z5016 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2145,Z5750,Z2145,Z2145⟩,⟨(R u49 Z2917 49),(R Z6720 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3847,(R Z7724 u116 116),(R u22 Z259 22)⟩,⟨Z1481,(R (R Z5128 u14 14) u78 78),Z1481,Z1481⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5852 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R Z6869 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4502,(R (R (R Z7827 u40 40) u104 104) u116 116),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1751,Z5421,Z1751,Z1751⟩,⟨Z2492,Z6110,Z2492,Z2492⟩,⟨(R u63 Z3234 63),Z7007,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1929,Z5577,Z1929,Z1929⟩,⟨(R Z2673 u20 20),Z6526,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3417,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,Z7578,(R u1 Z39 1)⟩,⟨(R u18 Z1297 18),(R (R Z5038 u76 76) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨Z2968,(R (R Z6769 u68 68) u83 83),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R (R Z7749 u40 40) u104 104),(R u15 Z314 15)⟩,⟨(R u22 Z1505 22),(R (R Z5146 u14 14) u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2329,Z5931,Z2329,Z2329⟩,⟨(R u63 Z3139 63),Z6890,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z567,Z4710,Z7848,Z567⟩,⟨Z1798,Z5477,Z1798,Z1798⟩,⟨(R u113 Z2525 113),Z6168,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7028 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u22 Z1027 22),(R (R (R Z4907 u14 14) u76 76) u78 78),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1959,(R Z5636 u106 106),Z1959,Z1959⟩,⟨Z2755,(R (R Z6574 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3496,(R Z7296 u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R (R Z7617 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1333,(R (R Z5092 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2241,(R Z5800 u106 106),Z2241,Z2241⟩,⟨Z3006,(R (R Z6815 u68 68) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z382 88),(R Z4118 u76 76),(R Z7766 u116 116),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5163 u14 14) u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2360,(R Z6014 u68 68),Z2360,Z2360⟩,⟨Z3195,Z6935,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4759 u14 14) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,(R Z5525 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2543 49),Z6320,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u22 Z1086 22),(R Z4957 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2019,Z5708,Z2019,Z2019⟩,⟨(R Z2803 u86 86),(R (R Z6632 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3559,(R Z7357 u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,Z7696,(R u1 Z207 1)⟩,⟨(R u92 Z1427 92),(R (R Z5109 u14 14) u78 78),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2257,Z5833,Z2257,Z2257⟩,⟨(R u127 Z3050 127),(R Z6843 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4178 u14 14) u78 78),Z7796,(R u65 Z446 65)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z5180 u14 14) u78 78),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6074 u40 40) u104 104),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3216,(R (R Z6985 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),Z4823,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,Z5548,Z1892,Z1892⟩,⟨(R u49 Z2597 49),Z6432,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z4993 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2121,Z5730,Z2121,Z2121⟩,⟨(R u127 Z2849 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R Z7390 u83 83),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R (R Z7468 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z1273,(R (R Z5022 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2149,Z5757,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z286,Z3858,Z7729,Z286⟩,⟨Z1491,(R (R Z5134 u14 14) u78 78),Z1491,Z1491⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨(R u92 Z3107 92),(R Z6874 u68 68),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4543,(R (R (R Z7831 u40 40) u104 104) u116 116),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1762 u106 106),Z5425,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2502 u104 104),Z6130,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3241 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4885 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z5585,Z1933,Z1933⟩,⟨(R u49 Z2719 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3719,(R Z7585 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1307,(R Z5043 u76 76),Z1307,Z1307⟩,⟨Z2219,Z5782,Z2219,Z2219⟩,⟨Z2984,(R Z6783 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R (R Z7753 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1513,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1513,Z1513⟩,⟨Z2343,(R Z5960 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6896,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4730,(R Z7852 u116 116),(R Z586 u28 28)⟩,⟨Z1808,(R Z5492 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2530 113),(R Z6256 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z7032,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1064,(R (R (R Z4911 u14 14) u76 76) u78 78),Z1064,Z1064⟩,⟨Z1969,Z5649,Z1969,Z1969⟩,⟨(R u22 Z2769 22),(R (R Z6602 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3506,(R Z7321 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z7625,Z146⟩,⟨Z1356,(R (R Z5097 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2245,Z5807,Z2245,Z2245⟩,⟨(R Z3014 u106 106),(R Z6830 u68 68),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4142 u14 14) u78 78),(R (R Z7777 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5167 u14 14) u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2370 u14 14),Z6032,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3199,Z6941,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4763 u14 14) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨(R u49 Z2547 49),Z6334,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),Z7097,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4968 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2028 u104 104),Z5714,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6638 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,(R Z7366 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3810,Z7703,(R u65 Z221 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5113 u14 14) u78 78),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2261,(R Z5839 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3061 127),(R Z6847 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4378,(R (R Z7801 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5184 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z6991,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),Z4835,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z5555,Z1897,Z1897⟩,⟨(R u49 Z2610 49),Z6444,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1217 88),(R Z5004 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),(R Z5734 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6660,Z2859,Z2859⟩,⟨Z3635,(R (R Z7395 u83 83) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7472 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z1283,(R Z5027 u76 76),Z1283,Z1283⟩,⟨Z2153,(R Z5761 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6738 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3864,(R (R Z7734 u40 40) u104 104),(R (R Z297 u78 78) u86 86)⟩,⟨Z1495,(R (R Z5138 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2313,Z5870,Z2313,Z2313⟩,⟨(R u92 Z3116 92),(R (R Z6878 u68 68) u116 116),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z519 15),Z4574,Z7836,(R u15 Z519 15)⟩,⟨Z1783,(R Z5436 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2509 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z935,Z4891,Z935,Z935⟩,⟨Z1943,(R Z5601 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2733 113),Z6552,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R Z7164 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z7594 u116 116),(R u65 Z68 65)⟩,⟨(R u92 Z1317 92),(R Z5051 u76 76),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2229,Z5786,Z2229,Z2229⟩,⟨Z2989,(R Z6789 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z344 79),Z4002,Z7757,(R u79 Z344 79)⟩,⟨Z1533,(R (R Z5155 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2348,(R Z5980 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6917 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4744 u76 76) u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1814,Z5508,Z1814,Z1814⟩,⟨(R u113 Z2534 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z7036,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z4915 u14 14) u76 76) u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1973 u104 104),Z5659,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2782,Z6608,Z2782,Z2782⟩,⟨Z3531,(R Z7343 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R Z7631 u116 116),(R Z164 u20 20)⟩,⟨(R Z1366 u28 28),(R (R Z5101 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2249,Z5814,Z2249,Z2249⟩,⟨Z3018,(R Z6835 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4152 u14 14) u78 78),(R (R Z7781 u40 40) u104 104),(R u1 Z420 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5172 u14 14) u78 78) u106 106),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2377,Z6052,Z2377,Z2377⟩,⟨Z3208,Z6945,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4767 u14 14) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1846,Z5538,Z1846,Z1846⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6346,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3300 127),(R Z7104 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1142,(R (R Z4972 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2090,(R Z5718 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2821 63),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3589,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3827,(R (R Z7714 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1464,(R (R Z5118 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2265,(R Z5843 u106 106),Z2265,Z2265⟩,⟨Z3071,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z463,Z4446,(R (R Z7819 u40 40) u104 104),Z463⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5188 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6088,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,Z6996,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,(R Z5566 u106 106),Z1905,Z1905⟩,⟨Z2652,Z6504,Z2652,Z2652⟩,⟨Z3378,Z7136,Z3378,Z3378⟩⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z5008 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2137,Z5739,Z2137,Z2137⟩,⟨(R (R Z2882 u24 24) u40 40),Z6688,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3642,Z7436,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z7442,(R u1 Z11 1)⟩,⟨Z1248,(R Z5013 u76 76),Z1248,Z1248⟩,⟨Z2142,Z5747,Z2142,Z2142⟩,⟨(R u88 Z2900 88),(R Z6713 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z244,Z3832,Z7721,Z244⟩,⟨Z1478,(R (R Z5124 u14 14) u78 78),Z1478,Z1478⟩,⟨(R Z2289 u106 106),(R Z5849 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3093 u28 28),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4486 u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z484 u14 14)⟩,⟨Z1736,Z5418,Z1736,Z1736⟩,⟨Z2477,Z6098,Z2477,Z2477⟩,⟨Z3229,(R (R Z7002 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z766 15),Z4864,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨(R Z2670 u20 20),Z6516,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3399,(R (R Z7152 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7483 u116 116),(R u1 Z36 1)⟩,⟨(R u18 Z1293 18),(R Z5034 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2197,(R Z5772 u106 106),Z2197,Z2197⟩,⟨Z2961,(R Z6746 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),Z3875,Z7744,(R u15 Z305 15)⟩,⟨Z1501,(R (R Z5143 u14 14) u78 78),Z1501,Z1501⟩,⟨Z2326,Z5915,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z6883 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4682,Z7844,(R u79 Z556 79)⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R u49 Z2516 49),(R Z6158 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),Z7025,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z4902,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1956,Z5621,Z1956,Z1956⟩,⟨(R u113 Z2745 113),Z6564,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,(R Z7170 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7614 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u92 Z1326 92),(R Z5056 u76 76),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2237,(R Z5796 u106 106),Z2237,Z2237⟩,⟨Z2998,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4046,(R Z7763 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z5160 u14 14) u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2354,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2354,Z2354⟩,⟨Z3183,(R Z6927 u83 83),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4754 u14 14) u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,Z5520,Z1821,Z1821⟩,⟨(R u113 Z2540 113),(R Z6292 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z7066 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),(R (R (R Z4920 u14 14) u76 76) u78 78),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2002 u40 40),(R Z5687 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2796,Z6628,Z2796,Z2796⟩,⟨Z3542,(R Z7353 u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,Z7693,(R u1 Z199 1)⟩,⟨(R u92 Z1421 92),(R (R Z5106 u14 14) u78 78),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2254,(R Z5821 u106 106),Z2254,Z2254⟩,⟨(R u63 Z3037 63),(R Z6840 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4170 u14 14) u78 78),Z7792,(R u65 Z437 65)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6070,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3213,(R Z6968 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),(R Z4819 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨Z2594,(R (R Z6422 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3320,Z7123,Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1159 88),(R Z4980 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2105,(R Z5725 u106 106),Z2105,Z2105⟩,⟨(R u127 Z2841 127),(R (R Z6647 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7458 u116 116),(R u65 Z19 65)⟩,⟨Z1262,(R Z5017 u76 76),Z1262,Z1262⟩,⟨Z2146,Z5751,Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R Z6721 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3848,Z7725,(R u22 Z263 22)⟩,⟨Z1482,(R (R Z5129 u14 14) u78 78),Z1482,Z1482⟩,⟨(R Z2293 u76 76),Z5855,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3097 u28 28),(R Z6870 u68 68),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4510,(R (R Z7828 u40 40) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1759 u106 106),Z5422,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2493,Z6118,Z2493,Z2493⟩,⟨(R u63 Z3235 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4881,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1930,Z5580,Z1930,Z1930⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3418,(R (R Z7156 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7581 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1298,(R (R Z5039 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2214,Z5776,Z2214,Z2214⟩,⟨Z2977,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R (R Z7750 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1507,(R (R Z5147 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2330,Z5934,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,Z4714,(R Z7849 u116 116),Z576⟩,⟨Z1799,Z5484,Z1799,Z1799⟩,⟨(R u113 Z2526 113),(R Z6236 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7029,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1037,(R (R (R Z4908 u14 14) u76 76) u78 78),Z1037,Z1037⟩,⟨Z1960,(R Z5637 u106 106),Z1960,Z1960⟩,⟨(R u22 Z2757 22),(R (R Z6575 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3498,(R Z7297 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7619,(R u65 Z127 65)⟩,⟨(R Z1339 u82 82),(R (R Z5093 u14 14) u78 78),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2242,(R Z5801 u106 106),Z2242,Z2242⟩,⟨Z3009,(R Z6816 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4130 u14 14) u78 78),(R Z7767 u116 116),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5164 u14 14) u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2362,(R Z6022 u68 68),Z2362,Z2362⟩,⟨Z3196,Z6936,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4760 u14 14) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1828,Z5528,Z1828,Z1828⟩,⟨(R u49 Z2544 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R Z7079 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u22 (R u18 Z1093 18) 22),(R (R Z4959 u76 76) u106 106),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R Z2024 u104 104),Z5709,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2804 u86 86),(R (R Z6634 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3560,(R Z7360 u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3797,(R (R Z7698 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5110 u14 14) u78 78),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2258,Z5835,Z2258,Z2258⟩,⟨(R u127 Z3051 127),(R Z6844 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4182 u14 14) u78 78),(R (R Z7798 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5181 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R (R Z6075 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3217,Z6987,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z748 79),Z4825,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z5550,Z1893,Z1893⟩,⟨(R u49 Z2598 49),Z6434,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7128,Z3327,Z3327⟩⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z4998 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2122,Z5731,Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z7391 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R (R Z7469 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1274,(R Z5024 u76 76),Z1274,Z1274⟩,⟨Z2150,Z5758,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R Z6729 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3860,(R Z7730 u116 116),(R (R Z294 u78 78) u86 86)⟩,⟨Z1492,(R (R Z5135 u14 14) u78 78),Z1492,Z1492⟩,⟨Z2302,Z5860,Z2302,Z2302⟩,⟨Z3109,(R (R Z6875 u68 68) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z512,Z4550,(R (R Z7832 u40 40) u104 104),Z512⟩,⟨(R Z1763 u106 106),Z5427,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2503,Z6138,Z2503,Z2503⟩,⟨(R u63 Z3244 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z4887 u106 106),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1934,(R Z5591 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,(R Z7160 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,Z7586,(R u1 Z44 1)⟩,⟨(R u18 Z1308 18),(R Z5044 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2223,Z5783,Z2223,Z2223⟩,⟨Z2986,(R Z6785 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7754,(R u79 Z340 79)⟩,⟨(R u22 Z1515 22),(R (R Z5152 u14 14) u78 78),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2344,(R (R Z5968 u68 68) u83 83),Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6897,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z587,(R (R (R Z4733 u14 14) u76 76) u78 78),Z587,Z587⟩,⟨Z1809,Z5503,Z1809,Z1809⟩,⟨(R u113 Z2531 113),(R Z6260 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z7033,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1065,(R (R (R Z4912 u14 14) u76 76) u78 78),Z1065,Z1065⟩,⟨Z1970,Z5651,Z1970,Z1970⟩,⟨(R u22 Z2773 22),(R (R Z6603 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3527,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z152,Z3761,Z7626,Z152⟩,⟨Z1361,(R (R Z5098 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2246,Z5811,Z2246,Z2246⟩,⟨(R Z3015 u106 106),(R Z6831 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4146 u14 14) u78 78),(R (R Z7778 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5168 u14 14) u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2372 u14 14),(R Z6040 u83 83),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3200,Z6942,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4764 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1838,(R Z5535 u106 106),Z1838,Z1838⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6336,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3295 127),Z7098,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z4969 u76 76),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R (R Z6639 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,(R Z7368 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3813,(R (R Z7705 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5114 u14 14) u78 78),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2262,(R Z5840 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3062 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4398,Z7813,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6082,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,Z6993,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),Z4838,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,Z5556,Z1899,Z1899⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,Z7133,Z3355,Z3355⟩⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5005 u76 76) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5735 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2870,Z6666,Z2870,Z2870⟩,⟨Z3637,(R Z7397 u83 83),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7473 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1285,(R Z5028 u76 76),Z1285,Z1285⟩,⟨Z2154,(R Z5768 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3866,Z7736,(R (R Z298 u78 78) u86 86)⟩,⟨Z1496,(R (R Z5139 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2314,Z5872,Z2314,Z2314⟩,⟨(R Z3118 u116 116),(R Z6879 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R Z7837 u116 116),(R u15 Z531 15)⟩,⟨Z1786,(R Z5447 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2510 49),Z6146,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z937,Z4892,Z937,Z937⟩,⟨Z1944,Z5604,Z1944,Z1944⟩,⟨(R u113 Z2738 113),Z6554,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7165,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7595,(R u65 Z70 65)⟩,⟨(R u92 Z1318 92),(R Z5052 u76 76),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2230,Z5787,Z2230,Z2230⟩,⟨Z2990,(R (R Z6790 u68 68) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z346 79),Z4007,Z7758,(R u79 Z346 79)⟩,⟨Z1539,(R (R Z5156 u14 14) u78 78),Z1539,Z1539⟩,⟨Z2349,(R Z5988 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z6919 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4745 u76 76),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u113 Z2535 113),(R Z6272 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z7055 u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z4916 u14 14) u76 76) u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1974 u104 104),Z5660,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6612,Z2787,Z2787⟩,⟨Z3536,(R Z7345 u83 83),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,Z7688,(R Z165 u20 20)⟩,⟨(R u92 Z1370 92),(R (R Z5102 u14 14) u78 78),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2250,(R Z5817 u106 106),Z2250,Z2250⟩,⟨(R u63 Z3024 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4154 u14 14) u78 78),Z7782,(R u1 Z423 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5173 u14 14) u78 78) u106 106),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨Z3209,Z6960,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z739 15),Z4799,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5539,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2572 113),Z6408,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,Z7105,Z3316,Z3316⟩⟩,⟨⟨Z1148,(R Z4973 u76 76),Z1148,Z1148⟩,⟨Z2093,Z5721,Z2093,Z2093⟩,⟨(R u63 Z2826 63),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3828,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1465,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1465,Z1465⟩,⟨Z2273,(R Z5844 u106 106),Z2273,Z2273⟩,⟨Z3073,(R Z6861 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z475,Z4454,(R (R (R Z7820 u40 40) u104 104) u116 116),Z475⟩,⟨Z1712,(R (R Z5189 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z6997,Z3225,Z3225⟩⟩,⟨⟨Z758,Z4856,Z758,Z758⟩,⟨Z1906,(R Z5567 u106 106),Z1906,Z1906⟩,⟨Z2655,(R (R Z6506 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3392,(R (R Z7138 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z1235,(R Z5009 u76 76),Z1235,Z1235⟩,⟨Z2138,Z5741,Z2138,Z2138⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6690 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,(R (R Z7437 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37723 ok37723)
