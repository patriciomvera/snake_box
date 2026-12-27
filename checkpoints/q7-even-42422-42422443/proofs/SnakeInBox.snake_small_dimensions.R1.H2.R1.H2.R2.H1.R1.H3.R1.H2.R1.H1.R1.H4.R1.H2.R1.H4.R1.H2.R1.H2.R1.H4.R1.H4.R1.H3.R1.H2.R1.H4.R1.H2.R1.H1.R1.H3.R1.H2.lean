import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 7453331357280361742344) (lf 57349)) (node (lf 1269903) (lf 16644333688) (lf 97864320057394) (lf 1269903)) (node (lf 33539064504349) (lf 100067235512366) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803303) (lf 14965948436) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 8560136003903971360780) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 1117005970372755534) (lf 1062958371496099910) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 16107044960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242088) (lf 105014769516586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3449251) (lf 129749620391956) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 105563317338136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1687696) (lf 1135020364117164108) (lf 1687696) (lf 1687696)) (node (lf 16712130793) (lf 1062952873400983612) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253401) (lf 878297595318222876) (lf 8707691956389057855526) (lf 1253401)) (node (lf 31339772813353) (lf 6863008536317934354460) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 74774576095240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 6936606350433440595976) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1044909887320637448) (lf 1335435)) (node (lf 6509830169) (lf 878304193998700596) (lf 891813885987291192) (lf 6509830169)) (node (lf 139101174472885) (lf 136351522422836) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 1004403882979688484) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3293523) (lf 1062926485658894348) (lf 1812045835)) (node (lf 1400875) (lf 9664004112) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 819754093060210740) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1990771) (lf 1004406082942500914) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 3539327) (lf 7305658340891777351716) (lf 9731956873)) (node (lf 33538661834773) (lf 7084369463003828371480) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 105014367084580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 129755190755396) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393353) (lf 107214463729704) (lf 91267250405414) (lf 12416393353)) (node (lf 66524816023593) (lf 12214255656) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 860290892316508172) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 74774575480840) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 6789140486433576091660) (lf 11074084997)) (node (lf 1368227) (lf 963877534855512118) (lf 1062950674914705464) (lf 1368227)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408012) (lf 1062954526426628132) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 846770192460890132) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 138548129792016) (lf 61026049810471) (lf 61026049810471)) (node (lf 129207314800843) (lf 98962489573428) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389300) (lf 105015709040696) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 8560118002699601379364) (lf 3422740499)) (node (lf 101716973740197) (lf 9298086838244058185752) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844703002650) (lf 738665112055087112) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599021) (lf 108859436556358) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 11678277678) (lf 846770196219133994) (lf 1286173)) (node (lf 1116994424628740248) (lf 98961147199528) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7449944167) (lf 1044957718492545036) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 747672309497905160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 6936777489418304241676) (lf 11208417415)) (node (lf 1368103) (lf 113262784528456) (lf 8707908141265799938108) (lf 1368103)) (node (lf 581699) (lf 16912449608) (lf 581699) (lf 581699)) (node (lf 7449960495) (lf 1004411579695415334) (lf 7449960495) (lf 7449960495))) (node (node (lf 79174300680324) (lf 3375473) (lf 101159633616916) (lf 79174300680324)) (node (lf 16174817425) (lf 8855139800492854706200) (lf 16174817425) (lf 16174817425)) (node (lf 61028197556295) (lf 1080969471201968192) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 103358656929852) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 89620398833688) (lf 8707908128071660404772) (lf 1677910035)) (node (lf 101717107957927) (lf 100066027552796) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 122604673859592) (lf 778319) (lf 778319)) (node (lf 909407) (lf 14966227026) (lf 909407) (lf 909407))) (node (node (lf 846764701413228684) (lf 1597512) (lf 6936804531906789441586) (lf 846764701413228684)) (node (lf 103916399583387) (lf 1080969471201902632) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870068535266164902) (lf 105015708942356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 801715505026449416) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 846751504521461768) (lf 155659)) (node (lf 1564823) (lf 16913031292) (lf 909824989048946738) (lf 1564823)) (node (lf 68723839311925) (lf 11677564974) (lf 68723839311925) (lf 68723839311925)) (node (lf 131957033582820) (lf 129749620613140) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 79791760605869320014209030) (lf 3342667) (lf 909804095509397516) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1135024766928781398) (lf 1062960570519355466) (lf 57727112241189)) (node (lf 118211393151111) (lf 138554572243056) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200706664) (lf 1004411579963850794) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3219847) (lf 108859436351508) (lf 13892706439)) (node (lf 133603213631667) (lf 117657945423896) (lf 133603213631667) (lf 133603213631667)) (node (lf 1966224) (lf 981902372954128470) (lf 1966224) (lf 1966224)) (node (lf 141303956185273) (lf 108864469516356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 107212853280796) (lf 8560136018197622521894) (lf 31337759285257)) (node (lf 35737953558553) (lf 864776895194464284) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 122604941901836) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 630578720125583368) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3408175) (lf 1062924286635638792) (lf 1089541)) (node (lf 10805813401) (lf 927840484519739427) (lf 1062950674377506872) (lf 10805813401)) (node (lf 1135012671898730676) (lf 12214403126) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040943787) (lf 90166329376804) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3490135) (lf 846766893925957652) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 79171279978512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 43435877294091) (lf 837768493180338228) (lf 43435877294091) (lf 43435877294091)) (node (lf 7986896979) (lf 1004411580500721714) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 13086818339) (lf 747687705881919524) (lf 9731940489)) (node (lf 64324987412501) (lf 9150404799263056248856) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 122608163479612) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 7785406532) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 105564055535656) (lf 801734196724121642) (lf 6107144219)) (node (lf 101717107974297) (lf 622632) (lf 101717107974297) (lf 101717107974297)) (node (lf 7047258149) (lf 76972189843468) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 6789140484234552836104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 8707601870102859120652) (lf 1006706695)) (node (lf 29139809902597) (lf 1080971125167358006) (lf 1044938474622844988) (lf 29139809902597)) (node (lf 96718788228421268288241696) (lf 113262583201856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091621) (lf 122606553301028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 3260771) (lf 1062942977795899412) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 7084387473004291375120) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1053955576127045770) (lf 864791188845625398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250566708) (lf 1004411580903374904) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013723795) (lf 107212048171024) (lf 7453331372673524531236) (lf 12013723795)) (node (lf 846777897163571364) (lf 9150666008041444212760) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846119067) (lf 1004393985495842824) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653501) (lf 1044946171204460618) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537319477269) (lf 12080144436) (lf 1062942977796112426) (lf 33537319477269)) (node (lf 33539064487979) (lf 1080962874132037672) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927719) (lf 105012756643852) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 747672312719130632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3260741) (lf 801717707270930444) (lf 1122313)) (node (lf 30239321546759) (lf 13087014984) (lf 108857154650180) (lf 30239321546759)) (node (lf 1663171) (lf 786508) (lf 1663171) (lf 1663171)) (node (lf 16175194347) (lf 1044940128051331110) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3482023) (lf 1062950674377408532) (lf 1171471)) (node (lf 131954281660560) (lf 819738698689347608) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322920488879339945998) (lf 1080969471202164800) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781943) (lf 891816086688284732) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 963877532842246168) (lf 7453250308979743342630) (lf 5838659603)) (node (lf 135802102669479) (lf 10469605404) (lf 135802102669479) (lf 135802102669479)) (node (lf 193522637217886) (lf 909801897895477256) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105583) (lf 127556167565416) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 13825761358) (lf 846774591044419634) (lf 221207)) (node (lf 138001260109995) (lf 6443040808) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500755017) (lf 103360468844564) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 8560090965708674318344) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1062924286098440200) (lf 1204357)) (node (lf 8191210140627507527822) (lf 107214061240366) (lf 1044932977870307378) (lf 8191210140627507527822)) (node (lf 11658900736126696718364) (lf 102266661453876) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925227) (lf 7785406484) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 3440975) (lf 76973599129612) (lf 684626317392527492)) (node (lf 31338833158153) (lf 83572547584016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 810743595270570030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177961) (lf 122606955675690) (lf 16175177961) (lf 16175177961))) (node (node (lf 9346855575561) (lf 3506557) (lf 129749620506644) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 136349643374616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512453668972421186) (lf 1117024657037197408) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 111057050353732) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 107212853477404) (lf 909818389160558630) (lf 10330428900450345598984)) (node (lf 66524279136281) (lf 1116978477548503068) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 738665108095533064) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 828739301008375820) (lf 4630585349)) (node (lf 12953329817) (lf 981891933230809140) (lf 8707755016679445807160) (lf 12953329817)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 1004411579561197604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3539291) (lf 90167738400788) (lf 10403029131)) (node (lf 129205167055019) (lf 102264245534736) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 864790090944610356) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 1044957721042681906) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 878287698908119056) (lf 6789203550022498926628) (lf 10805715081)) (node (lf 31339638464533) (lf 864774697781821464) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761433) (lf 12818743391) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 108858027163718) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 113262784528424) (lf 6936804527508742930474) (lf 6107389979)) (node (lf 136901614297241) (lf 786472) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 1004411577950584844) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 7453223270889304653832) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3277117) (lf 747674508521160716) (lf 2617434119)) (node (lf 10773348921001831055364) (lf 1116999922454822970) (lf 8707755018878469062716) (lf 10773348921001831055364)) (node (lf 141300197728441) (lf 131954281152576) (lf 141300197728441) (lf 141300197728441)) (node (lf 138554573168874) (lf 1004400584578973734) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 97861098684436) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 963849491537641488) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 1080963973643829302) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 122607895199800) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 107212584583192) (lf 909817289648930852) (lf 29139004497941)) (node (lf 103366442524836) (lf 864776894657396764) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794205) (lf 860288693024784392) (lf 1794205) (lf 1794205)) (node (lf 1056891) (lf 111058459811914) (lf 1056891) (lf 1056891))) (node (node (lf 10478020867438799962124) (lf 13087719478) (lf 8707755008982864412714) (lf 10478020867438799962124)) (node (lf 32439015923739) (lf 100062001020968) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577798375) (lf 122606552645652) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 765686708007419912) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 7453313345080875483148) (lf 13745036271621)) (node (lf 56628540137479) (lf 138551552344136) (lf 1062960569982206020) (lf 56628540137479)) (node (lf 11953940559313576148996) (lf 13825212494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943823) (lf 1062972118746890278) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3195253) (lf 909830483788398612) (lf 5301739535)) (node (lf 32439284441139) (lf 83567984312344) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 6443073608) (lf 13893197967) (lf 13893197967)) (node (lf 66528440393833) (lf 105015977590844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282175639) (lf 1080971123154092056) (lf 6936777503711955402790) (lf 12282175639)) (node (lf 135801968320663) (lf 10469769244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 122604673974280) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 129750157590623) (lf 2056431) (lf 2056431))) (node (node (lf 778255) (lf 14631067738) (lf 8560136024794692288562) (lf 778255)) (node (lf 9224227824150620029098) (lf 6443073576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642313) (lf 14965833748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 828737102790721544) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 891787500795248648) (lf 1204359)) (node (lf 4362346525) (lf 1116999921649516590) (lf 7453331383668640809016) (lf 4362346525)) (node (lf 103916399665309) (lf 113261777895476) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315742763) (lf 860280998322323492) (lf 7315742763) (lf 7315742763))) (node (node (lf 83572548509830) (lf 3162451) (lf 909804098328018956) (lf 83572548509830)) (node (lf 10920940896786378440740) (lf 684626314640162832) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 95662612480046) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974509) (lf 105014769909802) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 6272640672762163413028) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 810731500642664472) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 105012488036360) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332443) (lf 14965948484) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416393367) (lf 548904) (lf 8560181054193896308774) (lf 12416393367)) (node (lf 31339638497305) (lf 1116978477548699676) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 860285394758287372) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 74771354255368) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 1044912086343385100) (lf 2483200005)) (node (lf 319523) (lf 864791194952532022) (lf 1044936275599704120) (lf 319523)) (node (lf 516143) (lf 12482838586) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 105014366978084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3440993) (lf 1062940778772611092) (lf 13624270987)) (node (lf 1053944578863022218) (lf 117657408552976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99739700883462732043010058) (lf 963869282075738164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727329415221) (lf 122607492825138) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 13087408144) (lf 8560090981101837107236) (lf 1543675923)) (node (lf 64325524299813) (lf 1080947480969412632) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 105012487421960) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 1062958376529264710) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698127515) (lf 13087014952) (lf 828755797709619242) (lf 14698127515)) (node (lf 136902151184537) (lf 819754091852234792) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638241445) (lf 76972189958156) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 765688907030675468) (lf 11208302727)) (node (lf 125356406513826) (lf 963875884313002048) (lf 909830486607085628) (lf 125356406513826)) (node (lf 17248559289) (lf 13825065032) (lf 17248559289) (lf 17248559289)) (node (lf 7584211051) (lf 1004406082137194534) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 3309933) (lf 1044932977064558612) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 6715317487938654404632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1495237412451287052) (lf 864793389479493690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 1062972119954849848) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 878301993096364056) (lf 8560181053094384680996) (lf 10182836929063844724740)) (node (lf 65424633258023) (lf 1080949679992406044) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 846751503112175624) (lf 1826911) (lf 1826911)) (node (lf 1056831) (lf 129755190755410) (lf 1056831) (lf 1056831))) (node (node (lf 103914654638221) (lf 13087801408) (lf 8707773023381373927466) (lf 103914654638221)) (node (lf 94905178124558541550600218) (lf 105557948629032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 122606955347988) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 8707628889501600137224) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 828739305035202572) (lf 22541666230281)) (node (lf 127005875364007) (lf 136347495530531) (lf 127551134302276) (lf 127005875364007)) (node (lf 56630687899719) (lf 131955757547606) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855513644349823500462) (lf 1004400584847409194) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 3342709) (lf 108856349327380) (lf 5301723143)) (node (lf 32439284424723) (lf 95667712540696) (lf 32439284424723) (lf 32439284424723)) (node (lf 113813078204559) (lf 131948912312392) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259515448) (lf 1044940129527726140) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 10469269532) (lf 6936804525309719674918) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 6715425576528734748700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 1062954524547579912) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 6124949611188743929864) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 16107044899) (lf 909824986230325298) (lf 1319055)) (node (lf 1548349) (lf 136347495694376) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205487820872) (lf 111057050353684) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 8707691939896383438856) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 846751502239760392) (lf 90117)) (node (lf 1564827) (lf 16644595832) (lf 8560181060790966075442) (lf 1564827)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803301) (lf 127556167467028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 8707709956493916209164) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 1044946171204354122) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 16643981408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657386792662171752) (lf 93464864260138) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892722831) (lf 3506553) (lf 7785185300) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 10201137176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16107815056) (lf 117654187327564) (lf 16107815056) (lf 16107815056)) (node (lf 136905775456441) (lf 1062972120223285308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 878300893853155356) (lf 828753598686363686) (lf 13745439023113)) (node (lf 31339772813337) (lf 819740900531290140) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 122604674252808) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 630578719186059272) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1062924286098554888) (lf 1597579)) (node (lf 4362346513) (lf 864790095440904244) (lf 909828284765208632) (lf 4362346513)) (node (lf 139101174472861) (lf 138550545711156) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 860290893927120932) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3342675) (lf 747687700647411732) (lf 2885787659)) (node (lf 58827831894059) (lf 810727101253877776) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 819754094670823476) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 105015306387506) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 107212852977692) (lf 7453232293481722200100) (lf 9731956873)) (node (lf 64325524299827) (lf 819738699897421848) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038389123694614) (lf 122606687084582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980598971) (lf 129749620613188) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278472) (lf 100066497314856) (lf 8707908129171172032550) (lf 828750302635278472)) (node (lf 66524816023577) (lf 12482723880) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 846753702135431180) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 6125057697579801018376) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 738667309266403340) (lf 11074117765)) (node (lf 1400995) (lf 981891933365026870) (lf 891816085010546748) (lf 1400995)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590604) (lf 1062972118612672548) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3162467) (lf 93463052107796) (lf 1155085)) (node (lf 61026049810447) (lf 7084360451406527102992) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410416439435) (lf 1080962874132398132) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250681396) (lf 101161445654584) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3422773267) (lf 864780748316999696) (lf 8707691955289546227748) (lf 3422773267)) (node (lf 103915996995749) (lf 9298140881439586730008) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844702937114) (lf 1004392885984198664) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067180221) (lf 122608835002438) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15944730714125) (lf 11677491246) (lf 891806189405896746) (lf 15944730714125)) (node (lf 1116998273120780440) (lf 963869282075574312) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7986815079) (lf 1062954524816015372) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 801717704049704972) (lf 13355901063)) (node (lf 30239724216359) (lf 117660831105096) (lf 1044938475428446268) (lf 30239724216359)) (node (lf 614467) (lf 13825065036) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 1004413778718703654) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771571798154) (lf 3408241) (lf 891813885987192852) (lf 85771571798154)) (node (lf 12886327440) (lf 9150287705672744402968) (lf 12886327440) (lf 12886327440)) (node (lf 43435743043599) (lf 1116998268757803072) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880279) (lf 105015977476156) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 107212584878104) (lf 1044925281288912932) (lf 3691192343)) (node (lf 101717107957911) (lf 102265050841116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 891817738707189768) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1062977068226936936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 622627) (lf 828760192534904882) (lf 270359)) (node (lf 138001394393259) (lf 1116998268757737512) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908841) (lf 122607894986772) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 7305712368694143107080) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 909801896486141960) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 878300895061114926) (lf 1044932977064820786) (lf 1826967)) (node (lf 68723839311901) (lf 11677728814) (lf 68723839311901) (lf 68723839311901)) (node (lf 136355080093924) (lf 129757338238996) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79791760605869320014209028) (lf 3391821) (lf 76971317428236) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 119853210615843) (lf 1062977062656868434) (lf 31338833174537)) (node (lf 1035945575865442498) (lf 138555109113976) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194349) (lf 909820588183773226) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 3375485) (lf 1044946171204288532) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 119856968712216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 1080981565830070358) (lf 63228026216531) (lf 63228026216531)) (node (lf 17249018041) (lf 108858027065412) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330320810210796666888) (lf 85767007526940) (lf 8707709970787567370278) (lf 10330320810210796666888)) (node (lf 66524816023607) (lf 864776896805077020) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 860277698176778252) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8559919828922833928200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3440943) (lf 738667307118788620) (lf 872488965)) (node (lf 10805813393) (lf 927848737702264884) (lf 101162854940728) (lf 10805813393)) (node (lf 1135012671898730652) (lf 12214435894) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250187) (lf 122606552907812) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3359067) (lf 90164517175316) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 95667175669776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 58829979623499) (lf 9297996781644673400884) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986896947) (lf 105015306502194) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 734170311808974864) (lf 6936741473815424745508) (lf 10805715085)) (node (lf 33538930286629) (lf 837753098675372056) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 12818571332) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 14966227012) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 10939334696) (lf 7453286339975785627690) (lf 3959644179)) (node (lf 136901614297269) (lf 13825065000) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852630117) (lf 122604942295052) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 6936714436824497684488) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 6567788564747913576460) (lf 2617319431)) (node (lf 55528894308389) (lf 1116999922186387510) (lf 1062952873400762428) (lf 55528894308389)) (node (lf 11806492703664705601568) (lf 117660629778496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135039063399416036) (lf 860280998456541222) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932933) (lf 3309923) (lf 93466273333268) (lf 42333143932933)) (node (lf 11142328850567594819598) (lf 864770299735310352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053962173196812426) (lf 9150449851752004452406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023543) (lf 909832140437930040) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 8560136017098110894116) (lf 12013756563)) (node (lf 103366442524850) (lf 10469310492) (lf 103366442524850) (lf 103366442524850)) (node (lf 138003407790235) (lf 860280996443275272) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050813) (lf 1044957722653294666) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537050976269) (lf 13087703092) (lf 93466273546282) (lf 33537050976269)) (node (lf 67624059232307) (lf 864791188308672552) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986798631) (lf 76973599350796) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 6567806576947399835656) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 6936804511016068513804) (lf 13745036271623)) (node (lf 56628540153895) (lf 131954482479176) (lf 1062958370958917700) (lf 56628540153895)) (node (lf 11953940561512800755778) (lf 16107044940) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16175194343) (lf 1044926379995160614) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3506545) (lf 101162854842388) (lf 1140973579)) (node (lf 131954281660560) (lf 837753097467265048) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322920488879339913230) (lf 1116998268757999680) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577650871) (lf 1004411581171810364) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 981891931351760920) (lf 8560054953404329705510) (lf 5838921751)) (node (lf 135802102669463) (lf 113260167282716) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818464) (lf 1004413776705437704) (lf 193520556818464) (lf 193520556818464)) (node (lf 2105567) (lf 127551134302303) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 13826023502) (lf 7305757427780161077298) (lf 221199)) (node (lf 138001260109979) (lf 131948912115752) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 122608163454996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522841) (lf 8707664918298619166728) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 74774575874056) (lf 1335429)) (node (lf 1318945) (lf 963877534318641198) (lf 1062947376379822130) (lf 1318945)) (node (lf 106115557187765) (lf 105565196386356) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449976939) (lf 14966226964) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 3457359) (lf 8560181039900245147660) (lf 684626317392527492)) (node (lf 57728185999397) (lf 6641512492847125954576) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466157489704943750) (lf 810743596881182766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177961) (lf 1044940128319766570) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143082815497) (lf 3539325) (lf 1062977062656868372) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 138548666662936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512451469747699730) (lf 1135039055815114848) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615731) (lf 122609103093828) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345582600) (lf 1135014318951071772) (lf 1044926379994939430) (lf 10330428900450345582600)) (node (lf 35737953542185) (lf 1134992876326420508) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 747674510333100044) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 801715503818244104) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 846753699786293260) (lf 1409392645)) (node (lf 12953329809) (lf 107214464090164) (lf 891813889074315320) (lf 12953329809)) (node (lf 532543) (lf 136351656640566) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 909832139095752740) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3318163) (lf 828753594659684372) (lf 11476770955)) (node (lf 837765199679471754) (lf 105562780467216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033081278475) (lf 8855301945472603127860) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 1062954527366152242) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 89619861667856) (lf 6936777502612443775012) (lf 1187977)) (node (lf 64325255864357) (lf 9150449835259330035736) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868569) (lf 860264503768612872) (lf 16711868569) (lf 16711868569)) (node (lf 68727732084845) (lf 122608834723910) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 117660831105064) (lf 828755794488393770) (lf 10537361555)) (node (lf 106115288703129) (lf 16107044904) (lf 106115288703129) (lf 106115288703129)) (node (lf 7852564517) (lf 909832137485139980) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 8560036924712169029644) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 105564055601216) (lf 891816088097570876) (lf 88255274414891845003001860)) (node (lf 12953559201) (lf 136352327729216) (lf 12953559201) (lf 12953559201)) (node (lf 138554371817700) (lf 860288695038050342) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887797112474236461066) (lf 3309929) (lf 891810587452260372) (lf 9887797112474236461066)) (node (lf 11745419407) (lf 981863890047156240) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710733) (lf 1116992771199664182) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896983) (lf 1044940129259290680) (lf 7986896983) (lf 7986896983))) (node (node (lf 83417800140907063963435012) (lf 10939990040) (lf 1044925280483311652) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 85766739132444) (lf 1499191) (lf 1499191)) (node (lf 16980336797) (lf 1004403881100640264) (lf 16980336797) (lf 16980336797)) (node (lf 1056887) (lf 122609103437898) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 12483584058) (lf 891806192492920874) (lf 103914386186381)) (node (lf 67623924949035) (lf 1080963973643681832) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257863) (lf 105014500835348) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 7305676339897124077576) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541129293829) (lf 3227975) (lf 828739302753501196) (lf 22541129293829)) (node (lf 88859811084653856798556166) (lf 113254932774947) (lf 111058459639876) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 131955220676686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911055) (lf 105014501474342) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 3228021) (lf 1044938474622779412) (lf 3154239499)) (node (lf 63225610018867) (lf 83569326489624) (lf 63225610018867) (lf 63225610018867)) (node (lf 16040714439) (lf 136347495530568) (lf 16040714439) (lf 16040714439)) (node (lf 70926621122665) (lf 103360469024828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 801731997700866086) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 131951865233436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1044940126038065160) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 129757338304620) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 14631329882) (lf 8707709977384637136946) (lf 86441664369572614215221262)) (node (lf 9224227824150620029082) (lf 136347495530536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642281) (lf 108864469516308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 7305739390291907379208) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 8560199052099731406856) (lf 1335431)) (node (lf 6509830173) (lf 1135014320159031342) (lf 8560136028093227171896) (lf 6509830173)) (node (lf 139100906021045) (lf 117659824472116) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255266891) (lf 1004396186398179364) (lf 8255266891) (lf 8255266891))) (node (node (lf 83572548509828) (lf 3195219) (lf 76973599244300) (lf 83572548509828)) (node (lf 10920940888539839889416) (lf 85771570872336) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259970569) (lf 95663954657326) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248952553) (lf 122606955954218) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 6789149506826970382372) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 810731500911099928) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 105012756471820) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 127556167467076) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715631349897) (lf 1597480) (lf 8560199068592405823526) (lf 101715631349897)) (node (lf 66524279119913) (lf 9150666010240467468316) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 1004400582834143244) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 891787497707831304) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 1062926485121302540) (lf 4630683653)) (node (lf 352291) (lf 107214598111286) (lf 1062950674377621560) (lf 352291)) (node (lf 1581247) (lf 12482871354) (lf 1581247) (lf 1581247)) (node (lf 110016824881924623630630988) (lf 122606553022500) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3473761) (lf 91267250044948) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 9664462864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 98962489540660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867109) (lf 860290895269298232) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 878297594512916496) (lf 801730901410463780) (lf 1812111379)) (node (lf 64325524299797) (lf 981868287690899480) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626072694859) (lf 74773166194696) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 1062958370959122502) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 131954482479144) (lf 846770192997908522) (lf 12550627467)) (node (lf 864792845495992472) (lf 837768490630152232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15906676901) (lf 122604942409740) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 6567788562548890320904) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 7453250294686092181516) (lf 13355786375)) (node (lf 125355399856260) (lf 1080969474624847936) (lf 1044938474622959676) (lf 125355399856260)) (node (lf 9445602264933595545760) (lf 786504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211047) (lf 105014501081126) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720901) (lf 3342701) (lf 1062947375842476052) (lf 86321394720901)) (node (lf 12953444497) (lf 7084252369413516525592) (lf 12953444497) (lf 12953444497)) (node (lf 1495254455082893324) (lf 102259682246714) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16712130803) (lf 105015709433912) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 878304192119652376) (lf 891802893958037540) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 1116978477548240924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 1004406080123928584) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 129749620613202) (lf 1007735) (lf 1007735))) (node (node (lf 10805813389) (lf 589859) (lf 909820591002435626) (lf 10805813389)) (node (lf 103916399648939) (lf 105558217064488) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 105015306240020) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 765686711228645384) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 846753700323491852) (lf 40133852274697)) (node (lf 819750800901554310) (lf 138546787221539) (lf 129750157590596) (lf 819750800901554310)) (node (lf 47834057990151) (lf 138552827412566) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3252619) (lf 111055641018388) (lf 5301985295)) (node (lf 63225878470707) (lf 98966247473176) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 136347495694408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466164280) (lf 1044957721713770556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 10940022812) (lf 828753595465138214) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 810733699665920028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 6272523563778688778248) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 16107462768) (lf 97862038356018) (lf 1564833)) (node (lf 35738222026805) (lf 138546787385384) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807751488355205487820840) (lf 122609103093780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 828737106011947016) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 8560136001704948105224) (lf 155653)) (node (lf 1826971) (lf 16912769148) (lf 891810590539431986) (lf 1826971)) (node (lf 68723570860061) (lf 105564793733166) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465828) (lf 127558314950676) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 846753703544717324) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 117660831187030) (lf 8707908148962381332554) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 16912449632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723052) (lf 122606955561002) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222795) (lf 3539321) (lf 108857154650132) (lf 11745222795)) (node (lf 102816619602099) (lf 10201169944) (lf 102816619602099) (lf 102816619602099)) (node (lf 16107815056) (lf 136347495694412) (lf 16107815056) (lf 16107815056)) (node (lf 16712130745) (lf 105015977869372) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 878301993364799516) (lf 846767993974652966) (lf 18143619751945)) (node (lf 66524279136309) (lf 837755297430192156) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 105012755857420) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7305541231908302716936) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3326251) (lf 8707908112678497615880) (lf 1597587)) (node (lf 6509830161) (lf 107214463893556) (lf 101160573239352) (lf 6509830161)) (node (lf 139100905971869) (lf 102266795671606) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726059) (lf 1004406082002976804) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3359063) (lf 801730896981164052) (lf 5033271307)) (node (lf 58827026554891) (lf 864770297587630096) (lf 58827026554891) (lf 58827026554891)) (node (lf 50033081294923) (lf 7084387492795500675124) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 122607492431922) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187983) (lf 1335363) (lf 8560036937906308562980) (lf 1187983)) (node (lf 29140480991253) (lf 819738701508034584) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 105015306608690) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 129757338239044) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 107214597963816) (lf 1044926380800540710) (lf 1946378251)) (node (lf 66524279021593) (lf 12885426216) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 1004406080392364044) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 6272631650169745866760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 90169349832837) (lf 3522871) (lf 7453223273088327909388) (lf 90169349832837)) (node (lf 1466531) (lf 100066497658934) (lf 909830483788464188) (lf 1466531)) (node (lf 11806208975238779568160) (lf 12885491776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314358860) (lf 105014367256612) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559947) (lf 3195235) (lf 909820588183601172) (lf 15944059559947)) (node (lf 61026049777679) (lf 810727102596153360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053962173398212802) (lf 7084387493895012302902) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724918087124272316468) (lf 122607895085112) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570256915) (lf 89619861930000) (lf 828752499174735908) (lf 5570256915)) (node (lf 103916265447589) (lf 1080947480969609240) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119115) (lf 860278797419986952) (lf 16846119115) (lf 16846119115)) (node (lf 16980598973) (lf 111057050419274) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537051025429) (lf 13087653934) (lf 909820588183814186) (lf 33537051025429)) (node (lf 1116998273120764056) (lf 981883680853491752) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7047274567) (lf 1062926485121916940) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 8560036922513145774088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 801717704989229068) (lf 13356032135)) (node (lf 25841275035655) (lf 119859854393416) (lf 1062952873937961020) (lf 25841275035655)) (node (lf 680003) (lf 14362001484) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 105014501195814) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3441009) (lf 909828284765110292) (lf 85771370446980)) (node (lf 16107700398) (lf 10200875032) (lf 16107700398) (lf 16107700398)) (node (lf 61028197523471) (lf 1116998268757835840) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880247) (lf 103360468910140) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 6789167522324991524902) (lf 5838675991)) (node (lf 135802102669491) (lf 105563585773596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1062977062656868447) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1335372) (lf 8560118010396182773810) (lf 270351)) (node (lf 138001394393243) (lf 1135012667535654952) (lf 138001394393243) (lf 138001394393243)) (node (lf 66528037642343) (lf 103358321360916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 7453286321284087955464) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 74772294172680) (lf 1106053)) (node (lf 1564815) (lf 878301994572759086) (lf 1062947375842738226) (lf 1564815)) (node (lf 68723570810909) (lf 138550143057966) (lf 68723570810909) (lf 68723570810909)) (node (lf 136355549880550) (lf 7785144340) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 84122371432583) (lf 3359055) (lf 1044912086343778316) (lf 84122371432583)) (node (lf 57728185999399) (lf 1117024662070427760) (lf 1062977063193772136) (lf 57728185999399)) (node (lf 963883583311200390) (lf 6862999539014284247086) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194345) (lf 909832139498405930) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 1062960569982205972) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 10201333784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 1135024762163822678) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712016057) (lf 122608834625604) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428900450345598996) (lf 927848736091652124) (lf 846767997195878438) (lf 10330428900450345598996)) (node (lf 31339772715033) (lf 85768350007324) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 738667311078342668) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 8707493781512778776584) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 765688905285664780) (lf 1409359877)) (node (lf 12953329821) (lf 963869282075574307) (lf 7453376419664914595896) (lf 12953329821)) (node (lf 1135011022429913244) (lf 117659958689846) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846250155) (lf 891817740586237988) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3391835) (lf 891802890870751252) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 98965710602256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060747) (lf 864790089333997620) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255332403) (lf 122607492546610) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 878285499884830736) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 33538930286613) (lf 864774696171208728) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 122608834625599) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 909835982755938374) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 13086818344) (lf 8560090984400371990570) (lf 3959644171)) (node (lf 106115288719513) (lf 14362001448) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315693637) (lf 891817738975625228) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 738665110243147784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6789149493632830849036) (lf 4764803079)) (node (lf 10773132748219717271556) (lf 1135014320695902262) (lf 103361878196284) (lf 10773132748219717271556)) (node (lf 11806492703664705568800) (lf 119859653066816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135039063399416036) (lf 1004396186532397094) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 828760191729549332) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 79169938063376) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478159274122) (lf 100060658991158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147507) (lf 1004413779926663224) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 878287699444989976) (lf 846766897684250660) (lf 15944596496403)) (node (lf 101167217918116) (lf 810733698323644444) (lf 101167217918116) (lf 101167217918116)) (node (lf 1126021967331803290) (lf 1004396184519131144) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980484285) (lf 1062960569982378058) (lf 16980484285) (lf 16980484285))) (node (node (lf 10477894764999764770828) (lf 12215148598) (lf 7453376411968333201450) (lf 10477894764999764770828)) (node (lf 33539064422427) (lf 100060390408232) (lf 33539064422427) (lf 33539064422427)) (node (lf 6912794663) (lf 122604942688268) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 6789167505832317108232) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 828739301813977100) (lf 22541666164743)) (node (lf 30239724199943) (lf 136347495497763) (lf 108859436351556) (lf 30239724199943)) (node (lf 11953832472922519257092) (lf 16643981388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194319) (lf 1044957720237375526) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3539313) (lf 103358656905236) (lf 1140973575)) (node (lf 16107700368) (lf 864774695634141208) (lf 16107700368) (lf 16107700368)) (node (lf 13893198023) (lf 9150666030031676768320) (lf 13893198023) (lf 13893198023)) (node (lf 9150697582724241866934) (lf 909830485197799484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 89620398997528) (lf 8707628905994274553894) (lf 10268893331)) (node (lf 100617327796375) (lf 117658213859356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 105012487929864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 127558315049064) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 14362632278) (lf 7453331380370105925682) (lf 188431)) (node (lf 138001260044443) (lf 136347495497768) (lf 138001260044443) (lf 138001260044443)) (node (lf 57731273269289) (lf 12818350100) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375389) (lf 801715508247674888) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8560181037701221892104) (lf 1597573)) (node (lf 2214830105) (lf 107214061436974) (lf 846777889579302968) (lf 2214830105)) (node (lf 106115557187741) (lf 12080185396) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255283307) (lf 860278799299035172) (lf 8255283307) (lf 8255283307))) (node (node (lf 79174032212100) (lf 3490127) (lf 891789699818504204) (lf 79174032212100)) (node (lf 57727112224777) (lf 7084234350616960499728) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248952557) (lf 1044957720505810986) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 127551134302228) (lf 10035172900632860393480)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 9298276037806919712880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 12818464836) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462601) (lf 327715) (lf 1062940778772856870) (lf 101715094462601)) (node (lf 35737953542169) (lf 963856088607408156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 1004393985764278284) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 828737101985120264) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 76970377510924) (lf 2483134469)) (node (lf 864779649611399312) (lf 1080971125033140276) (lf 8560199078488010473528) (lf 864779649611399312)) (node (lf 516155) (lf 138550679928886) (lf 516155) (lf 516155)) (node (lf 62129722712141) (lf 909817291058266148) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 3375457) (lf 846767993437601812) (lf 13624254603)) (node (lf 1053944579064422562) (lf 9664266256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 58829174300683) (lf 9298023803242437673012) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727597867123) (lf 1062972119552196658) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319057) (lf 107212047712272) (lf 801730898189238308) (lf 1319057)) (node (lf 64325255864341) (lf 83567984574488) (lf 64325255864341) (lf 64325255864341)) (node (lf 2039961) (lf 630578720997998600) (lf 2039961) (lf 2039961)) (node (lf 68727732084797) (lf 1044943978019749958) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361547) (lf 119859854393384) (lf 7453313361573549899818) (lf 10537361547)) (node (lf 136902151184565) (lf 16643981352) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778560549) (lf 909804096918732812) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8707601867903835865096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 747674511742386188) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 927847087293972544) (lf 8560199080687033729084) (lf 10773348927598900822020)) (node (lf 17248559293) (lf 138551351017536) (lf 17248559293) (lf 17248559293)) (node (lf 138554573168868) (lf 1004403883113906214) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797112474035109892) (lf 3178861) (lf 909824986230177812) (lf 9887797112474035109892)) (node (lf 16040452263) (lf 702645107438092312) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 100062001201206) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798679) (lf 1044957721445335096) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 13087473688) (lf 1062939679261229092) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 85767007567900) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072733) (lf 846751500964691976) (lf 2072733) (lf 2072733)) (node (lf 1056879) (lf 127556167467090) (lf 1056879) (lf 1056879))) (node (node (lf 10537361549) (lf 13087752250) (lf 909820588720734250) (lf 10537361549)) (node (lf 67623924949019) (lf 1116992771199516712) (lf 67623924949019) (lf 67623924949019)) (node (lf 15638257831) (lf 122606686879764) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 7453250292487068925960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3260743) (lf 8560117989505461846028) (lf 40133315338245)) (node (lf 88859811120682653817520134) (lf 113262784528460) (lf 127550328815684) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 91267250511910) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3277173) (lf 1062952873400696852) (lf 5301723147)) (node (lf 32439150206995) (lf 1080947480969150488) (lf 32439150206995) (lf 32439150206995)) (node (lf 13893165199) (lf 138546787221576) (lf 13893165199) (lf 13893165199)) (node (lf 66528306077753) (lf 122608163635260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 85764591607836) (lf 8560090982201348735014) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 136349911810076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 1044909887320743944) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 630578715964833800) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 1335392) (lf 846774594265645106) (lf 1319067)) (node (lf 9224227824150619963546) (lf 138546787221544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129453998121) (lf 108858027065364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 7453313342881852227592) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 8707773004689676255240) (lf 1597575)) (node (lf 2214797329) (lf 819754099167117364) (lf 8707709980683172020280) (lf 2214797329)) (node (lf 139100906021021) (lf 12080382004) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 860285396368900132) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3227987) (lf 8707908114877520871436) (lf 1138699)) (node (lf 10920940896786378440712) (lf 7084252365015470014480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1477237857281687620) (lf 6863008549512073887796) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1974505) (lf 860288695843356722) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 6936723459416915230756) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 810731502253277208) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 14965792788) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599027) (lf 127550328922180) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805780617) (lf 107214061027368) (lf 909818391979180070) (lf 10805780617)) (node (lf 66524279119897) (lf 11677319208) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990819) (lf 860288693293219852) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 1044909887320129544) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 76973598736396) (lf 4630814725)) (node (lf 417827) (lf 107214598144054) (lf 8707908139066776682552) (lf 417827)) (node (lf 1564859) (lf 113262180548666) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 1044940127917113380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3490145) (lf 801734195516096532) (lf 13624369291)) (node (lf 1433647) (lf 131951059927056) (lf 1433647) (lf 1433647)) (node (lf 99740291233316286277107722) (lf 1080962874132201524) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 1004406083345154104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 6936804524210208047140) (lf 3422724115)) (node (lf 64324987297813) (lf 83569326784536) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 122604673466376) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619388) (lf 1062972120894373958) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698373275) (lf 136350381572136) (lf 7453331375972059414570) (lf 14698373275)) (node (lf 1116998273120780468) (lf 864790088797028392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 129757943210148) (lf 1044940126306500620) (lf 129757943210148) (lf 129757943210148)) (node (lf 3211529) (lf 6789149491433807593480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 8560054939110678544396) (lf 11208351879)) (node (lf 1026919682161262724) (lf 5100863523) (lf 1062952873400877116) (lf 1026919682161262724)) (node (lf 1597507) (lf 16107044936) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 91265841004582) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3211631) (lf 97864319909908) (lf 702640716170477700)) (node (lf 16174817455) (lf 702645109854011416) (lf 16174817455) (lf 16174817455)) (node (lf 1495254455082844172) (lf 1135009369000837178) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16712130791) (lf 101162855161912) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 864780748853870616) (lf 8560199067492894195748) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 105012487815176) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 129757338239058) (lf 1007727) (lf 1007727))) (node (node (lf 12684894365) (lf 1335368) (lf 8707908131370195288106) (lf 12684894365)) (node (lf 103916399648923) (lf 963875879145439272) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 122607492284436) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 6789203534629336137736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 7305757406889440149516) (lf 40134926016521)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 8707908146763358076998) (lf 1035927981531652258)) (node (lf 98531217821735768226848834) (lf 14630518874) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856946281) (lf 846770194809847850) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3375481) (lf 5503483924) (lf 9731956875)) (node (lf 63225610002451) (lf 100065759117336) (lf 63225610002451) (lf 63225610002451)) (node (lf 16174932113) (lf 1117024657037197384) (lf 16174932113) (lf 16174932113)) (node (lf 13872528070710259417144) (lf 1062952873400721468) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 10469531676) (lf 7305739406784581795878) (lf 14429905047)) (node (lf 1515577) (lf 810733699934355484) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1062972116733624328) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 6567671468958578475016) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 16107044931) (lf 1044932977064706098) (lf 1826977)) (node (lf 35738222026781) (lf 1117024657037197352) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807456308923179341512744) (lf 12818464788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 846751501300236296) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 8707709954294892953608) (lf 90119)) (node (lf 1237135) (lf 16912449603) (lf 909824986767245362) (lf 1237135)) (node (lf 35738221977629) (lf 11677532206) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664621465828) (lf 129755190755348) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 891789696731480076) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1117010368419266646) (lf 1044946172009840714) (lf 22542605918217)) (node (lf 127008023109831) (lf 136355548954736) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200723048) (lf 891817740988891178) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3187075) (lf 1044943972181000212) (lf 11745222791)) (node (lf 102816485367955) (lf 113259898847256) (lf 102816485367955) (lf 102816485367955)) (node (lf 16107815056) (lf 138546787385420) (lf 16107815056) (lf 16107815056)) (node (lf 17249018089) (lf 122608163913788) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338296188949) (lf 878304192388087836) (lf 7453331373773036159014) (lf 31338296188949)) (node (lf 35737953558569) (lf 837755299040804892) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 76972189450252) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 7453115184498247565320) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1044909888126124040) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 107214463926324) (lf 1044936275599589432) (lf 6510092321)) (node (lf 864795044787683484) (lf 105565330604086) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040943819) (lf 105014366863396) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3424599) (lf 828752495148040212) (lf 2885804043)) (node (lf 10994736881380318601250) (lf 79169669365776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 58829174317131) (lf 837768491569725492) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679219) (lf 891817741525762098) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 107214597963811) (lf 8707610890496253411364) (lf 9731940489)) (node (lf 64324987412517) (lf 8855256894083166552088) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 122607895044152) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 12818743364) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 107214866432040) (lf 6936777505910978658346) (lf 3959660571)) (node (lf 106115288719541) (lf 589864) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047258181) (lf 105012756250636) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6567779555349635563528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8560027917512914272268) (lf 1105927)) (node (lf 1351717) (lf 107214598307894) (lf 103359596494908) (lf 1351717)) (node (lf 11806492703664705601592) (lf 12885524544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091627) (lf 90167738884132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143932939) (lf 3228003) (lf 1044928579017981972) (lf 42333143932939)) (node (lf 11142328850567594852390) (lf 810727104206766096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981897982089117834) (lf 837769591349788726) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936101522781798452) (lf 891817741928415288) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570453523) (lf 107212047974416) (lf 7305757420083579682852) (lf 5570453523)) (node (lf 846777897163571364) (lf 1116976278525444120) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698504347) (lf 747672311309844488) (lf 14698504347) (lf 14698504347)) (node (lf 17249050861) (lf 122609103159370) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143888187405) (lf 12080930868) (lf 1044928579018194986) (lf 18143888187405)) (node (lf 1531963) (lf 98962489376808) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 1062972117002059788) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 8707610875103090622472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 8560090967907697573900) (lf 7305658333200028598407)) (node (lf 56628003282983) (lf 6443040803) (lf 909835981346619460) (lf 56628003282983)) (node (lf 1630403) (lf 14630469708) (lf 1630403) (lf 1630403)) (node (lf 110620845065368920025317422) (lf 122606687240230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85771571798148) (lf 3457393) (lf 1044936275599491092) (lf 85771571798148)) (node (lf 16107552912) (lf 810731499300388888) (lf 16107552912) (lf 16107552912)) (node (lf 12322848423038629232654) (lf 1135012667535753280) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781975) (lf 122608163520572) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 963859940656201752) (lf 6936741474914936373286) (lf 3691175955)) (node (lf 101717107859607) (lf 10469572636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 909832137216704520) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 1062977070374420584) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1597516) (lf 828760195756130354) (lf 778273)) (node (lf 102816351084699) (lf 5100863528) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454243881) (lf 105015977410580) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473689) (lf 801715505965973512) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1044909887320522760) (lf 1138821)) (node (lf 1826959) (lf 878304193596047406) (lf 8707908135768241799218) (lf 1826959)) (node (lf 11658900734477227950108) (lf 100067638165556) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 136355549880548) (lf 12818743316) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 84122371432581) (lf 3408207) (lf 1062926485121695756) (lf 84122371432581)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 7084360467899201519662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974511) (lf 909820589593149482) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 3416479) (lf 111058459639828) (lf 1187857)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63227757748243) (lf 1080983764853325914) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153058410315186360) (lf 111063492804676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 891803990382641190) (lf 10330428896601853558792)) (node (lf 66524279136297) (lf 1080949679992668188) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1004392886252634124) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 630578722407284744) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 801717702841499660) (lf 2483101701)) (node (lf 10805780625) (lf 963877534721294388) (lf 8560181064089500958776) (lf 10805780625)) (node (lf 1135012671898681500) (lf 12214599734) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15772246187) (lf 891802892548751396) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3490139) (lf 1044925280483049492) (lf 9597722763)) (node (lf 102816082649227) (lf 100065222246416) (lf 102816082649227) (lf 102816082649227)) (node (lf 58829040082955) (lf 864790089602433076) (lf 58829040082955) (lf 58829040082955)) (node (lf 7718199347) (lf 1044940128856637490) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 734172510832263184) (lf 8560054952304818077732) (lf 1187981)) (node (lf 64325524332597) (lf 864774696439644184) (lf 64325524332597) (lf 64325524332597)) (node (lf 2040023) (lf 127558314950719) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 108864469614662) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127819) (lf 13086851112) (lf 801734199945347114) (lf 6107127819)) (node (lf 136902151184567) (lf 14630469672) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693605) (lf 891789698409218060) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3178813) (lf 6936723446222775697420) (lf 2617368583)) (node (lf 10773348927599102173218) (lf 107214866546746) (lf 8560181066288524214332) (lf 10773348927599102173218)) (node (lf 12953559225) (lf 12885688384) (lf 12953559225) (lf 12953559225)) (node (lf 131957302051044) (lf 860285396503117862) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 846774590507466772) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 79171280273424) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710789) (lf 100062001168438) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 105015709155384) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 89620398538776) (lf 891802890871013412) (lf 15944596496389)) (node (lf 103366241173668) (lf 837755296490520604) (lf 103366241173668) (lf 103366241173668)) (node (lf 2072795) (lf 860285394489851912) (lf 2072795) (lf 2072795)) (node (lf 1153060609606910140) (lf 111063493148746) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10478020867438799962132) (lf 12214362166) (lf 8560181056392919564330) (lf 10478020867438799962132)) (node (lf 67624059232299) (lf 963870381587218472) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040927463) (lf 105014366601236) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 6936741458422261956616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852209159) (lf 3162439) (lf 7305739392490930634764) (lf 40133852209159)) (node (lf 56628540203047) (lf 136352529055816) (lf 1044946171204288580) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 16912449612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194287) (lf 1062954526560845862) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3178869) (lf 891816085010481172) (lf 3154255887)) (node (lf 1466419) (lf 83567715876888) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 119852807848008) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1004413780195098684) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 107212585041944) (lf 6789203551122010554406) (lf 10268893319)) (node (lf 135801968418983) (lf 119857237147676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 74773166702600) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 129755190820972) (lf 2056439) (lf 2056439))) (node (node (lf 516119) (lf 14362894422) (lf 846774591983943730) (lf 516119)) (node (lf 7010609527555859234970) (lf 138546787188776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500738633) (lf 6375899156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391773) (lf 6936804508817045258248) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8707754990291166740488) (lf 1138823)) (node (lf 2214830097) (lf 1080971124630487086) (lf 7305757431078695960632) (lf 2214830097)) (node (lf 139101174472891) (lf 12080218164) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742795) (lf 1004393987374891044) (lf 7315742795) (lf 7315742795))) (node (node (lf 83572078723204) (lf 3539279) (lf 8560199054298754662412) (lf 83572078723204)) (node (lf 57728185999369) (lf 684626313029550096) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 9298023799943902789678) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952557) (lf 1062972119015325738) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 129750157590548) (lf 1224988445433233416)) (node (lf 33538930286643) (lf 7084360455804573614104) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 122604673818632) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 6376013892) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 1335336) (lf 91267250290726) (lf 10268893321)) (node (lf 66524816023605) (lf 1080949679992864796) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 765688908842614796) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 846751500763037704) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 909804095509004300) (lf 4630618117)) (node (lf 303139) (lf 878304194132918326) (lf 8707773031077955321912) (lf 303139)) (node (lf 516151) (lf 105565599039546) (lf 516151) (lf 516151)) (node (lf 68726792478797) (lf 1004413778584485924) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3408225) (lf 91264028819476) (lf 11476787339)) (node (lf 1053937981793255562) (lf 9664299024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233317385855918146) (lf 98961147363380) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528306159669) (lf 105015306780722) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1204243) (lf 10939924496) (lf 7305712384087305895972) (lf 1204243)) (node (lf 33538661720085) (lf 83569326751768) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644751512) (lf 1004379691844468744) (lf 16644751512) (lf 16644751512)) (node (lf 70926889558125) (lf 1044957722384859206) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 10939531304) (lf 8560118005998136262698) (lf 12550643867)) (node (lf 136901614280857) (lf 16912449576) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906709733) (lf 105012756365324) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 738665113464373256) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 6789167508031340363788) (lf 10134560903)) (node (lf 98967120789636) (lf 927848738507571264) (lf 8707773033276978577468) (lf 98967120789636)) (node (lf 12953526433) (lf 622664) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 860290894061338662) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461060) (lf 3244397) (lf 97862038208532) (lf 9887797112474236461060)) (node (lf 131403384938639) (lf 85772107743256) (lf 131403384938639) (lf 131403384938639)) (node (lf 1495254455082893380) (lf 8855401025763917086774) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7986798647) (lf 1062954527768805432) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931263069331474) (lf 878297595049787416) (lf 90167738662948) (lf 10182836931263069331474)) (node (lf 30239992635415) (lf 85768349745180) (lf 30239992635415) (lf 30239992635415)) (node (lf 16913219740) (lf 860290892048072712) (lf 16913219740) (lf 16913219740)) (node (lf 1056863) (lf 127558314950738) (lf 1056863) (lf 1056863))) (node (node (lf 12684861595) (lf 12886237248) (lf 8560199070791429079082) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 102261024309288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 105014769303572) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 8560054936911655288840) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666164741) (lf 3293511) (lf 8707691942095406694412) (lf 22541666164741)) (node (lf 100617059360903) (lf 6443073571) (lf 1062977062656868420) (lf 100617059360903)) (node (lf 47834058006599) (lf 14362083414) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040714415) (lf 122606687518758) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239495) (lf 3309941) (lf 103361878130708) (lf 3154239495)) (node (lf 63225878454323) (lf 1116976278524985368) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532717255) (lf 117654187327560) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259515496) (lf 1044938474622804028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 107212853018652) (lf 801732000922091558) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 138548935098396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 1044957718224109576) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 6051162634893771505672) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1597536) (lf 891810587452407858) (lf 1319063)) (node (lf 9224227823600260169882) (lf 131948912312360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500509225) (lf 122608834625556) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 8560117987306438590472) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 909801899304763400) (lf 1204363)) (node (lf 4362346521) (lf 878301994975412276) (lf 846777892800528440) (lf 4362346521)) (node (lf 106115557138589) (lf 131953475846196) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040960235) (lf 1004400584444756004) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3277139) (lf 1044912087149379596) (lf 1006739467)) (node (lf 10920940896786378424328) (lf 702640713149677584) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1477237857281687560) (lf 7084369478396991160372) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2105585) (lf 860290894866645042) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 3506559) (lf 747687702660694052) (lf 9731956877)) (node (lf 33538661834789) (lf 8855247886883911794712) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 12818571284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 127558314950724) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458905) (lf 98966985670696) (lf 1044926379995054118) (lf 12416458905)) (node (lf 35737953443865) (lf 12080021544) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 1062924286098046984) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 6125057699778824273932) (lf 9463472261)) (node (lf 1351843) (lf 927848737836482614) (lf 1044936276405190712) (lf 1351843)) (node (lf 1564855) (lf 12483035194) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 1044957720103157796) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 3514795) (lf 828755793682972692) (lf 13624500363)) (node (lf 25841409253391) (lf 136349106503696) (lf 25841409253391) (lf 25841409253391)) (node (lf 99740291233317385788735498) (lf 1135006070465953844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 101159633674296) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 828752495953510436) (lf 5570207763)) (node (lf 103916265447603) (lf 1134990677303197720) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765570287405265141786) (lf 860277697908342792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020102025499227553852) (lf 108864469893190) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8043618171440365453450) (lf 138551552344104) (lf 8560136020396645777450) (lf 8043618171440365453450)) (node (lf 9150449853405433594008) (lf 98960878764072) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1892455) (lf 1044912086343999500) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 6936723444023752441864) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 765688910251900940) (lf 13355835527)) (node (lf 1026919682161262724) (lf 13086851144) (lf 103361878310972) (lf 1026919682161262724)) (node (lf 565315) (lf 16643981384) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 122606687125542) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3285391) (lf 846777889042399252) (lf 702640716170477700)) (node (lf 16174669969) (lf 702645111196188696) (lf 16174669969) (lf 16174669969)) (node (lf 1695823) (lf 105558217130048) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 122607895478328) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 107212584845336) (lf 8707773020082839044132) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 98966515908636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 74773166587912) (lf 778327) (lf 778327)) (node (lf 974959) (lf 12818743378) (lf 974959) (lf 974959))) (node (node (lf 12684861581) (lf 589891) (lf 1044928579823796266) (lf 12684861581)) (node (lf 138001394393267) (lf 105559559241768) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 101159298072596) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 6936777487219280986120) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 7453331359479384997900) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 113262784675918) (lf 1044943972986585158) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 131956025983066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926084186217) (lf 1004406082405629994) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3424633) (lf 127550328700948) (lf 9731956871)) (node (lf 63225878437907) (lf 102264782405656) (lf 63225878437907) (lf 63225878437907)) (node (lf 1966286) (lf 113256140750924) (lf 1966286) (lf 1966286)) (node (lf 13872528070710125199416) (lf 1062954528037240892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 8560118003799113007142) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 810733701276532764) (lf 35737953558581) (lf 35737953558581)) (node (lf 876579) (lf 105012488208392) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 6789032397843495747592) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 16107724912) (lf 1062947375842623538) (lf 1269911)) (node (lf 68723839311931) (lf 98967723868206) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751456828358694338600) (lf 6376013844) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473695) (lf 7305757404690416893960) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p37573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f7632386490b3d0b5e3c082d704214f6e03285df0925041e12287230e3a0c4a082c107020a009a238c45f08e14f6600a858904b54f5e2c8801d269515b62ad87950ad94e869eb93a115de0e245e653a1873e4e829ebcb2d19920e345ec53d58b06096a9e9c23f0baa4adc0068280a7a308641fe93cf834e073a9e6c5b70c154f2e10d88c1039e1fde43087f6a793089c9d953c7845e068a9e2c72307e14f0e15883f08ae3156c2b8466b8baa182a334c66b0cd2167a9e0c43f02e20dca9dfc8b911ff240447f53bda77a4efc576838b15d14efe1d1839117954ef61d2838f07422c829ddd0051f16072c7ce53b98baa181a9dbc4cf09aa4262599c45f007605649bd847095ef2ccc57b53b5a7622dd29d9c55b0f2a15b499f844aa763314c1fe8c4287e710f41f94ccb83ea07fc0d14bd58c32028c2c082a9119a2096429882496672ccc1cf838917a92cce5f1838d19952ca60fe820b03452bde5948af7070e2cca9d7c015003a02429d6d3a92757016414053a98bba17643c04301847a0c029d3c22903454e9639183f2a7471e6c22d53a196460e1c596539f8b76096a9cec5c5009a17fc043939b91a61f0645987c094af26c44b2839f14ad4e6623385d3091d4e5e12085d504f94e5621d82310842116a9c9c0ef05951ee62e586ab06b2160413a87b911990fd621e83f4a72310f439183f4a71f18bc05f82b8a71b1e0c35e873ca70b028c30c80cd270a4e229c5c5a70bfd4e2611d80a305554e1e24d85a708e14e1695f87c4a70700dc2395381847602b4155425f847e097a239c5ad08e51e9e26a85ad0c32117c11d80a3006e1e9a435c8b310d54dfe09f8039067a4b8496c81588fbf22cc3ef469b8d361a343c042578086095a9bec3a50d89097e021825ea6f721b43f0c8530fc14de62c6858f0e5d4a862ef92a0a6ef16dc2ea934ca6eb197c21c80ef0591238e486890f11c54dce2ad87910add4dc62d5802f26094dbe2d5873b0c854db62d786190476028c98482a926d74afc402536990661f6a9b3d34d0f2e1e029b2c4670ace159424947098e061c243c05363815a0aa2419c90710654d86634863919094d7e9af85b30b5e49ea9afd1550b56455a1aec43706b94d76018846f01061ef63de8864a67310cc99c535b806211ba13fc24100ca0b5413f5359816a131a9abc1b9036a131a9aac855104f245c41341cd8ab615bc0e69353916e4d4648787eea69f1b4499b534d8e3e1c742cf40e78c4e19e2071c0e3001e039a9a5c24104fd4d2605a84c8a5430904950534783d604629a2c1a90a854d0e32f8686a68302d4265533f90ba22f645f88bca67b16e499dc04304b54ce6113844ca66f10dc131865f059607b41af53358e3606c41eb5333887a1cac3348780a663158c21e872d0f014c2e2c0930b0c854cbe194813d02b54cb62d48252a65717340298482a6530a1c993c251264b0214991c8070f7b24243de53218252025298fc12f01c14c764318470a6371c8c3c0531983be039298bc8d710114c5614a8250a62721bc43153118d324c3e3a6865088d7117c235530d8b12160c247530b91aa241c4615309846e00d412a53078c2e18fa97ac03f25e94c1611b930386720952980c45f08e54bfe30c863ea5fb11bc97dc64325f3219c46bc8fb11ad4bde33d82e6a5eb049c07052f38b16161415b52f186724ba639d86c6903b4ba440e47b18f6223d436347a7855620743d3886308e54bbe375817d06ed4bb60998094a5d709442fa863e90ff21fc974c90710c54b9e33d8502a5cb16c401d8472a5c704fc0ad52e18b660cf412a52df843607cc2b687f9122e22d296ec4650d4a04fc28a52db82b64b6640587dd91be1f7296bc87f120e1f1296ac1650d9e064437e92d38fd222fc48152d1886e058c368835f259f1bf441e891711f94b362dc8258813702cc06e40998136003404c52cb8c0a4b0638087070f01191623492c08c8319142ba8640a58318bc05f84c8902320cc48388ee80eb4b04408407380ea01cc5d352c98ace19dc27d481782e20ea40d147b98f72205a963c81510ef22cc43b52b3a5662072962c7630d0e245448b88e0a587241c43f486f8f4e21ba960c907119d4afe483881ca57b113c1e252bb82e6084295cc6190c2e471244fc7b1113d23462e284808f571eac46848378f6220da438c7ab10e14ade2dc825a8f6b1ed441152b58c8621fc959c90711a9204e4848812a56316e42dd9276a55f1a743044887847e095a3dac7b5110d207e4098909103d096e11f825aa55b241c40847ad91ae1eb447986c6a55720d4410c8fb10414aa611f825ea54f171c2ff47d59176195647487d482ef05dc0bd80268ca319542c2865082eb05e40ba8026a54b05bc0b68026a54703bc08d52a180ca0a0294fc847122e242a225c43308954a7694e839706fe0e4c5ea529da53a332c1c08be2a53b0e141cd8bcaa53706d40dc84caa46f4a6c91b84d524454a6e26984d124514a5e234929724ae4a6626a9244a52f134c268924a84a308dc1284317862e4a5c94d914d063247d218bd299065e0c5c195913aa5370c741999132a52f4a5c94cd29906460ce48985299a28a0c7c8f35297a27a4784193921ea52b1db43b5929380ba0184108446d88be11b2948d291252600ac017902aa5274a447c880351ee94a46016803300723dda947c2270891) (ReplayFast.packedGroup 6 0x51ce03d811a8f8f1eac3e35471a84e1a12a37c22500f651b62b893f7032151ae1299469901e21b2a33c07b023a51963ea8570a8c7081c0d154618e3612942a1545f889251763f48190a8b703ec275545984324ecaa2bc72d0a99198e38b81a7086a1e1c10d855b116a22dc423935111ea0f641eb81cf03a21cfc39e931d01461864353813d019218fc46a92bf1066200c15483010dae198c463545582e20ddaa1ac65d2869244e47686848ff74d443fd47f78e7e1fdc489545383a2506408c54518362150aa27c17106f1513602c934aa89717549a5544983420262a23c165032151163c4844aa88716ec12c54418bbe1242458c7150a851fae2d793ff262e190a344c7eb11611a0e34487550d0550fe10c943d8f26112aa1dc7d710b950e63ca844aa86f1e943ed8158a86b03c427454338caa046aa18c8e70d0d50be05a80e4a6a707449a9857091db217c476542d8f4a218a3f4c7e910b950ae0cb8210a8534e7404a54278ae2509645e88eaa84722343e8542182660262a0fc5f52685507633282caa75717549d5541b82361f6434354198caa1fcaa0bc89f10d1505638a8540a82715c4a08c73f281f23d445b540d8faa046aa05c44f085d5026224885d280f22f42b8540590d61ffa9e1c82510014eb646388b4a73b015402b8210a7271ecc3ff53878b6e181a9a3d34703a14e0e0f988caa6ff046434287d98fb223b29bbc03f01ba4d8e00b8090a6bb16c49f4535b8b6e4ee29a7c71512014d16078811aa65f0104443532d8f0e15c2994c8e70d094c7639e85ab0e7d4c162d8931c85af110416b4bd584762f5296fc55b25bd4bf622f92fc8f7308e43dc52f189324e72970c2412759073610d81cca5a3117c9ae528f871e4d3a57bc02f265124861c892d0923f16cc978491d88824f0a48dc4d5270524660189386922f10e49c94915a77a2bda487c24126ed243611b937e88e7117c239490988be4d6a483c61d26c524062ae934491a3118446848fb80724b82474c5b3260922fe11b932c916700ec997444d807e4c82126c237049910ce219844c859310e416442a784760a9a155c23b05550ab611d82ac855308ec15444bf88c612fa457c223254511f6230847c89071184241435f886e0d7a13ac23904e909ce11c8272859710e416544bb88c612ea1adc43706b50b1e21c82c684a708dc129424f846e093a12ac23704a90c0e11e830290c310cc947444988661122223c433088d1116219844488df117c237451388ca144a23fc46108fd12062308480890b1184242451188ca144229fc55d0a7d150e2ae854289d3158427447f990c21fe242fc86110bd211643088449063218441847eb90c21faa3ecc8610fb107ce45f81f28feb22fc3fa4895917e2252429c8bf115d1f5e45f87d68fd322fc3f4400b90a6002a407c853101d1f3e42987ce8f87214c3e1483b90a620ea3d9c8b30f651f3645987cc914322cc45048e791d2239a449c8e9112521f6474887c905b23a441648a79202229a43dc90110f523d6487890c915b243c456488b921e222a424c90f1091231e48b88c68f6f245c3db48ab922e22aa452c9171149223648b888c908f245c423483d922e20f246fc8df11e9214646f8850910723ec44147c991f61f22333c9090ccd200e48388028f4b241c3d24899920e22623b1c91d0ec523764908762919b24643b148cb923e1d8a464c91b0ec5231e48a87628ccf2374333458191921602462c8c70b01230e46285809007230c2c04801919a16023ffc8cb0b0107ce40081f28ffb1ffc0f947f9900607ca3f7c7fd03e51ede3fc81f280171edc00547b38f66002a3d7c7af00151ea63d4800a8f4b1e94005456f8436156c2b788b7121e1fbc0d381cf121a1c5c39e88b5122e211c19483d6a60708dc2d5930287af10d41eb43d9886a0f622a0c55d0a81147e2af851e8a47157c29145218abe1482273c56109cd13ae2b084ea8973118c25c44bd88c612f225bc463096d145623285148ad3156c2b4456b8ab615aaa01c2270ad94f1621e93c4a74710ec9d153ab84824eaa9d2c43d27494e561d9939484af08fc12b5401844a4dca99cc79526714e0630e9380a6af11a49ab535988d24d629a0c46926814b9622f92e4a7ff16bc984530d80b64c3299ac43526694b3611f92cca69311a49a4532b88c24caa16cc44105b1096611f825889f7159c27d42b384860aca15bc243056d0ad612182b4899b11a426644c788d2131a262c46909890dd621f837486f310fc1bc437b887e0dea1fbc43d07ed0fc621e83f087df10f41f7428184820a0213ec24104f90a0e12082828573090c15c430b848a0c2a187c245061d09ee120827a8923119c248452d8aca14b21b9c43f06e50dde21f837686270914189430d848a0c32188c24506210aee12182ba8927119c249448f88ce123a245c46709151236233848c899311a426444cb88d2132a22dc43b08b515362b1854ca53711a494d53db88ce4f6a9fec5bb26754e3e121938ea5df10fc97753fb827a0c049b4815aa7f306349fbc8b90fcb24043f2427f8bbe09fa3fdc7fb03e54fd601d8470a7e7056c9f8d37b08e14fbe09f8b329037240440d53ed908622a645f88a8907f240441f53eb836e078212ec27b04fa00342c1825ca7d31b149f3c47127cb21ac47b53e3827a2cca9f0c7df11ed4f7e2ee85d50e1d)) (q (ReplayFast.packedGroup 6 0x10fc21d95952b32309a732c13f1cc95666aa583150d8a351470a803902b256641c88e52ab33351470a80392a960c5421f843b0d8a056437781810785565e398842aab2b1a94732555b888210ec737c69305c939a646b863c9c9755d40684d91888210ecaad48e191c21a1a46ec83111b935166c8933d1ba635147348e4b1ca61db43bd8e730e1e169437a8e731b22392c729954b062a1dd43b693fd1cb639bc01d95871c9e0d0c72b874f2b271cec6454d459b22110421d8d452b23049c1714d459c96394c10481fb087635140d18189160155c621e84412ae1563e15a82b30b0a003c12d4d919b22552cac78dd300660d0c7278e731c96394c18a843b2abe561cac18ba4ab1f364472b8e4b1ca607ec101843f0876374c0f081cb16c22d941c38b4a9c97552c1a283411cae39cc7278dd32b1a364472d81cb0d4e04f4aa5831508be22cc3ed87dd106621a4181891b079239bcac48e4aab1b110421d958b825e0b8aac4c43d088251f2ac3c6a7027a5614180883910661f7c477815907461b12ac2c38b07125602ac1c6a7027a560c180883910661f7c477937da6fa0562ac1c38d071e56060ac93e10d8955fe2dd825eaafb4afc46a863caaf7028c06a5579879255de30c9388aaeb1f2440455738c5e0aeaab8c0b3056555be37783beaadb12642e2804d090555ae01c92d982b24b641295569892a17149c55567807a5482ab2c6af028e144aaa9cca116320e24656554f84a61b14aa6c8df1015552eaa58e152a9e10fcaa68c0eaa97558c7278e5b2abe553421f843b1ce6374caa9803b2a96327c3538301107220cc3ef88ef02b21b140c083a30776394aab1c43d087e5586186830b0b0e0044954554baa960ca4727555f9ce616c472d555d8d4e1b12aacc13305c5554e21e843f026e04f41858e4eaaa3043c33d82eaaa9b10fc21d9559077606041be95531c2a5544377954d0e1a06842998dd31cd2351401c85a9052a4bc45e186d902d654a49f6d3ed0a41556e34e82eaaab3553421d8e532aae14d4aa85557aaae0e1c1c68b16aaaf2b9c1c48bbcaaa7554421f843b2aa6555629a83baaaa755346e9955104121db40fd877b0876394c38785b9255201046a281a303122b9c1c38b16aaa3553421f843b18420ef4729838b071e2ef2aa7d54b1c9e0c946e9554daa96393c73983291ba5552e21e843f061a0c2c2c380111ba64aa4739833d1c29552621f8441197f016413d4ca7886a1c5c4634b7b96f632fc2028ca6aa8f00f42359545a8d20942358c6b30d61550e38b873eaa8300e4126549981f65262a9fc89f0b01538e11280f129c615c2a9ec0872646094aa9dc2212a7306343f2940f917215c2047c787281d02360da81b3011e02340135537a87610ca0d2c0c7034a0742a9ac1a72a671c5c1eb55318dd20deaa97c7952a5554b610b88b511761edc32a81c3022952ce11294b2aa5708942b855298db205ac1af552782ca1b3c28f552585de0d3aa91c8e70ec554862da84708fef10143fb551f917222ec47f88e70dfa1d7c3404845908a2302a8ec65d0d094d869b08c80aa1f0e44a87551b8722058c368835eaa3317c45fb54f991fa069c202871729f1545e2f98920aa2b05f4296551384420642a88c6cf0df130b60b181651859543e0b19506aa1b06cc0f0550b8bea127aa84cb130c722c3aa83c78d28db0884a3655058766068aa81c1b708320782a80c21f08121e241ca8448a9ff10f40db8210a9fb06dc1fa54a780f6529aa6cc16b29b1531ea63846ea9f7189415b54a3883a528aa1cc227287153e642383d8a8a31c6ca285329836e4e92307c6390f0a086c99693292825183630685830c1d520e32f80ef0fda1fcc413865511ce520a9a3c2170fae1fd49a354f78192085c99687d502311ff63fe8118a9eb0894a79d465023553c601f80dca9df012c13a54ed80f60642a75c62d057153a60f483d8a9cf086c99654e58e2a1cfaa6bd4d7039d538e2748893912622eaa70c3730dca0c42a6fc16503e5503e2b8940f0e79537642288dca95f0874a5754138f0e504aa6dc1ed0235536636c835ca8eb51d444848978ff2225aa11d4230235506608d9419039d535e3fa884c8fef069c38b87f703a153563fd81cea65322ec3ae9328a9a7012c2e39392a9a3206c14e54cf81a253363e7886ca9971ecc41154c9870651baa63c5ff298b1eac43254c38f125176a2e8432a9834e7404854bfa81e15c2a5ec7e510b210caa5dc5db09214bce4438259001e4bcaa5cc0410b764aa2a45d48b09d122b645688b6a96f08a40f054b5889607443fa885ca96703c408c54b1a8d211c2a57c65d01e24dfaa56c5b90c1551fe0d3947ea9571a1447588bd0ad152a60d981b5004d51fe202947ea94f058c0c854a584220db416c47fd8caa1ff2447c8ad111d506e2fa807d2835528e0db9390a94315c49fb8192a93f190ca4ec7cf11b51b8e3718780a9371294a4cc66509d11ac63588780a92f199416454958bfe524e3d58806a9234a6c27d548f806e0352a46c7a5100a0952a22c40b2889522ea118118a913085c9968663880a198aa43c77705b1521645d88e70caa22d441380ef0cbe520e9a18917051e046aa2cc40b28b152060d3947f8e2e0f62a3ec62505694aee2b292baa8f71e24a3cc44b0e7e215e47a885690fb21f445d5477912a232aa3ac8a70a41) (q (ReplayFast.packedGroup 6 0x1a246b68f2f007e04a402d8093030206840ac8ecf026e1bd418986a10d891a2644c813f0d4a4b8c0ac88030a26145436286c7042a0594255871512021bd434481909a67226417982391b6e34cc6d6813f0d4a016c40185130a2a145c255848d09da36ca7a7cdc91e9e55c474c4f4f807a0bcc14488bf1e9e3d7aaeac1290a113d3e40687df05e6171c21e843f027e056c0e08f4f0626574e008801f025e037aae8c1291afd3d3e3508f4eab9f571c01e82f30b8e0a2421e843f08820c5419e830b061a04dc00f86a10b2a0aec6e48e991ebe09447a7c45f05e608e440288991006145430c861d0a723dbcaa58f4eab8f571c793833d1bd9571e78a84651b4e0bcc2e38289047210f421f84412b8e0c2c1868137003e37b4350859500720aec45f8e81100a226440185150c32187429c8f212a963c3aae3c2f30512093c6d395c71cb63c82ae6c43d08821894ade55c785e60a242e388070f56202c46f8da72b9a17ec33d812f2b8d57367938f150dea1a94760833f123e3b8a98bd3170c7d572e24c8d3eab8f110421d82e8a73702149cd85fcab7f56fc018802b1b4d56fe6ae80371a654e5e2e285fc9a8b0ccc19e8de085e735149cb82f2ab7704fc7af55b7827e38e2ac6c6ef0d8955ce05180a51d0255cc787555f8666094a969c03108e21ef404242f39a8a4b4c179555790ee1ffaaa8c86308e121d63d88874a78718749e19380a7ab0a5c018886d10ca1f0c3d5808707224e2a975c81d08dd4b4e21f844104f6003421f844127aa09f279cc58d0ca53cd6006825a85e70bcc743ce870b52169c7134e879e3616d471e42f39a8a3a1c1794eb3907e1fba743c44108761a641724e2d8b1a192a6bcc5830b1a193a6b9c1652a22359e969818c9ac71db43bd870e9a97555c5dc4d3f809a021a17fc70f05fb1bd461042f385e60bf418a82ff1a7e352c71e83271d5d352e18a82ff1a9638741948dce9a970c5417f955f087e11041938eb31d4d34fe71383271d450bf6aaf844108760bf47848f1b1c4e1714aa48d5d009a126414a802f04a6203440387c12aa1331ea4985fa85fb0bccaaf95bf0d4e35cc17e8e2d198e0a54add4cc7aabe3ce46638d631ace1864ab98e8685fb35cc17e8e411af200f424a82952b6e11c217ecd73092a1714353823d08be10f421f84411a96552469f804d006209ec13e80170b1a0aec70c861905fa1ffc719887725d613226a5c6a7087a10fc22095c7052a09ec13e95491ac6005c2c686190576352a6b9d55f1e6a38f47b195491ae6125cac68dbd09aa4ffca348908ab7f56fcae28eaeab9318dc40155bfab7e571621e843f0882571413d55c7807a1254ae1d4b104a50bce21e843f08820bcc7b495bf2b86571600c83130b1e09f2ae1c43f088209eaae0c04d0312021aadfd55f087e11047518ea71c3a3ace759827b007a01646a782952916094217fc43d087e1104186830b0b1e006414142f3aabe10f421f8441047a0bfc78d8f351c7a3d8c22f95491ae6125cac68dbd09aa2424431886d101e4ffc179827b04fa005c2c685bf0576200c30c8e92ab7b02cc15d52eb89be120279fc0a301a10bfe17f8f3f25d655246ae52eba5d635e6aa48d78a5d7331c6b3957325d61864ade52eb9ac61abc9754d67aa92359a975d5491ad9358e663845f2b7e08f446188712abe10fc220827b04fa552402380170b1a358c6b384c9092a137c4684cc7807a117cadf823d099e185c66382f30ffe2004462886b101e235c975846eab7f557c21f84410b7e171414180591ac5331e267803d2abe0954406886b08de1254aa48d6285e710f421f82f705e6331aaded5491a953cfe17f95491a7d0bfe79f82951c890bf630c845f047a10f421f84cf015a11bc43188030f4a0bfc17e8cc69e7f557c79f55bb893656e601e94b104a1522e0188499101a21ac48484d5099e522aadbc02f0b8a12640268441087621b443287c32aa31eac04295510bf9522e2e28499009a2014406880710de1f043d588d1010e02142fe821d01e219f4a455573887a110431780bf05753cfe21e843108823c9c79f8d311c8a3dbc22f803d093601342e295b71d3256e448484d5099e37247a780b52ae556e621f843b10da21943e1880f0f56021c45f85ff03020c541ce86ef077e3b6aadbc5c5009a08f430c8251100a2034403886f10061f043d588d109061abc35686ab010e17f42ff865d2a4e1e2c45488caab6b186440155b38fbe056aad8c61d097556be3d2880504a556b62c684c8a80f501c42155ab8b1e0c4aad4c13f0d4a144aa4ac5a9292a22fa991d32304a1569e2b080fb03e5569643887a8ab47137cad0c10f25cd56563d9880caabf10fc22085df00ca0a0a9cbc43f08824e5aaa5c623268139ce00b80de9ccb110421d82e29cb7110421d8699025e0ba272bd30110da203c12a4e538d3a13fa6e9c0a5101a1f3406a4d459a8a374a727c4ed0c8911f62e2847c9c2b016c2484d459cca568440288331016237caa583151a8a385401c880d0fbe056c0ac955f1ce6396c10c954b062a565436386c508161e241d18e570892394c42c833f107e393ca8d8300ab43351470a823711f639caacfc1df085556763498650ab3704a404955978382565aaccc1330125396e6a28e152b3216d472d55999ce6351470a954b062a374c01c82551016237c40687df1cca) (ReplayFast.packedGroup 6 0xff4647826f04da20043d28611013a0aea64ec0090605325642f8904809f04dc70e8d8b009e0d3c6e78e2306420bcc21e843f088255c470c8bbb8792323464e826317752de6181883b100117ee419884e809f04dc70e8e271b9e013c6c58b7911ee391435383290bf52de63ef8e45087a10ec45981c1084d013e6c5843d08760c546e78e45027a00ec35385fb11ee1f7c0ad81c1009e10aa2fdc5b1087a10ec36387312b3d013e72286a70b6200ec09e831507f2117c6c58d2105e610c439886c72ae223bc47b88f91c3220cc3ef83010606056c0ac816307a2085402787b70fda0742027c239014e013c0054187887a10fc21d8c9d193e0ff45bc4137830e17ec09b8e449143004400f931e8eff13b42804137830e17ec6c581372ae2386209bc1870bf638e43528e651b16325418a8e271142373c21e843f0626004409b801f00760094122877f19563904aa585390a2a228c3f08d9c9957061c2fd8e390d4a39946c58c95062a389c4508dcf087a10fc1898011026e007c6f086c70e6210ec7978caa8eff38e43528de10d8a1bbc150845f05e608e43ba877f1c66187470185811be616fc2e38631279a38f2701c03b0fba36726f9c45f05e608e4434858125ca16fc2e384cf0b3e38f42db8e409bc300ec47b87df1b3b056c6a2c1c101c9228671c86a5062a117c2ca85871a8a38644508e411b3a37cc36388ef1132145429c93411c6618746f04dfd8f4a1f6a6f9c7311b65378617982391006171c71e8db78d26193a450c8a11b3b56dc6e74cb589da140a450cdcf0b2a38e43528315114223dc36387311969228635288a0996b10f421d873b1957567c7114c95887a10fc185830d002204dc00f8c95192f10f421d81df084d2286450886b0a2a4b9429c84cf268238ca64ace451c72389c6e7803b0d42388c19d8c97192a36cc7204c978e621b1c47b80e50fbe070497145fb887a10fc2fd9560992b00ec21e843b06761cec7978cab196a23dc1fe95b28bf73b5c73282f304720c541a183411db617ec7608de11d9e367475d845f0d4a04fcab88f2f1cf623bc47b86191132200c43585130b7e173497285171d8e133c24584ed1d9517ee76d834106860c5476b8e6505e608e42fd8da71e2a3b8cab884650d4a3cbc74088ef0c32200c2e3933d1e3517ee18a82f30472117c2fd8dfd1b0a379c35295710e76375c363861911de200c99e85c71c0517ee22f876d0c661dd43a78315087e1dec01d85fb1b6e1a9409f8c972ae24cf43878e931df21cec7978c9511de322c6f9838b1869325e09f86a503f6080c6d081e11e5e23bc44c85150a72155a64ac43f088210ec64b9585192936de7aa933d1b6d17ee3b686330eea1d3c18a82f304721dec2f185c7051a1bd438785fb0d4a564c77845fb88be1b1447788f711e2200c43587ab25ca18d42fd4edb86820c54732844108763c9c7078dc91db656ec99e8f691dfe56446bf4eff83124ec276bced71b92396c7b74ed79cca10f43b6877b08763d7c9de8e071b863d6401d813f0d4a56f476b83352b8e0d0c77f933d0e1e4ba47b155c7887a10fc186858704bd4ef672d93bd1b3a56f61a09562aab74ab413953bd887a10ec9de83430e9a10a29dec1fb040636840f0837d087a1db43bd843b2ab636f438786f527694ec624d8b32a5d31bd49d886c527c2056a7afcda727fa3c82732c1871cca16942d88f1b1c4e4cf46d34e65830e3c9c2d38e451b924cf47b44187830e16d46b6c5b31e4d061e0c38e649a57004400f80e09a33005c0704cc58022007c06f46a3a6024be431f4689923e55349814187830e04bc6c2418785e61a24142810f1a5600f41988253101a202c3ef87c111be020468c818705e600f408782850662094c40687c1010257420c3c43d087e10ec0938d6d027e1a9497181590d8a1b1c0c3839107461a8c2028cc49a371d3432946a385de10f421f843b07220e8c66281a703a21fb442383d72a6a1a8c3634d1985e600f4142833104a6203440588df0fbe10fc21d8db7027e05640c08dc90d4a4ef436246899a5600f43448d19025e346c6db8d851b920cf448182529b2310fc21d81a10e1a0f0a68cc2f3050e34646c281271a713466179803d0472346468d8db71b920cf448188fa9a330bcc14395d1067a0bcc143803d04aa049c68c89031ad934ae34482f31e3634ac6d38f151bda00e47af8d911e4e56f44818253050e4ba2481c6a5027e1194179823908622014406880b11321f7c46f85130a2a4b8c0ac86c50d8e1b3c0b28715035208543c186fd25aa240c025885303e61e940548542ab7b043c01c8da705e60a14129880d0f820204974c1271ab90206025818901013d7e19e8f269e9f1864321840527013cbe35292e89be70bcc11c843d087e10ec6138c3704de0a8c4014db38b0e16543294d45887a1104ade4d338d3a181245fc6f50d891a26ae386891b0a00f422f82f30b8e0a2421f843b1a6634e4025849b1232218c4368865255a1f0c40787ab04ea021c45f938b070a060418a86ef077e3782699ce0f1bfa10f421f86a51b5a0c546a2830b003200fc0948d329b5b00fc01e82f3051222fc406880b10d6237c23886c5092a1bd46f98de10252016c699c1a101251a26ae3803d08be0bcc2e38289047210f421f95cf117e2014406880b0fbe21ac46f8f4f25ca246423884951a66)))) (q (q (ReplayFast.packedGroup 6 0x113c974c3db084d4b6e01e954526014ad60ac8fa7a7c21b1a7b7d57f1c7d3da62b1856726b213142638ebb1b8218442c680171ece4d9479b84610b5a3b2c97d891a9ec703eca4b4f5f84363a9c2b84f5980763812778c44f068a10ba76dd37b02a93b1e7638ecf1db615946324edb9db63d2c34c8ef09eab1a949c94ef19ece134c0978dc09db73b2c78f4ecf8ace1402765c5630ace4d6475d8dc109aa3d9a763c56709fd215e42b84329d4f50943434857a862216a39ec8570e79365643687c31d9e34fa692c3610775240e6e08ea70b4e36544818d251b1200ec238886d101e37346d2833b04a63d5274cc13f1b7534967638dc112063a9c2d38d251b3e11c443287ab1db63a62692c315120636546d28ea70b4e3494ae18d8e9207365475385a71de2367c7658da51a4a363c01e89029a4b0c541a08d891b9a366c01d86a7027a11c4431886d10d220cc3f08d249d973b2c69b82951eab510c6c74ecba972363c01e94b91b1e36546d28ea70b4e240e6c4833708e221b440789029b2b3a9c2d38ec71d963bc46cf8f051b1e0a2414a8d951a6e113c0d08f5507760f141b086ef1b36373419386a727d13d5618a833f1b1237346cd813d0d4e11c49f488630dde20cc1e1835306013c162dd8ef9868a0962778c293052e363c69b8ed780824e7a765cec71d4e169c765886d10ca203c3d58e991db6367c7788315068a3b5a778cd891b9a510c6c7833d04a53b6e37a8dcc9daf094c6c74ecf90ca1eac43687c310c621bc2e28d39009a17f4a5780849d9711c4763c03b1b113aee2b185671d57188c2624ea78aca159c24d84951a6e36c474ec05b09193a662d385650ace55a46d893db1b2a171c2ff849b091a016c69b4e938d9e05943c783a3086621643f288a711fe064429084990df939ee39681bd07e939963c4871528f1396e30b86a38b5a1a8a722c6f9277e15c2720c065288138f620d93a49c731e6498d4e33827a1a9c19481591c474da41814e1da98a17f270cc05304e5380e386860a9baf1a643284dcf9b9e0c9c1948f909b9f3e4c19e8fa69b93165415c4dc3a5b64ffa6dec33b03964b8a6d6c6250c9d368634c864e9b3b188c2644d99856e16349a54d858c5e132a6b6c61709a620d40a295a30c7d051605284d301a10286232814501421e926a7c19f0332084241ac0a50c2e20d269cc5c5093201342404d3186763cbc0e588f70fbe4b8a690c361050132ae391874e994b171ca774c8d8b8a12642ff4bbb826a08423d4c8130f5120d626984ba8ff7228c2b6c7e102b110c626a846e877f1baca8a426f8b0a160c276848f034b005c2644187814a185c26992b5097503ce01a802f1f05013e0278137106a06942da803d069e34846a780f31d6e0954406880b0fbe237c74f8ddb030e3aac97186a50ff5061e21e8c1081e716d401e845f05e610f4218844108760efc7078f051a6204f412a8805101a203c3ef815b038207240e2818706ae09bc6528c8d195603cc3fc8ca9118215b2137c1c1030e0f241378e98877f0bcc21e843f08820efc6f395711776375a1dfc6a70b6a00f4179843f087604f469c8255100a203440588330fbe237c18081590d8a0d540c086ef077e3aea69cc13d0d4e16d401e8d3904a9353e69085b5007a36646c28da11b9204f412a86a71a732014406880b10661f7c692c8df192f0c0c45987fb880a1b1a0d2c835009e04dc0d287fb069a325a68fc5b5120700f412a41a5809e20d409b81a50ff736646c28dc9064a0fe42da803d05e61fec6e1890304a91fee3538325027a0bcc220843b1c060a247378dbc834b013c41a81371cb606922e5cc950df10696ab8837d0b6a00f422f82f3047210c469081a51bb6347c6eb8e071c1e186435382551a722014405880311be172c2e486c70d8a1ccc39b82ff918e23f437e41a59a4255c41be83f90b6a00f422f82f3047210c417f813d1a4a3a646988255100a20343ef886b02b6056498081c1030208546d6804b03061e9405380ab0ff60692692c13d0b6a00f46e749038d4e04f422f8239100a203440588330fbe21ac46f88b326021b1c31b88030b8e36746a742ff9a4216d401e82f30472349475b82ff11f6240c7554d219a42376c19e8eb6906b013c09b8da71bda20d46b68f27007204dc751813d064a373e12a86a71b9d20d675182f31bda38641aa8ec1027a0c9401c8ee31c3a09542ba85770b5e3c84ae68e81079255041818263106a20841534e1d9d4637b409e8325007220343ef8159030210fc21d834f0775386617984410876386414395911ab9386601c8325027a3c9c2d986a704a60c0441988049b230bcc1428289050e3b0478d8d911ab9380e01c85b31b9e094a6f9c2192969378609780e29b9f10f421d880d10161f7c46f815b2b2e1b1a6a7c6a706020c0c36386c506aa0d64a4087370dfa23fc42542ff9bb63adc19e85b5007a117c179876d0ef6178c1448253101a21ac2388919092a353c753803f0252016c04981a1069a0bfc74e4dad9afe57449bb4d9d8d4e04f4402880d101620cc3ef88df06020c0c45981590d8e1b141aa835907a208543c181d10dfa362e47f87f09a7316d401e82f3051251ac2da845f123236b469c4d21864e0c947074cab8b6a00f422f823904c609b4ad742fbab4e232a15dc4cf0c2e190a137c2f3047210f4220843b05f6) (q (ReplayFast.packedGroup 6 0x4d646fd93fd1c1637c468084cf19e5520607c8d88a8f308ec2d195b4a8ef0d1444353d5825e026a6ecc1470d5e2de207cc0f91d7603e459d80a91c16168c78f8dd9047618647008e131be211949ea5441a98a4e2aa0cc3c70f4d4f56352940512354da635286c495ef012c57b4d019a0212546fb531590da1f3c79f530d828e0c0a7b7d301299a03527b6c21728313da62f388029ecf126c4844519838214627acc5c700960a3c1394f578b524c527a5c5a904a13cde79e93db1ce13bee24d93d49cb71d342ab4d2f8c4a0ae268ec5c70b8a33fe70b93db1c6133be11387950e3310cc99f94028a0b533423740f99bf6141407c461b889e0bb2282cdf1006e02a42d384d1092a11bc43287ab10d2237c43687cf014a3c7c2b185671c263804352861b0bf21afc33d87310a0a155c08781c1019d186e6f880370b4e134424a846f10c621bc05284631e3e158c37786f51bc612c469e804d1a72120c6778a5d0a1912c62b281a10a6d03e66f880a91bee34046fd84d1006e169c2b3856527b6375478f930110ca1eac07c87310c36382c2588e9d1a7a012c697461b90ce235c2d382ba81f303e42b181fd040a030c0f0855689630a241478dd11dae34f207ccdfb09a200dc05485a7260221943d58863258621ac6fb8d011e6e159c2b293db1baa08e405284631e3e34742ac84b10ffe12ec38c8cff1c16186c2ff85fd0f16197407c4cff9bf63cdc2b385651bee4f6c6ea823901523c7c26880370b4e4c0443584630ffe1c6467f8d018aca159c24d848d00b634f267fc5670aca37dc9ed8dd504723c7c26880370b4e4c0443584630ffe218c96180a50976396c2b385651bee4f6c6ea8f1f1a3a156433e867f01f20a34144828f1bc6374469e8345261a096207cc8650f56218c95685ff0d9a232c44a84eb01f203ec139461b851a0a2477d44b189a200dc05485a7260221b43e78f37014a158c30b861b0962155c1fc85670382033c67f8d01044a504a79bc0a90ace15946fb93db1baa3c7c68e85591d3a34f46f884d11c261694025828f0056029424d846f10c6219495692c30f5609d413984bd097217fc2fe86d101f6197c30d86f328ee13aa78fc5650ace171c2e28dd527b637da77dcde31e0a374244bc89709d11436286847b0f493b562d3849b052a17fa765c0f129e93b1e03c80ce9d6315942b385c70b8a381672f93db1e19370602c80969aef15942b38e7727b63d0a697c56725a656842fe4b4387924e0247cd57b299a11ca28dc0530b9a1202256c6a51f4e4b8a054cf1f01523b2c7a584d11b822d0c7b38f6d0b62146c0c085651c0a3dbc7ab86a5095a4ec436244ad9c0a3c7c0548ecb1e963ac46bb8f57027e3db435280310b62117c47788f711f22264435851508e212b424b8d2e9d633c7c0548ecb1e96159c2688dc10252140271fc567025e1402054c0a91e3d2b7644f87ae81533d640544a6d8e1e14da054cf6d0b62146c980886911be29b47ab86a51c0a04fc56e86bf0d8a0cf419a8151067638fc76a8efb01521cdc7828f6681534c0443188990a2621b422f80a89a5f51e479b40a99df61c54398851b02ca1f3c69785590ac6155c0ef8dc11d6202a40d780d49d63159c67f8cf108ee3cdc9b49479014a3d2a054c2210ae222e445a87e511561edc0c88543015204440674e9584422d063c68b2b8ae24efc37e4add8aca146c0c093b094db3d5c7b685b12602218c44c86a50a2a04fc7024a6782ca08843c395388a3738145958f4b0a3602b474a80a51b8202740048003288221b43f08159062a3db4194833b067a3ac477d8e3f07b6097c29ec5850571146ea20886d0fc23c7c702803b1d8e2cac7a58b410c2e133c43192c3097a3d5c28681550a7a12ec2318add1a5e3db429a8f691aee51e479b851b08ee0134271800b14ce29b43c692dea8f315942b393db091a39b40238239001551065a08f1f16563d2c2678f5908e550c602587a49d3b15942b38e9c8f631ec44344b419ece2d046e08f6d1c0a3dbc78f85b10aca159c7ab813f0a0204a46bb8b332862125c3988f3709163ce62c18f389edf0c5419e8f6e96832d047b353e189a24c025a0cf6d1c0a2d040198f57027e3c7c972886d0fc2056418a833d288638fa7b4cadd03423d5c76a813f066a05625a0cb2b1e96134478f4b2b96563d5a2b6c56d10d92cae2b1856716564d646e04b2b9656381259fc3c708592cee2b18567017e18bc2664b2b96563aec7b34b2b96563c7c019813f08ca3b6c48d4b2b83822cac7b48f1e9657158c28cc7310aad138628d851909c613849c14add95ba1cc42b1855703822cac7028f1f1eae3db401d92e5027e3b6a595c56315ba1cc42ab81c10aca381478f8f571eda00ec76585b1027e1a940aa8f4b0fbe134447b8dc103be3bec29b833b2b192b765a08f6715ba2d0c78f4add96821dcc3b58b3f0e9e2cf459f855515ba086c2b18b3b03522d047b383f91eda15ac7028f1f116a22dc01d93e108e6211c9a8832910c607447589335257e2cacabb83db1d292d0e76584cf1e9503d607a80f90f492d062b185671d763d2ca208b431682129459f54419c0a1d347b68efb06763db4a18cf1f1eae00ec2d8813f0d4a4ad29f0cf6d1e3e00ec972886d0fc2056409f8f56a77b113c1ed8428a7631bbc29b53698aca158c2b3848b091a163400b84cca637) (ReplayFast.packedGroup 6 0xffc5d1507fa0fe133c83d5045a08a45442699042a08b13542679044abbb134484155db81660382aeccc6f18760ffc6234dfd9bfa056aaebc7cd01994a2693d928909a24282ae8c0310936525e0258f59292e0212ae7c22b03c157362779348ab8f00ec353935cab870594a3655c1857a3d62addc05b091d56de353813d0605387670e846eab6b04f473855b3976e2d2c2058ba4ab5f005c15b55878b0e160c1b08d2100320c4a982c45f260937662328dd89b8700d46e153c388c64f0aac1c3352b05552619a9586a9430884a505467843a519a97ec5ad25f922fe2d288bea7c300ec9f0408185160202797c33b1e5d34c62d58d30a91716b4a4554a7843a529a2b7c4030add4b86aa492e0aa8b173caa2546b829651aaad3c21b0ae117b62d485ecab4700d412855a1806e4f82733c5a71ccd38e621e8e389b7b00cc6de42bb8b5a0aeaacfc4392b4d54161189504a93703eca4d54618362518212ec23f04b9566e2da959a994b0a3c65240f3807a03caa9ac4052a69511610c9444923b1cac48e491b88be246a48cc45f1231241e11d890691f708dc47d48618f2a21829cac041256d39b63cd939494bb2974736559b807a11ba7b3c5a71ecd395e2da8e56ab2f028cac9c619055117462e785d10f015646368835cab1b007c008812d03b6037aac2c07f071a544aab0c5910b121812aa7c0630919551630f85b70b3d55062eb848e80bf017c108553d845603fc10855158b8e09ca869d0d3064e0c9488450d3a1a60cf490254b5a96a484419e90d8a96b0c9c1929114a95f126c24b9198a8d7081410193ed8d620c424b4c567020608424b3c96712d2167a5bfc3fb07fa2dfa9f4c6710b3d4ef6078865d09d54ec605e85470995395e01e8e56a64302cc15c531b845a116a96cc21b039d3cde3c695109e3f217c99c4eff88c221bc40184a71a713bae7a98b3b1d3539c635383009c3f0cf41948e1e9ccf12549fa4e639132144a730c13f027a3ab272cc331173d395645288fc9c2f00fc70b4e4d889e394270bc0592b35352601f8059264129762f180f914da397c24a85e31a92169c238886911be21b43f08e671cee29747388e4d067a0cd419d8e171caa3c1472c4e4d8d4a158c9718d778a321b1a52ece6714da397c24a85e31a92169c23888631cee1a946bb8e6308c217a4267861714ba200a702c3db085935de53684610bd22cec75d8e4d28f239c26a4c03b007a340470b4d2390ee203268ec02d2b8129b653685a51aed29b678f8e051a5a35242f18eeb19fe34046918d1d14da3bfc6bb4dc1830214da68ec5651c0a34b46a4849b0bc63bac67f8d01005a35dc68e931b030237049d893e89b833bac67f8d2d1a92178c680931b031252bc1a08e611a3a159c2b293db1c0a117c48c88630bd20cec6e08f051e6e51e496c8e4d0aaa4ef298dcd1d1c0a117c6968d49123221b43f0849b0bc63bac67f8d011a4600b45998155062a0cd419d81c1295e370496c8f051e6d4b662b385651cc24f6c702845f1a5a352448c88630bd251e498d8e4c9cc3381422f8d2d1a922464431849b0bc63bac67f8d011a4608fc2f48e611aee3c7c3528eff14da4b645998315066a0ceca578dc106c23c1412e8f3728f20b3474452d99cc234b46a4849b0bc63bac67f8d01005a06040c494af06820d841e083bb0dde4fa419d844f1b813bfe22f891910c62264419849b06523bfc599818327d934962278d2499ff15942b38cfe9e6f15942b38f369dd7178c77580f89c0b15942b38e049dd7348c77592d8a7db1abc18085132a521b649f652d99a5a352414a802f0b52094c40588df0aca4b640c085370dde35dc68e86c49dd70cf46bb4eb1805e3d5a728c361077937062b28567296934b60998ece9a4704fc78f4d1d8d4a3c7a5dcc04104b51bce1b0830f003234822f4c5e301f217142e38d770de617a418a85bf067a0ca468e8a6d177200344434bb9a6ca34847304a6d8aca159c72846f38b8a171ca578d770bd2178c19983352a2917a62f48eb08bdb0a5412945e98b8a171c6bb85ed007617142e38a6d0b7e15942b385e91a3a1bcc24d848b1a9239840d0873580823702379c5ed007617a468e85c50b8e29b42e185c10ae615ec2df85650ace4fa437985eb0e6a122c7304735807611c443488df0d8e4fa41be8d230aca15642b393db0e6a232441f8bc51d520d6c1a0836117712f1601d847110c620cc09e83012a362cca39ac5670aca4f6c2b187150e6a2f141a28eea9a4715942b38d2d27b6348a2f4c5730af617a22f6c5e301f117a62f493e908e217aca3545e98ae615ec2f485ed2a9d54566808d1ca96b3bac9ed8e589ca33aa49ed8e509e3f15942b38e6727b63cca536c76b0ef2178c3878a6d0aca2ca429b4a6d8ed615943bc85e314da171474e8f331e3e52d409f85c7295e06040ac87df11ee35dc2b9857b117d52d601d8eb09a9315942b38d6527b63522a57c5650ace3b249ed8e54a92f4ab43dd4d1d8aca159c68e54818d320b9a705c0b3056d37ee3e188789b13012ca9e4903920636aa07cc0f91c7e3622680d4811a024ff47054d01815237c468085672902158c70993591bf6133c30b863308c652bca4b80a90b4a3c7c02187730ed652d4a3b8deb0e9e1cec53d54b58ffe21ac23554af8d4a3802a4bc0a929021dac3bc870f1c26378c37a85630ace))) (q (ReplayFast.packedGroup 6 0x58c49d246858f261a12b86c3fd15fd2e0e56f966b17055c2e56d821f04322b7ab84c1ff040e03049525707ab2207a41eb5705844a03249a9570380a609d2b80c6392a854a7e94f947ea433485490e84cf243121064168840adff20fcb354449872e1122b7ec2270ae1224e4498570adf704542b856f98f1a1b3c59556f79ff6125c91556d3860a5b4c1f956f58da20e2cb0f564b80a6592ab79c03f012557c61128b4089131e3caf840678912019a991d323010d5bc6051861927252e162018b84a61b1a9c98656ef892a4e5ab4fc0352d3d21f691e907509aa489a24fc87d093d5bb62689100ad0f157cb434ce98f1a1e3c674561f8f1e587a07fc0ff00cd4c9e0179326ac431e3cb1056eb873a5aba66bc6cf0da2335a56dc2270436088456d56e9a9163ac2b73c01f06215b962eb848aadc70c848f351e1a43e437c19491e0adc31ddc29656df966208545c556dd816202bc108565d82960f7418545218d9e11dcb2e85208c5318a415b56db81760842b6cd4252cc15b5e0b596ccadab0c1471e96d383fe0ddab68c7830ae14a7e94f9542ad9f057c1bd40d78ab6035cad356cd83524b7ab2dc6290569026e021809aa92f0884b4188b911fe1e340b1965b292e543ab65c54f037d5b264f089dd0b3d5b1ea518ba2ad8b0bc457f56c387f62e8ab60c4770ae2224ca2d44498432101c22456bf872e593233cc58f0b2a19e26b3c1630da2359ab5ec395184117ee2fd840ead77119c1df89eead730ddc1ba8179269558c60dd82b6ac5b1e1c0a896308fdf58b43f75501ad720dea2e5c3a32a021af42e556af8f06086cb574dd9847a3762b5cc1ff07ed5ade3e08838ad6b187c32656b3a77e1beab58c7710ed257743a756af881a5abab18c2150ae222e445b87e526a258c40c656af8d7a4e342b856adaa6a10140d394d6abbb187c32753e98ce64fa29fbcb73081632220c5d3f70315495e92b95dd24955aae2068b64ad5305acaf555ed82c608841c195ecad4f119c4f783bf13a1525ea4b80d2ad4b254c4aa859e94072804501859e93ef27d44fb859ead47075407256a18716034a38dc71b036215028acd159092e454ab4fc5af04a11bfe2f885f717651bee37f87530df55a7636786fcad371e1c2b45699871e034ab4bc21b153957be368878d2bdd4e3645c88b711fe23d437c875b27195a5605b82b6911f5184447949aa5b3069c96c558582c65612b49c22102c64fe2a3ac0fb02d651d2a5fd4bf2a854eb61d193aca8eb11dc36c9474ad230efc29b568fa95e464ab46c1630f0e51b2b45d68b07460e5c57d568b96020e74609568988162dc2b43c7172ce9359e6b386f8ad0b1f5c42656838f1a15c2b40c0c916cd59fe00f801902194fe69fc856aacfb0c14977567b82fa0deab3cc151081a539c45c88b70fca4d440c581e925b159de2108192ac47434c85684991b9d54e603c950ea92f525ca9c53cba79615c2a5ac3af0e1d44e6110821d1551434ea5a90d32272458a6fdc04d2ada37ec0424dcf9b9e588a340c5f10d0144e6194833d227159d621b86d929ba54a2a3ad47509d559ce2058860ace3058ca36566f860a38f2b36c1ff06f559ae0b19590acd31e34b31566788ee59963678520acc70884b2d56618f2215a2869d4b5215d42b686990acabbf17c4aef565f907e0d7ab2ec1ed09d5596ea03951aa29f126c24c914eacb300f498056578da20e4437e55df8f22577c2b856558f2a51b2b29d23720ee41b42679070aca31ccc463564fa04a406c2698f8aac9b101c430564b8b9a1212b24c4cf08e5591e09f8512ac8b0cf49715643805e3ac424c804d264959060be8378ac7f00f4129555baab6201293ed02524ee125c93e4e699cd2202208ac7d5022938662e68e18a59f4b3ca94563d907a0d7ab1dd285213a134493b56178296585ab1cc0351e7e55d412856378e1a16f2b1ac70d0c19373e1238dcf1f420c947f65633807209420c9c7710ed21d3a0c7c19303c6063ab18c1e9039d58be19e8e56ac5b20fcac8456f8f0e15baa62d38b298a11aaa2fc52d0a6d44de3c79136a2bf0184140515ba47a3fe424d9228a2ab18341dc8098a26f087ca2f50ada2b642b41949136a093455482484d122bd58ae1a2932eac5306f41fb562780ca4d2ab12c7bd01155806030960080eb171c7ac80750bf9588e6e78fb6ac43087cb0fc4492c3b325437e561b8d7a544280cd019204e1254809561980c6149c248561787ba0c42b0ac2212c2953260b194c8ac2b1b440b1878d0ae222e43f2883f11fe5852a4bc02d292d5856ac8818d06521be2b09c7830d7a1be2b08c6d102c64e0ab07c78d2c1b08842b84e73801a39cab05c395174958261ce8b9eac0f05445a55605899e2422b01d2f908e5207e40f8272ac030d9c14055ff8162074c07255fd907e54a29b1c00f26c557ee02692d290fb21f42b846818f161a02afcc8fd120a20f442f835f03c61122afbc3e105714eb610f93acabeb0e441d28ba0abe7308c31c8c16abe3089c59555ef84362caaaf6c1512a7157ae23b8520abd3427c81c832920cd50260ef80e2a67f126424d926a90c3500c99f8860a75b1e54a0440d78e364eb2069c6d10df9000e06b800301a5579601895e4abcf5014972539980b64e62af2c0852bc71ef448446818da21a0437e95e191fe2392aefc8bb11ce1a028a8cba5176e) (q (ReplayFast.packedGroup 6 0x55aa09cc13b027204f43f757858082016404a5783887e1b843c04d85817e3612301c0652f09180630186010b3d4a4e36f870ea3874a4c1415159af060cf419390d0a29f470c8e384991fa13ece7d9914f22b12a8e551807b15cd2b1658c807915895e162ef848ea6d74dac12a4fb39f663eb424a8fae952701fc03e8a92a9d70f8ca755783a1560ca489a57818b1a1614305577f976e2ed435e8b9eaefb1ac418654d7834e535ca3f577b868a4b3259ac5d505012b3659a8acd00f22f9a9a0d3410e5618bc1fa541d81f6507238cc7930e315de636e86db0b3d52f621981ed10b21f94a7654a784460e24a5e94a6aeef1e7c1da976eaeeb1e749ee86db0e1d54de1119536aee70edc30657718762513a96bc14525ae20d2a9bd537023559960b29664aedf107c98d5427a84e4d0aa76c21d29d95db63cd83b50e1d1bde3c5952b117222ec47f88e70dee5dae3af868681170e8c99c40898042132a000c08b00020222bb4c5b111661a9c7d348f989aa23e2bb3c65f01de506abb2cc450742317abb1c5db0f015bde2c192a8a4675bdc91957618be22f22bafc24105b15d769c782d8a90f521c1bd57158f165c52ab5c665293255ac16548dd8ac210e433288dd05955d6e0b881a2aeb317c437e49dd93ba27840134e2d8b0638b2babc05b01295876b0e8432aeab18ac26257538bee2482326c6210c995d4620f83b326355c5e3c59716ae9f1e3c38cc2270e315d363018601269955ae44a882e92271e4c489844682bb16d409f956a82af05740028156a2ab4554176574b8ba61822ba4c5b70b1a18843848606ae8f56541264f5f8f223d7aba2c13f027a47eab8fc5f50d050236117808d03c1020601680809e5f16ac7974d31806634c2b35c7232e3d33a63c58ce8ac830e44b35545b8cca516a2f6c02f0bd9589e3759640ab9b177cb1353298c4e573220ec41d2651365624c8d9489c3158427048978ac2225a77fc5c51dfd1436230850c96f308f45bc4e458f063912a52c44129495d0e83a906f092a41b2ba0c6770cda0b92b99c39f188d5c96b929372ae3b184415c4f799ef25c741c783a119915c76669838719c555062799540adff1d341a85315a62a11ba0c5c22103155ac601f942eacef311cb8e8b68ab230f2471954ab81760f9c0a581bea7f3004c00d8096a7cf016caa05325832a084293fc79517c51fa60c887e9088913de2eb84f72b7544be02c972c8d0304cc34050b7a25e072c85590b7051243fa897d05120860a248464fc78b6200ec9f386c88d031a3c3404fb58f2252aa2ecc5d904f93de65ec8bed07162f32342c6852cc1173e2e78cd18b7218225fec6170c3246d2340c6812cee49fa5f5cc4519de316a5e9cbd919de2fa25ccc5a9093201349924b979f160a347bc4b91974a2ed41c58ba097072e9457283a317692d465a89025051a3f1a5a8c2970516468a5a2cba117622b94a878bb496732f6c6778bf0966f2cdc8d19161050e409259bcb371f6a0a247e34b37852a5cca57acfef22f20a3c90d4ae38be65092570c22127f12b7e342943c95b33dfc24d906c8d031a04b9e927e95ab089c10d8b508d0304bc1be874d24fe0b6c73683b5074e334431986570eee1554b5884ff0b760d3c27982ef28be057c59b8ad515be1a0456c8b45042a2e5a56cc5f50d062ce447293bb107e2e0c5cc4681843608845718ae10d022b6256fcaf515be2d146888b97169301fc2fb93ba95bf17d434188e50fca2ce40c893bb15bd2ce603f8b0c95eb5c4c2b588b90fca20fc57a8b2780fe064257acb492b222c9a56ad12f15ea086c1108ad495eb5c4c2b58bfd17a65bfc57a4b3797d62cdc59c9713284a086c2f98b90a4ff0b9433b84fe9f0b3e1424a8f8a9d27126c24b927e91db087c749468591da1a12ad8c0ad2b6158c6b188c4eae7f411c1439052ae7b08cc21093a2a727014c9c9573b9ef20a247c55739a08e0a3c81f5737a54a4f1ab9acd1f296316d401e94b0a2bb16c48b15123a2ba0a3c8915733a24e0a3c8b0573187420e3c613572f9a3e51a4acd572986a20d841a75125a24a5ca47d98fa3051a3ea2b94d72905260a147e25729ae523fda892d72f052e0a2c1489124ae5f5cbc88d828f22815cbe14a828722fd5cb62ec934aae57176416a934aae530a247de57278b8e0a24a4a570f80624d72ae8c28f2ba1545e1439726a8e31a9c3635407ae1e31427dccfd705123ee28b5c6a50d8d33f667e90051f560a247df4cfd99fa452c147911c99fb0a1c14a918899a3173c667c5b70c11326e1e1833f2cf52e3e5ec886117d12ce65c78b3919fa334410d878d280d2cde59b8c9b199e33ec67c82630f16545a5f5cbed17d62fa4577878d28e144be5e88bf90d022fda88cd12f051e0a5488c512fa25e0a1c8b5572780964c96017932504a5589648480312c495c8601d935ca93f1864051949f01a15c2eb908c4495b75c2c56d57258f223a9ab91c8271ec55c865b383fd18715c7e20d83f49acf0e446b356df8f2251c6110947095b72b6cb6f571d87fa30eab8dc6cf2c3d5c3eb878b72ae33004c01080e4ae2f4dcc2f88ea6ae2b17c434356618f2610caaa3c5b52a8d5096b309093a84a1a0a420c49721250b1e1af8841058d5c4e3c89470adff5bfc45c5407a80e59aab18d63116e15c463b487770e1d5c3e1fe8c40ac630ff461f53a5a78a) (ReplayFast.packedGroup 6 0x132434f84df09e2142408781350266084494a8fe10932013469c887710f2208c3e196132f1209ec14b836723c544d6ac084d509a647e4ad791f704c2572441192bf100a21dc7f081332f0a44d44e493fe90ef21dc2e284610b46135426991f90056013469c956d09be1fbc32291a90476028c5ea91fb0a1e1ecaae4c26109a613548fc9613289a3f84ae496432b7e46a2b21c4d509a647e4ad791f72b0234e443885c508c2168c11d8619118647ec3529200ab93134c26a91f909be1fbc32295c8ac27135415e82cd2b93565c8d4558189aa134c8fc91fd21a256048b985d50d3a18242c285b9240244d447d8805257e2264ae484cb0a725d142bc91faab93134c26a91f9002e02fc9a591a9057a565aadec62b0a8a132aad7c4ed0c05560626a84d323f2560427895bd024a140aac0c4d523fa134c8fc95af09de56048d48d850a8a1a740278ea525821832adfc0bf0c5e0adaac0c4d523fa1a7426a91fd21a200ccac091f72b5e028c26991f909de098415082d92e8a014c23082390f4a1eecbdc8fe12c6a14248f1810f010156f626a869d23f956be26a8e5323f9560626a91fd09a647e42768e52aaeb1514baa55738d3a1832ab8c5d5255d123e006800f2b5a123aab1c5ab0d4a57248b55559802e003c97654e989da123aa1fc69d0a1150ee1938339067a433aa1bd437064a0cdc8fa5437a1ee0c7c86e54238dc25dc2978d43b022d4b4e36797589d67058c7599640a5670ff4a1f515d8c864acc9c0512f834e10140e850938f3e5eba738c2952c8509c641982390d4e04f440187a504e239c26a2cd4511651b8e2b286e29e4f1ac4189464b8b0e192a0f2c6a5027e560208ec2d32695045e08b81e502393c863c5885910b623fc473976b0df93c6e21b81630ff13c560ff83f29be71e240d48df29e1f12942a148ad81e2508c9de45438ae222b42a14f098f1a5b5a771c28b051e1bf2760c7852e013a8e2d3849b25a53a1e13e827b0b1a56ba740d093280139be20196129c4f0acc05b96da9bdb53a41af4da787424ce26c8c3a72c4d357632f8b818f223a9ca0049638f06098cba9496192c625840134b4f8be60a72180c1470601273e3bb912f06f12726123915924020c9488149c38b6a16a491347a98b5a169c2d8928c8edb169c8ae40cd806a0954aba80cc8c0b164c2c5860685f3165c2c4864a84db16342c2860484d3090cbaf42658dc20dda126d4a903c104de3d48272809f1db4713843f169e09340279573006a37b41328ea31e4e0cf409b8c0e84cb0bcc21f832504ca303c11c82f905e2098c13689c92e8d099621f844117fe0bc4600404f8eda013a126c76d009e0c543b68e27088210ec01a824d27fe09547908e6f1d0d09361268ea304ca04f46f64265900a1db471380352ae610fc13489cf0882300417982390f4a09945d04269849a3a8c5a7876d1c4e0bcc22082f91bda013c79380392ae623ec40282691386098c4cc426985e608e422087a504da09a45ce424d9bda10fc18a813717421db46c88e26826f1db47138d911e2a11943b68e2705e604dc01a9573027e08e4220824d100a1e941368b9c969f2d3c179843d0882300c1318ba2969f10f421f8c248edb50dc75182f30eda3b041aa843f2ac62e823b6c44108760b8c09794371d4637b46ae8f27068a3b8caac87750eda07ec1018da703c2072c5a783c91d025624790874f0e763c3c6374b4f85e610f421f8b4f04c62e026aec43f08760eec1de81810dde0bcc220843b05c60b949668259265e221c12b8f1b0b0616846ae95bf001a13f414792f1091e3c22a1bd4372b7a3b02aacc441087655c4aac8d5caae30bcc220843b05ca1a7478d828f1739558e179828b051a35749ca8f1aa86f0bcc09b8f152ae63c9c6f68465027e00cc19a94371aba3b5c79095712ac60d0c77154378472012c0c49436af9313b49cc57c78066072c06a57c58b5e4c5cb4f55719e2a3c9c6988dec9e1f10f49c795711e1e134c6d357c38b8e17f254cc21f04462a62b1ec171087e1e04a27837b07520faca354b2b8cca51d20f1c78d0bee0e3c13180d3165623f40f1963caf83186432157bfa93a55eabdec23b01461e929c9c23927255ece2b285672f655eeea678908af7304cc173570781664bd26dbc5b70c4a36da40fd5a127ca45aa2bcc6a50a2915d616e85028ae7028c2bc85750ae6207c154457984a2556c4028579257e0aa2a49c5a9052a3ac4a498c8caab7556c1285613870a0bc436887172e0e23f4b095707907a211cb8357b78436023abdac0ef0ff95e961da97a4af67174c2455793807e5e4abd8c1bd0e5a0fcabd7c3b90462116abd6c5d31c295eae46a92fe811302242cf57a9840e14b2bd3c2010a99515e0de9456af4b108422d47258e4a1ca42cf54178b62505abd1c80f2d3d5e8616695ccaf3f00dc25c887f08dd5e763458780af3715842ae80ad0c3a12fa45fc335117d5e6605a92f4aabf0a4caaf5797816a0382982c47d10de4c1225cc5610aba12e2bcac2bd05cd505e23894170a231a942ae855f0a215e4e05a8026af2315742af86a508e6505c288578f8ac2157430b84b688fb15842af847c8973029425c578d90de55b20d5d33d1b9502ae95f80ab055606ac3d243018d5e0c02bc5c61709795e260158084af0f171c02588631df64ab4a77556b8e7616ac31e47ef81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1014897975f0c664a5a0f7c405279d07a64519564835f086c2b888c10ab6271421c80ef25be3c6c0b296a682c3282409d8025003a008c00a897312c21e1c10d8571116e4d440e0846902c224b4bb5895b031b515c2ab4161843605844b2975909fa255c4af89710cbe18e4aef41618f0e086c2b888b711ea4d4445a88ab111a11a4c00896b28ae256c202912f2ebe3b04269897129320b7c4ab413b92aa5f2c09d87e51172583a09dca0908ce5a4409d83a50722269209dc2210f0e156c22e84670ae222e445a88ff027622acadc8191130a249c0af81e903de05940b08551148228f4521852d0e2a22c4a0a86cb118e12ac35486f90dfa170428986bb2a7d04ee11087870ab60c5422e883f02761aa40d781630da25904b2b951b031a1be411e813d0b4a0a3c2e3804b005a4b8c3ed92ad1066200c2b89515129a22d43308ca6835f1e1c09d86a9114e088418a845d130a249c2a88571147a290c45b888b035e04fc016815b0fb61f743ef889910d223dc28996651e6e5a742e28e670d76558c77f84d68d531aa435a86f8835f08843c38571116a22ac2338469031a299c0af81e9148222c429684a514761ddc51f807b09f6040c49f413b907e088418a8467027606340b190fd220a125c51d413b84421e1c2ad845d005a15c445a88c1102a04ec0ad87db1066248cc0b81b1035e253449387a500de28ea4a6c6d12c8250ac37c492388ba11a4a2b8551130e248c4c281ad2862546a40ac8ab005a11a4a0a981728ae15444c3894d130a329c37e96411e36546c16285c1027a0124147827302b61f7c40a581788ce290cb2b8a650932126c93458158b4a12b2c09c6cf0da25a9a4c7c46713660efc4d2494d88ce1b3c368898e85f7199417d408faf6e023c110894cb023198c4ab580f881637cac06c46708d2602e27f85093013040c27d58058f1254da465c7910cba6014465580787660d1ac02c8bd2b4d600e33189d921262862c00c4a5269d5ffe10b96acaffb0b7c04a57fb840a1e02b1fc5b52c7d5fe63708374a7730eac9dc52ab87920c0c9559380afef4b0c43195a0afeb06dc1f757ab920e133c95f97aaafe7007400a92ecafe316d4ad0548d846e00d4052948ca5b716d496d4115844a04542b556cd8f0e5b32bf7c67b2fdb137c283447b828e11b443192c311321e9425d847b2ac915ce01a8572afd700bc2d7931704a15fa64d9847713615f9e30b84cf0c7d5f9626f95b09e2b0c141ba83730ede3c52a2ec21f0f1e5172b02c5ad2c095f8e2da8250afc3197c32e8a812eb22862befc5ad2fbb18fc97c8908abc7578c04357db8f22500432e8ea6ae071734b8157d98ede1d3abebc43708722832bd4d7a909f550ee112811885f31a6417c46638cc60b6c4ec5437a87650da4bbc11b00f225dabeac36905015f4e1129712ae7f11a40d481a713e6515c4ea4a4f88d2293ca2b8a64ae735ce414a973eafa30e3452457cf83ea116abe6d7590a0d5f2e2cd85890b2e164450157b9845a108c9d146638cc627624c7c985077e263abd7c7d702355dc632e97128cc75d642ba456fa9ce15bc331576b819244babafc4052a855d6633b846708d2042c27d575388ce11a433684faa593042c9645747860a0992b95c5b1103d05e61d786e1087e0ddc1ba820b02f25cac3c057458dc20dd49ef96b8ae03069c10d878d2b4e22e445a88b711fe211c9a89335039e0c6c1949510adb718e4b894b5596aa2fc2824c22929fd41168229048adaf5b5c19c9436adaf5b5c858832321495b5e190833b22755a063a387410f014a7e202929e9b3b13b46ce567b8bb60de25fad67316a52d565aa967317e9176e2ed86eb1c29590e1d693c083c71b440f1449f8bee127a9f3c7970e1d456633693e6939345644e45613872a0e0c5e555c98c3e18843c055b982c60e44a8955818b6a56e2655c79b1955533e48d8037299d542e05280d0a88300ec23740fd820603f4264542b8d4e0c0aa13c5a70b8e387264ec3c9193a0aaa3dad5b10f6a241a989d3132b354fc69b988b910f6542a963c5f50f22509a94ac2252d05457e0b8915ea3f34fc40ab51a9a35247e4550807f152147e603e807b15c946a65d38ab500f22c0a8b9c6eb2cf544d624d94411ecd27264e491569eab08c4bad450f809a119443787a50a1e55b2073c4ef01cd2eeeb408ab490ef13b4aa740bf89aa134c8fc95811eaa21dc05c80bd002e003c0278ea5177602fc89a4bbb89aa2eec8fb84d323f221dc05c80bd002e003c0278ea5009a44d67f091350422065cacc5135826206749b14bbb89aa134c8fc8877002e13b45dd848c9eab171c2e291732b5e47da05fc02b09aa134c8fc8877017e46a430c823b013a56042d18f549777135426991f910ee02e405e804f1d4a13b42938bbb0a0121deac085a309aa134c8fc887722e608e42e392952352028c30c91351fc200ac0258f55a1a247ec900974508ca3d5289ac1330a02135409984d323f2560443b9173252a46a430c85c70472168c27691f708c247ec89a85470a1219ec90086a5118a235c31e956b0e6247a40eb8556a26b135426991f909e204cc04c804f1d4a44d294ac04f1d4a18bc3228e4f2762137c27891f72b7e0af494a8fe1026644d404c52959a724b1c7ac5135833a50aa43bc4d509a647e4ad791f704c256f4ac0804f1d4a44d42c693a92762) (ReplayFast.packedGroup 6 0x126c35386c724d223bc44c95648273583c45c88ff107e2304110879908ce0efc3c6855b0e621b340b183912cc65854a9d8239009600b428096412cae0e4423383bf0aca1174bac97530cda0a0cbeb80e9041a1e043658f1b0df204e435385a50d8e23bc41987a5035a2532366ca3b00f624fa2b4c13b08ce135c1df84e92a1e2742274c08f0a9e035c09d846709ae0efc0b084e9125a26144ac895f12a214862fb838f2be113a608784fd09d2139c2fb895089d31e34012801d004600544b5895912ca25842b488b9116a23fc44696a129366042273c95f2c1e22d444688b911fe1e344af8a3b14c2058c1c886d12cc6595ca87953b1dc600b4a4b8dfb28b50a0e23384690ede1dc4bd44161aac2119c26b83bf02761e34047801d0b2213fc2b48509301a5d6445d86570d020a0c473816127b227fc1e09715224a26b226bc0d713dd11262d38e670b8a501217cc75d09d1035e09d80d712721e3406b808f044a54ac45d86550aaa14244f3897f09ae03244f5975301d2046206bc13b0d9a023c29088b101ae0be42248555130511263c696fd1182217c113839708650be63c696fd1182217c2a782f9089228c217cc78d2dfa5afc17c8a0b2eb228ac27384a5144d0be6113878d05f2249c51584fd2e2e28d206bc78d0d9a08bc367808f0a9e198c4ec8989130e15544ea8a311306288450582f901ad27564bf89d513e6263620097009313166c0128597082e4e949d183ad061d139e45a888d1172229c27345218f1a153c2aa8e6d0d02276411396fd117222d4453888d1426286450d8521131a262425284e7acce11dc0f684e69437284c3c6822f0d9e299453e84772d52290c40b8069093e26d250cca130f1a08bc3678a7514be11dcb548a3d102e01a424f89ae8a4306a43c696fd116a223445c88a7044e009400e8023002a2864787875d0a42277250cc68113d6284e23384693011283e3c695a694130594a2e4987886a10e4507498181e203bc4c69759130121d62d2887511a11b3628b8536811f023c50445cb882a5fd217cc65f0cca28d427e8a2a811f023c36682f90b9627624c2c59b0b12165c2c884670d9e1b444b383bf12b1172e3c4859b0b12165c2c889cb12aa280cc0985ca85f3023c366859b0b12165c2c882f913962554501897f2dd627da40ac399074a308217cc0230b2e110c33182b7011e162400a92a90b360094116881505f2116c3b294fd06220c5c4e542f9902a023c01185970886198c15b81c10d9a077c17c859b0b12165c2c889cb12aa280c1ce86bd245646e4920894b20f120561be808f102a1b342cd85890b2e16444e5895514061e0c35e938d13ee25ce11096d0929700dc47c4815939626144ec80230b2e198c15b83f90b36009400a840d080625fc4ea822d036e53f40f083ef0eca1dcc187931b06c653fc08f80e08d9b162400a808f25521b344c289d92fe6252c4b98814930b10244e5497387f2162400a92a90b36009422183ad0cc60c3cbe596d712e5256e2278cfc8d9b1b344ec8663011e166c2c48015255200944a597f3102a0eb418797cb12b625ce5198a25141626840f18a1e92b7162400a92a908ce588c4f0481593b2198c2cd8025003a16442338f5505060c3c8928814929716242c8860a902b2684b1189ac8d9b4f2409d46a9860a0d1a244c65f2e2d023e2448a7109122a3c047853115121b3c09d878d137e16242c885f70c1620544c9821b12460df41d0838f0cc627645268a1b046205c47aa86a90d9a2a0c493c6652d81248e10d96f8902b26fc2fb853115121b3c3c6881512461bf44ec8f1f120920564df837d07420e3c33189d9149a4f5cba88767289d1aa64df85f7003a00544a580952be2205c1c78a4c891304ec354848913351b36bac84fd139e6032244c08f0a6212245438a6f0f0e1b344ec9403116a22ec44688e7102a2a346778229003a00541be838714965d6c04a84fd150211dca2d97fd143120562fa97e10d0d1b362219751083e1e8440a96d9151912262a887870ab6023c29885890b2222c42fb860b09120df41d0838f0cc627649eb97510ece1e84a2797d7149228345208a432686197c36787152a4512260e0853103020c5449189d90d9a0ea411384892df21b4452046cd844e48e4873813f02ae1224b7c87db0d9a398a491c01d002a119c1d99227245e125c9768ff69163009400e8023002a2772354c97f02761e1c0478531043615c445c88b5117620fc47f882711ce1aa41fc840b0cc627649eb82310766116c3b387a1289e266c3318815116228445098a17141a0e3c96948b1916229ac9478a3a916317dc9a19699149120565379803283e2a32354c59b0b12165c2c88a03011e04ec2c885890c16266c3c3866113b20ecc33193d72e7e279c9ec9705224a04cc49c4661874259ca289c2e113b1135e26f8500811f023c09d41af8f425dba0b0c01d002a025a09dc59b0b12165c2c889f6811f11a409d81c1031a279c0b08a0902761e1c10d8571116e23d49a888b5108e07040d789d9081659cc9d68a510e2e44bca9a93d1011e4c740659548835f110c3318787043615c445b88f5116a223426b83f92e7e27544e281af26a65d7c760893909a627fc27e949913d5135e3c3821b0ae222dc47a9351117220fc26b8a510a264f641a845138886198c50783a7146e269c131951a89af)) (q (ReplayFast.packedGroup 6 0x166c2c485970b2227dc4f0801d0cf600542839759003a1e444e289390cbe03bc112941b1335009624c9220802b00743c883150cf6023c2c48591002a01dc33189d90c124aa49eb899b138a17d432f8687026623ac89288bd07724dcc1108954804741d424a906e803b27fc012809700da008c00e821300ee2522109c4fd05be084c03b8a46842709ac131821284d701dc50a421380ee2854109808f08ce29fca0e882b0fca20fca948a850a661b7c296896f02be087c0c8401d93b200741708946803b2764331801d0b220a04047801508ce0b8449f80951276261c131870d1f863f1424a8fc0804b008c4e88015003a043c04a809700da008c2c88281042609ac0128fbd04c6284422e8662804b005400e810f012a1644140808f0b3600942c4845d0cc6276450883b504c60c3c9548a251f923e8c1938fba88bb043c2738a6884d7005400e810f012a025c03680230b220a04047846709061c3480c845d04d640547e1828927b23eba22ec08f0e1a403c7e0828927b23eb2135c06d012e00740118591050212547e2823904d6098c22e90250d325f3450b445da0421a94234901b0b62117426786171006218c9728f9c890701b400a801d021e02542c882130b12119c7f88ff3092a4abc7fb409780da007401180151376269404b8935012a26b4047848312a226e403b89d90772261a241c21302c653b410e87e70caa046c9a280e92ea626c204bc2df133a26b404b895102c6084c4dc96550a25025e27e89b10cca023c2999475136501b6047853500d901de1098cee80db007401185910502084c2338469012e01b44b382df116201dc4ab8483244248b44c18691132226ba241c01d0b220a0416f807712ae13f449640778426119c8be849722f501b604b801d00461644140808f08ce1c343668a6b135a257c51d82df00ee01b450882630906466414a93d92241120e53582df142213f45308a5f004628ec1318929094e12a48c985a5090512a60118a3b04c6023c377859b004a11a42d88483233e466c35284a526ba293c18a82f1061e45d2241c2630426023c37785c50bf2233ca0e886f105657f424144a7811e1bbc22e8469233a46848d29197094e12a42e285a70bf2233c28788028d9b023c386801d0046164414084670d9a13f416f88af12ae26c44d2899d165614bc4d9495780fe255c1318958925b023c29797e8915f5a3ca578499231d1b364b8807f1375025e4c48951125a257a011c08f12ca0eac1d788af08ce0efc38686cd13b2005400e80970426008c4d08a2f144a059403f96551465008e2c480152552276401188b100fe266a011c025003a008c00a89dd0426166c2c485970b2225ac43089f6931326244a380791359262603f807b126925ae2338fb3067240624b2c8af12ca259e4dd8971042600742c48591002a119c53580970c1201fc4c28ff092cb25ac457898f011e259449893d72eb24ebc23383bf1312259c4c3807f125b01f449649878426119c7f889931fe5259e4af8a6302ca269a4b2d3af08ce0efc109859b0b12165c2c8815f040e5d4c4c489a712ce24b44b2895f00fa261a4d3c21f134e01fc03c8946934f084c2338ff11fe606443f38655132629849a289469327125434e8ff693134ebc109846712a224d44d697e91311263e457898e9323133c918498f88ce13f4109801d002a2554b5d899b13d6025c4f0807f130d262603d8ff2930f11dc7f949859fe612547fb49838426119c4c0c497093648ba4b5c08f13b21e7c33186e12fe625ac4bbc69d0e1d25ae9ec93d70b1216444dd86092249084e10986cc92c31a64284494d81d213ea457c535011d1b36047853512a9139e4a382230f2a15c436688bb14c21954bac88af1421084e4a6867b042625ac1be801d0b121644140860927b244944cd4213929a19ec273821306fa023c2c485910dc225dc4ec821f073e26e430489a727ce25844df494d89ce0df44a6897713b226041cf89b892ef16242c8844305c218244bb4981844225341a984e7030227641cf87951376263c4d684fd14ae249c16f899c929b26044a689d89303139c17097d1137525de04786e113b21e7c387496b8266139a4b0c3ff276525361c4839f13491b3607894f289cf266c27382e727b24f5c00e80150302024c1be869d2249139e27386628bdf126c8e745698faa22ba109c21309cf0e7c4cd421386fa023c33189d90f3e15a422d82330bde139c109893501de2672273c08f0f3e116c0fb93d71261084e2f7837d0cc62764273808f0f3e13a42b4846928ae084cbeb86cd02c626e42349457137e5b344da45ef86fa198c4ec84e7011e1e7c274856908d2515c109845b046607dc1cc838d27ae17bc21c8931127e03bc366c6cd148d24c637083788d9b023c5268a432d9a14bc0b28a408bdf283478a8a0a8427023c3cf845b0466084c4c9899112624cb44c088bb0caa25da2b4c5690732266a2b4c9d90826272a274c4152635139e04789d90f3e198c01185970e46105c22d81f5056e0fd226bc0312bc50bee35d86b52bcd0a0e0268082841b4a249db927309a642420d6c21d1acd05862b082fa8273087cb30408faf96023c29884d681af0e84ba7408f8276035c047873108ce135c1df816109d215a409c810f09fa139c4e8960f117223fc41f878d08ce0e4436896152cae590437c85ef0932) (q (ReplayFast.packedGroup 6 0x22488e913305820afc16489fb0f220d644e689291276265c39e8a00859309141218375278a274c11f913307a609a4120911d057e0b0400d8013059227341a389d705c224e449b89970fce254a1a3c55b04d210e412282410f2a50e442e885503e6250446342c9894e09a2044c01513ea25ec10d824504860dd49e289d3034e084c2ce858b0b3209042c982c9068e15d417088b12e3227943278089209e462c26991869163153c1ba434784d222c4122824122e627b41a389fb0f2224a449c893b132e254c5008285050e0a2496a434785c2275c4cb9439050a0a2442e893f2e362802164c9f512f6086c1648269068e22c625389cc868f09a415e82e3048a09048b989ed127224ec4cb895314020a1414382890f1a4b52164c0130042037449b897b0482413c163c0c913c9084e1a38269058e0b844bd89f5132e24dc07788b1126620bc164875504262792499c99705c224dc458826901de25ec10d97ae916309141218375278a16742c585990b2624cc03c89471cda5a92163c997068e09141218375278a09a415e824105ce27ec119865f27460b1c4a391671162098c4e642c786fa0dd41348e6d12920e9c4a98a01058e27321a3c24504860dd49e28269057a275c4fa82e305ca24ac3ca834710aa209c4a242c784c6058c36882c68807217422243f1ab2a17b21bac3f1080609a415e89d7140a265c4e989f50f120ffc113943910b2217442a87e5104e24a41718375283a250a1bac10f104e09a41ba89459ec6250e27e89e886eb0914120826904c627348b989ed13ea156c2ce823f0b1616642c982c1194e1b2c367837b06ea280c0af817106fa24fc1d5895307a2271c0c89133049601fc57b49418d965b3a1a3c2450482112c2239439043e0df44db834712d924fe1348439048a090413182bf139a45cca1189ed12a6157ca6f492984d20af417243f1940a091412183ef036e0fc44bd45cb806e55ea1f8c40307e2102c4eb43f184d225041f884a784c6265a1f8c241047e447412291710486459c1f781b707e21c4413583c70806275c4cb89f112f60e1c10c8df3094e399401a83270b664dacabb440384d20914120824308060b844a18945132e28141318785127e172c1f8897b0e221d944a78929138e10340a890b4927f250c2018a050f0a09a44a2899704c60b84122824113a61c5c4a7893f138e0bc48b8494f84d2265c131865f087209044a489510c0a28044a985f30da2546c73594dc928b25144a0c941139925164e682691286197c21c8245048245cc49c8997140a254c4e989ed0f0a1c5c2af893b14021b3c46488ff0be60e94b4e493b848a090449d48b1847e162c12085930486459c8958289050a46fc45891b09287100c17089fa92830914120824307e20fbc3b7966c927b07dc22d493b875e5fe249cc2450482590a499c23f0482090c8b38287225524a6134859d048a08fc2c585990482164c50296a50462424c4a8845b1402271c1d686bd139a098c8bb918d063e44a2201c59d0b1616642c98a051272100c4cb807d2d91100e009801b012a162c2c98933128a24a484989510c16100c4aa493993ea28143c38269126e03bca7a492f8d3a0b9a201c245048624f4201840d1282172c49748b1875e181a452c2bd25ed0d1e1c393c1148909a64fa89c1068e040413482db114a0fe445889d713a60ffc1fd8a050d02271a452c9c1068e0b6c2bad3c913ad0d1e4cb89c1114a091400d823f0482004c1a389390aea024449d912506fa21844a18a5512ba089403c93450fa61f940c8816302ca28e48b98a5892770d1c49c893a8aeb0d1c49c85751277178c34e93c9138222944a18a552fb6296a2bac94f068e24e4122823f0482255c892837d076e218451189431b9e01f45294347938222942ba894f048a09044eb87952dfa230442f933906fa0e4c1a397f91275253e49c89d7129e265c11387950ae2230442f933907420e4c1a38c20929f256c49c8245048225644d489bd10c24eb41be838b129e4f044d1495b8b16164c6994959927208fc1208957224a0df443089d692af006c009809492ab08fc120895b22492546122823f300d2526122823f076a0d224a3c9c713a610044bd493f938e281420189d2868f0fe4122823f06fa0d1a49dc99f070e287249cc9c1114a15d21acc3d306ae0d649c1493581e254da496d181247a0a248a1492b92f60ff44e9492980fa01fc49548b1848a090c1f783f104021dc413448afae725cec7bb48a5821619dc1344857848a08fc20f83468fcf024403c8faa8e7b18142f9914a8e57091411f834c84d706f413546cd874e5dba331c0152e9a1a6a1f9c76f0ece104cbe783f289d711dc44688a509d61d7caf545698ad254ba300c78d01a5023600a81270119176e41f95252c81166e1f983ef0c5a382a2cbd69d1caa59922c8c2cd05c916262ed944e8a2719bc4e7450f8dba1782273c03b027e3b6c23844a9997633bc65644a78f121cf422344838f2a54da234c0150e4e1cac30044678b9a4e4a22ec21b0432085c565426b848a090c39683f68277042c09d421384360324b7d413b82060b8a047c17d0dd6517a03bc79310ad007600e8ffd0932492200ec497092a401200ac13b002a007404789cb13c2084c4e2865f00ee2764bbb899b12fe17d47af421380ee198a04bc5b108e101b63c8953a802b) (ReplayFast.packedGroup 6 0x26b24f0cedf1c2606246c149dd93ba00ec0188d3c93bb37c40168d6093b335846be8d4d0f4e34da4ebc9d707320e4c59649d795de0e545ec49d58baa18224e9c499092a35824e8c69d2c69273e2d3803b23f111b601d815b26f611b24e6c1a1139526764ce8e00939715943868536938f16cc1939470938b1a9471d49c18c2e186471b8b3b1c3526fe363857d26dd26f61949768937717c42fa8b5a937355541de49b78b4e00ec980456da5ca00ec2b649b5825e0b9a4d9d63f0b6a51a4b2c49b192923d9a109c0fb0cca084a4d7cde30e1a03e24d6c04b14d926a609389a7807e346404a49a5802e02524d1c5350c19268675a83291ee526767b0833d1c75266e4cd8e131ba20c9c6ee499b9c3e3ae41928e48932716542c3864e9323012c0268a6c931f003468c49898b4a16a472449878d4a3c624c1c37906f60ea4188497f8f0e51ba49ed461115622d4b4d43f3874e0fccb6983770eca24f24b6c6972f3925ae1da973c8123003c00b80bb0122066c992495f8d4e16ac39d86190d8e23bc95f88331939079619a818903c9254e73d95bf28ad24fe32f96da926f0cf486649258f221a1a487c013132d017e031805e90af03249a348538452332c0f040dba29a0ca489940d9845207fc0f080d901b605da2a1c1a90436150a240d5570901145609f851490631c843a747f59062241239ec78f06b20e2c36895f88e4b0efc30196268db30d04ac392a88baf175cbb1449f8f1a088403f849e8cd30e4cb264015802a5e4a303c0150e49093600a824c8c0b0054a54459f802a5d322cec0152ee9166600a97788b2f0054b9b458b802a5c22253c01527d10bd600a9544859300549ee42c7802a19a2151c015121d09ae00a9366849300549a64175802a05d20bbc015254905ae00a8176804f005401340dd802a167a010c33511be1f749be401b89a613548c84013849209a415e80890036090400982a304d60b8c49b844f004228040b5895301220e342cb402184d624dc164808904d20af4171841f12f6008400980dd089e0a8c1248241071e0b1c826416b84d624dc164808904d20af4171841f12f6085c20989d3034e108450280ef054610e429989ed0abe05ac3db84a684d70b24151824904d210e42ce858b0b32164c087826b13a60bd41c6838f070e5a9450089d7045e215c49f82e112f628144fd87170cbe1e1429989ed0abe1b6446384a7916a539c4fa42f584920b24087826b13a60a8c134808905ea10841708a0513f6129c38b865f0f0a15d429789ec85eb09a415e896a84d702241fc82690832106c135841312f628144f889d704325114c078e650352217442a87f510a6209c0e7934f283a00cc96b42c984d20af430382a3138e0e041248089048a0904227897f22de0c9485942a38492091400d82410026273415189c712da4f04bfc89530732129c17a89370122165a151c241139a092413482bd0112006c00982a313060b2450083a5094e0bd417189370122113c2cbc0791f79129e500824904d20af4044824113f60b9430285f3089e45fa151c59d0b1616642c989cd13065a92124c24904d2098c2c585930b2e092413482630546092411f824127f2129c89245978c162734164c24504820eacbfc42a393062732133d0e70512429a124c2c904d2098c122801b047e162c1208593002627344e3896d27825fe44a9881504920bd4048860b224909261348263139a257c4e98241048a5fe450093c112a645cc4f6892504ce08fc12189fb0c0a17cc3c591b723ca41d48a085970546028c124460785ca0bd417142c984d2098c04482bd139a181c164844f2b150b264e38241048a09a415e801b047e164c00993c12ff25ae44a986cb0592024449b80791b9d181e0448241048a09a413189cd057a00842c980131306254c25397f92d721b2c16482e3083e0372164c08914020fe411f858b0482164c09391250bc6181c39e82c8894f0904122826904c627348b989ed1306254c0b2808907f20df422783ab13ae280410f84a70d9e0a3cb0f4983848a09041d493c092ff09a411f824104c60e0488d49718b5a4b424b7c5310dd9257e13482bd048a09042c9824312bd25b613482bd0112113c1718269057a0224227896b85ea0b924b3d1191f723e923f4c21f0fd1259622783ba92bf0dccb5c81ff0ede0fda4aed1730785256e826828920e9256610197fa9193086c46445218da214824abc3f92dad05e63cf817892ab1e2c969495184424b1a4a7c4d12f3d25261459786928f16a4aaf48578766215a4a2c03d2fc5250e1d5974691d300d4474476d8b6a1db24a0c3ad1ea924fe3cf97a49273089c54c4933816653aa082c015057a09a4082492b886e5842494c21b279523263c394be9163086cb3c47e78442391239ec3a32c41176e206962c8aeb157cb3a44a7874644da1e7c23b27850dd614a8b9886b31e3cb504347805a38ca17ac9f501120fe49e482c985c2275a125c5ad0c750926125824905ee0bd49c9408986ea155404442c3a3fe02fc83142c1ac1e176c45c4213a8724d541654089842627d4044855b12f6086c122824306ea4f144e981a704d210e411f894712560f241e789d71cda25244a98a010f1a0b041d389cd0da2176c75982c311910b06122823f069102264fa855b12f6086c122824306ea4f144e981a7042609a421c823f0482)))) (q (q (ReplayFast.packedGroup 6 0x9b4327420f9dce37c46d58f251a623c6207cc0f9062a510c12e84c501f23be410784c501f209742c19365001a51da107c25d098a03e4b1580f90bf216e405485e90b42160c286825d0506077c26289ed08f651dc00684b1041e34849a58eb91342366c15e82cd0d4a2f5473c420f81f216e405484c50ac60974a3b84b10ace161400784cd13ba297411c8449051e083c4e9849b1e19083e07c85b914ba131412e89ed027e159c2b1858528ee003c26685a1054a083a224c50d098a097407c89ed1b0635946be8d611ad61a9430b8448841f03e4262825d28ee004422785b9015217a42c385a1062a1df4107820b0ef217fc2fe86ef0cf60f141de82e513060dec1ed82d8854b233c469886f113221ac2388f0d1e563c4c99582a50af112c62588f328bf309742628ef901f1143622f84611e190a0e14180f9062a510a141c28301f20974262847b062a113c77c947704ae109c2c1800d078e4d947548f3d1e1a36c497487a71d110a0e262825d01f20a0cbbd80a8850709744f5850d0b4a0a0a286cf7308f63ae407c825d098a0c5422792e904ae109c74d8f2b28323732141c25d01f21314141962b096311ec6b88499062a131412e80f913da00b42f18f191cce218c4368865255a1f0c3d584b114ba3be4a3b8583001a12ce6908eac89630a3cb818d3f2ad20d4c37842a590de08e428d84b30a190a0e35284c504ba03e44f682a51cce125443688690f86237c14186bf0e621b6412e4283898a097407c89ed00761bbc2b285370302131425880f904ba0c542b185670a0213fc2ab810f0e9a113c77c9477025e0b7c2138585001e0adc1e3828313b10a9635284c504ba11844d682a50dde12c422789d317d50a962f4825d098a11ec18a85630aae3a94398874d0d7e3c944779479089e4ba474240f9898a0a9407c8dd10f7a1bbc38680a9131238ac2f485671cce125443287ab0bf219ec27f47bd81f2392415284c50aca14dc0c081a113ba38ac6a185b1009a125c238886d0f86020c0878ece81f30a944cd825d098a26b418a899d067a03e44d789cd13d2232c24b89cb03021ef47268dd4933b0a9423a899b098a232c4ce870d139a27a44f3958104ba131418a82871c9a39da4cec8cb1c260a944cd825d098a0c540548e6710da203c7588d83034226741448d2514b9267646580a9054a384c733886d101e21943d58eb11b0612542f484c527161bbc25842a584ba131418a85650ace0a944f893db2f663a7452e80a913d217a4465891909361ef4431886503024ab43d58ca51daa113c1a9956e854b26742328e49138a38c467f8dd12f663a7409f80a91a8626241478991005a0a9443189191c550a9611c87a5013a17a411c92ad10061e94a8a89c1054a0af472194fb1c3527c66fb833d1e8527a66c1833d1a79232e795833d1be11ef601795210f7a232a4bac4d52a8d1b6626283152815097636c825d1c923c1c19b8e128db3097436c8e25067a37aa465c02f00960a1c04346d984ba0ce419d8dd084bb097423d86d91d711bc60c086ef07811b6618a92cd0de2097436c8d010066232c0548f611d36360c7958465027e08ec0518991285a2462465c315265d1b6618a932f0ee6081437883f504ba02a42f484c5062a3d846e68e9b1b063cac23280432afe246436c8f7310c639dc9569479051e53bc350835306191bc6465825d03fa081437881e113d202a44ba8d009317169c9f049758de20a8418a8eeb1b9a25d49978d8292eb072c4c88033014a3d8409f84651e56169c26889190936218c43684e70f4a1f3c763897491973c1c12ec9e91a020cec12e8da50de30c5412b425d93d2340419d8ef5027e1a9423280a90b4a17a418a803304ba39fc11d80a30de2200c3ff88630f6626446ad94b91dce246c78146f18ac6159c30c861d1e063aac777425d93d2340419d8ee713d2340419d8b3b1dde029401980a90b4a0c549f0825d265e356a12ec9e90152264443184c50de227a4680833b1dea04fc23283150f4a08e452e8361059a0972378c47b1d420cec6ee44c5935a3b7c2628ebd0676378a262c9ad1dbe27cc4f489ad062a131437882591c411bc64d689f11dbd13163bc876b0e1e26b476f89f50e9a16f43a68ed90e6216140548ed11a023b142aa84c48a77007c15c44c5827e16942f486a508ca349c2ac85630ace13147668617099e4b9443188671132200c46b857914e6262c53c8a770c7614ec37888ca93eb16144fa85bb13ee077c4d68d9f1d8a3b6476f80a90b4a17a43bc876b0e1e158c76886a508ca159c26296531d9a568430b886b0ffe29ec35e8a7893ef158c2ab49f5935a3b7c4f9ce2113e30cf46f149ef8382155a23dc47b06460c84709447b93de0ca478389ef065226b476f82ef133658ac4f783291b0600b44f880a906520bbc11e83150aca158c2b382571e0a3cac6e689a108be126c26a8ef928ee160c2c2800d001e13342498f531ec23d0c052861708f527c6bbd82ef133527be17789ad1bd6378c4cd89edaef603e24f5c5631cb5279e6c18f2b092e3d0a4d6c9e7135a27a618a92cc93c300349a549ad93ce0c540548d01066a27a45368f2b092a399c43687c3265e0df44f089ad1b0527a64f38d01066a02a418a8f2b265e360c4a4891893cf279c72483351ba1279e19883331c25279619493e2935b0a5c01680871a3a) (q (ReplayFast.packedGroup 6 0x19ec9cb4a27a49e126c7ff4a2584524aea511d21f067a437a510c49b1f01287e2e28a1a943b149c2464a1b8b4e387250cc19b032a1daa50bc04b0b8e4e6a50ac197033a0842509c335229928463b580e082571814108411f8256047c1084a0d95fa2be45818b0716562c22505d29d181e304c1c58c20940b00d4a8549ed8da227b2501c5e9061d27be4f78aac87db0fb415c4a018c3245724ffcc7b18c231d46068b2b186927ee2d5958293ef1c840df4469887a11a427049f5824208424f9c3e5042114ae29594ba93e302f426549ef983a303c2908c1493db098c1c792ce93d707e4a3149e9887e05c410849e7844201fc9f849e5845e040410840dba86e036c854472989821ca4bd384fa93bb0ea49d343f3860a104c1f949d98a62023a4e9c691139b16dcba549cb8b6a5962082c10505b1271616695be9383018402e8210935f169495349ad8d3a04cc8aa49a18b624fd24cec3292b69266e459937b012d264605d821093171b84a5a46fb8be60e9437d49898e2e1014bdb4987845a06dc20a81e092db317462b863918c10a8e19e9734815316dc151864c80bf02a402f490d815253022ebc0a90bad02460548090921702a44b646638152198a481c0a92ef923e605495c8919702a4824481f81525a02408c0a925811ef60548d4e8f0302a4713477d81523c9a3bcc0a92c791dce05493ec8ed702a4b6e47098152470a378c0a928511b6605497488d7f02a4bc146b1815254f22e8c0a90ba11a6e054869a8bf302a471c45e981521ac22bfc0a929fd159e05494a48acb02a49ce42d781520b5a2b1c0a92751156605492e08a1b02a4384426b815209aa285c0a92665139605492ca89c302a43c0421181520842002c009000a0342266c3a319dd12c628586d30a3d0fc634e9772841f0164a25420b84c61fba102c1cb019907f69ff80351c9502a669680a881f3173440140a981520df4105876b0aca07f43bc8567034614dc729870e815308141f88e2b040a0fc46a1820f01f212c4377870d0152392424d89c52e1d12c610283f11a8638fc6c784b101525ecc71884971ba203e42b28e491c7616c46e093ee8963374401584cc87e3083c27083f109ca12c42b2849b092e14dc05481812f66279c799890d1bed139601780f90dde1c3405485e9052a126ca4a43f19be2138401782371c7e081407c85630ace13947558dab1e26118c0528f2b1e3216cc09f850d015226441f8450d8ace158c7558f1308c603e4bd98f0d009a5232272c0f90ac636ac7928f2b26be3c649ff8987027e202c6e188df1aed13866b08e3f1a6e03e4270886d101e347a270d7f1123635ac75d8d7c899b03e42b18e2b0b4e24647248e3b10da21a44e2813f0fc2237c363851902b5131640387ab272d12ce3578302896303e4b9a420f83fa082c0d1820f1aa5124e01782871b1111ee2d889e4841f3b7c07c876b0aca1de429b8ed11bc61bbc38786a51d8a5eccb9084971d910816102876b0ef211ec387820f0aca14da23dc5671ca50a0e1a192cc84bb1a9c1aa95b5102222fa107cb29040b11ec10289dd1e4a097405485a30506081423d85e91a02158c2b3820f1b563cac77c94770b061614006800f099a3c4c05286171e32159c2b284931e1a119409f86a508ce397c9a582bd059a2f54742420f841e3caa141c20508f6097468080a90ee61dac15289dd1e4a3b9c3a78f2b0b461cec07c85630aae07042568f18840b11ec12e8d01015203e43b9876b0ac6159c01d8205054a1d3c14193590aae0704258815b0fba21a448c8d7d099e35aa258c13f1e8e133c7ae428384ba340423d82050506112473042838152169c680803b0ed61dcc152874f260221b43f080f90ac60a0a224c34104ad0a0e4f7815a840b097405485a71a0211ec07c82051a6e3a646e68dc71b76126c48c8b3310d2060446f8f2f1b4a0d14224420584ba340401d845f08f602a4258886310da1f8410284a3167612cc4c882831d2e3d7409f97bc85070974054847b08be12c443184b3132221a446f886d0fc2169c680803b098a0a0c7488ef5039623e2262c0f9027e056cbde81c1039639fc775834522d6113c398842e896717a46c18d711afa353435294788963246448d8d7c840b097468080a908f60814141813f068a169c01d845f0bd203e42b2856702b6056410a81c30966360c68b8d7d1ad61a9448d8617103e218c40187370e6608e451684b1145112ce1a28919007604fc22f899110c65ef407c81590302056c0e084491ea63a6c052844f0f4a4ba411e8eb88893126c07c86a508925c82141c34504ba02a468080f91ec235c448c8863255a20cc2278ef928ee26e42c1800d06a63294ada84b314b908163b9876b03fa08142b181e1050512c62708a6c88f7097468080a901f215642b185670c663aac78293fd13ba240c23d845f0b4e12c44c8849b1232218c43692c311321f842628d291dde3c1c77a84d1014a1a9409f881f25c615e4b23856d2e421e943c18715042a070ca7281830d9e15fc11c89111216231c25d8a6d09ca07ca262c0f90396056c7308341288512c66ad8d831ae235ac6de937b131511ee0fe820503c202a44ee89031dce072c07c85630aae1cc479598151e31112637792bc854b0d1412b425da67a1c3496683450ee61dac0fe82050ac6078412e82838e9e155a12ec5b90d26) (ReplayFast.packedGroup 6 0x1b74245868d141a48cc51f89ff00fe30b439b8dd496575cc4629838718651cb6ae6967a8b3b1674629839f162116761d083a51601131e734825488d32e94572838917410f8662293c918b506ee2ce86dd27cd017e48782e105be19ec1be805f0e621e646f184fd0d3204cc09781250d1e04d434e8d711be6109c1e3843d0e4617e43858b2b06ca0f1437583e113d211a439681bb098e18c42d08841147e17bcabb86192af937ce1be841b1bee37cc39e843f0dd61d142704df386fa14dc1d4854f1be537de1be8a7f0a5e1a326f9c20b10c2301461b8c49189a37c64478c468d1b35c42a7868d041537ae130827d0ac70bcc2b14b2b86fa0ef436f8beb0d1a2caa234d54f08d1378e02f82e1045610946f183c5077a04940eb89e89bc714d4382805f084a259421f868f0e95377660e8cef182535c6622886118b5326e8b98703ab9a0efa02fc37d05c20b7c02f822f0e0610bc21583b7075210f40cc84fd024a326c10587491ae1142e2c685950dda142a595cc0b185e31dc5958c708d1b2184346470380be08bc1be82e105be066438181250afe10a41d4873d9936316c6278c0b176230bc64182630bee1cf264dccef184e31146298ba503c63012381c53500bd1a36625868d184d082e6348c0b176230bc638820b18f919962eb8a8888d35734a98848a80bf0b8402f83c507860b7c29b86eb193605f4ae6945e87cb03046778b0d00fe2ec2060cb0100fe2e9202fc79d121e0b8416f8699018210bc778842b075610f423485bd0e0a13f4092868f026a1c2c06e83e500be2a1c28740c18d321e7409982e105be13f409781250d1e14bc382822b121e19942148965078e06dc2bf9331087a1c3411581c106fa043c3858a8d00be5d54060802917d628fc42093850bdd19961be83ab083219944308c4b184e3114346cc0516563122234c79d0d1a1c0c2344665981631c43328c85189e302c5d88c77185e30fc3c482632d0d37566ea8c4f28da2c026eaccef0fd22c326e8cc692792311a6e7d24921e6498c23d91f09b9b49246e3cffd051e4612236c00908d9370e8bd828f1fe103060ff80c102e937061f5814b06251a5e32486470d2e1a4c2cc490b921636ee2a2872e9b630d3ca8183129b57058c3f44d6b816a56f264ccbe71ad632626d2c03d2081367e01d902a8dcf1b9c2f04d9ba2f644fc14492269b1f0a34149911e92b7256c820421384c6084a5aacb5517b5362621e82109b07492493191f12b8e43ca50bd179242a00c41478a169afb448c7d84971809a25c24f0c259110e160c4f041e5805a07926bbc1df285d35c6217842b067e1cb26b5c2631999359631682b49ac333046778cae88cf11842334c95a67232543004d5b97b24f245f44d53875628aa105c4a50415353e69e907e965310f41f38b289a9b0acc52a8780943b2fec9e48be480bf017c50e821086f31bac0be8379068245ca69bcd3724c9123e137848f04b5350e69b8d3d20c241ec23d8a6c9a7b134c94c4d37a49643d423d91f29a5b492c803849b24c134a6245848d1a4f160c79a4a95a316401c1479260951f487483584d524290f86547843f151a0f8454a4a8f887e0ad43c0862d151d3496b298be69a332bc45f88bf3099a2f6a1bdc17d0dd60c141bd4d178f321d3a689c5e9069d340636f817e99bf337c6778cf099ff1b94a2a4ca7817657da158c2b107b61b941bd41fb83f608240d143f7885e0fdc2154c7b81760ae25fac5b70c9d2fbe3c586fc97331e343c18d1296b702d427d49c9a15a27246e795fb215a272424b8dce82bb06240ae40dd887a138428580dc8c631dbc3184b3ba4523fe424b92308e931d243c04b33942a4d8a1fbc33f07ed2a363168a8c8c6318c43724b2984222bde0a48a028e5b1cb4b144ad98ed6039252ac01714a92a662928536952b0844547c36b09c12a361f182b493171e7c4c54a8980be1242543c9c104f52a1608f876b037d1d2e3a2874a86ef1dbc1ef837694f345148988329214d210653c8f8509362102541c34507812a065ec8bef17ea2fa204dc25701364cec20c8a5c94ff1b841d593e694fb1e5c35f4a35910e09640068a3494f7158c1404a79a10e423424c8f828e4f0da427040dd8e4e037253bc6e30dce037253ac0432bb529ce1108a9494bf163452f4a71a226440424d8f9e8e971d2c2704a6fadda4432536d0352076133c81b4a6b83ba08d2534ca6921fe3e7424b910694d329a424d84951f3529a67cc849921f11b9637486e501b9299615e826908820abc1f081770421298e15c85950625298631584e08317062cb064a5f8b2a1bb252ec5852641296e3c5878d19f129664e48dcf0936434a52bc6ed09c1295600f817e94a714a429b4a5187c2109a527c3e1017634ba3a4c3e104211d0e3a1874909c11c2e382870b09c1293670585852675292e29284e094434204510907a94931a04b5a452b80c614aa523d6270a6d291601b8a1a948713b49ab4a419f4e056a51fd27d267e404424a90168bdf453c51f85ef1fa528fe24a84971fad194e329871d01b928f624a92308b3316643874a27803a289c9214a3b95b241d251cca2f0ede4f9a51bc723145d28d62c1828094671774bea4a3184c20bcc2f4836f11f20372058c0b12d4528be3cb874e945b0a043028175042128ae3b787650e1d0c1e0ed81d50421009e18380269453))) (q (ReplayFast.packedGroup 6 0x2361cf838715f9017e16f82e100be0fe41058ba5011a03643928bb706b20fe448784eb0fea2e7c0db96c281b30234170820b174a017c1fc82df15ca03645db83cd06b32d2c1fe840717462e7c39183590c8e345a1e6c20b01b22edc1708ba505be2e7402f84fd17622eac1e68b9f07f60e545d193392946223c42a43cd85c2082c5d280d9176e2ec43ca821f011a10fc02f83f9121e0f34219808b06fa2ed40dd86e10cc50f3610580d9176e1a0427e8bab0f320b845d2821f011a10fc16f8b9d10ba215444a8827079a05945d686eb09c21c845d7949b1751036604682e104162e9416f805f07f2102420583ff173e2d2c5d1822b036e0c142cd81e0811b082c5d8820b00be0b845d286f90e4a2edc5d083f9121e02345a583fd080e2e8c5cf872301b22ed41c58cee81b30edc34b8a2e811b082c02f82e1174a1be41fc890f011a03649d3837d19dd1c9611783f9121e102420583ff173e2d2c5d1843d036e03643f143cd85be082c5ce805f09fa2eac7b1959f05420f34b6346f984162ec45d08ae505c22e941c4820b05c211de6778ba486b72d9c2038c1484170d6c170847704161c946278c530e7a304c1cd86f916ca086c62285f70a625be462546f985be0b8460284fd0fea31240dc81b7189a37c461b435b85be0b8402f820b0e4a313c629878d0e7a304c1cd8c05184e098c1ad882b1c550d6e368883f11fe0d6c19186f88feb08bc09289e88e7b082c170872518a6313c16f8c0508ee31140f18c270a620b84627890f00be0fe42758b6504363114629878d05be301462589271c4d13ae0b8808d13b90d6618293a484171c9402f835912a6082c677885884171c941ac895308ee08bc02f820b19de05c460e83fb187e04942bf43598e7a1c9423b822f00be0b84340835909d604cc6778817165513ae62d963116e2320c2fc821907421e3c2fb86cb2c390d663928477045e017c1fc890f05c20b7c27e808d102e2cac2758cef1816320c6178c710bee098c1ac87f52839223e15097228e7b1c9402f888f1c42017c06b873c911f1c9402f888f12a633bc6a9495387260e84610488f8e4a11dc117805f07f2243c17082df011a036440b8b2b19de302c6428a1707fe30fc0db87e3823e540a39ecb750816322a392c53508ed082e27e805f05be082c6778393070e303a105c3f9183a0fec61f8953041513ae62d8c071852316499c82630e79127e2058b5e88ef1a7417082df093e13f434f84eb160230146228c49189e223c1108e1b0f1a11dc6299293189513ae34f868f026613f424f805f05c20b7c3f18b07161213ac585839f00fe35447fb85f711261b7c3928e1d8e421382585cb0d1c3a17e436f859d19dd2c1e7108e1f14130e7c67747e389fa127c17082df1412154c58484eb0fc60e7c392489399de320a392c72519de082a3f1caf9161a2c145838b0b0f2a089c449949a89d71f8c1cf821f00fe33bc6058c7118ee03ec2754b099c262faa504c135025e13f402f82e105be2c24297859d14112c263f1839f14111f8e3f18b0c911f0884493960d189622d44478b08969333bc586488f84c2098cb138c2690b330742038b70837706ec51c449f80be0fe4170837d111e0f0c27e8133025e1a3c09a88590dd6127c7188c53160231145a48b649c6333bcb1885f91411127e047855517d611d45048c531602127c6274a0999de282242cc2e105be21646298b01180a31246228c4f18961e34110892690b333bc42c4e2ba83a389e27e8c489c4b2c4c1ff8afe9c435a246424a099c42321242cc2df1906302c5868c7714121e3c10f86cf0866216442a88ff104e3b8ca0e84fd18e13876b868ad69413320c5868a0918ed223e1be805f05c20b7c3ce8e1d09fa04bc347813518d2316c6278c0b161a31c450b821f00fe03ec71084eb190a31dc36f84e10bf21c8461f888f18f93886204840b07fe30745b89503187d387e589840b15ad38761be82e105be13f46778c49188a2c0460280c101f60884275852f1895386ea2d888d1c1722d42b544eb82ca13aa584c82728391f8e113879516122be43f18b029be731842058b668fc7249c58344eb832213ac3f14de38812101c5bb4d53990a102460e4a17887e0bcc1318c2e80bf017c5d882e100be4f245d2405f8d3a017a109cfab2e5e3ff202fca17045e04cc1098df305c2017cbad8b2a80bf017c6f98133142e060416f810f1fde486c90a828f0062126c8bc95cd242e013404187c310da246250bc69d0266382a109c69d0f3a37cc02f82e105be19ec08781331bf613f434c812f0d1e378c50b821313c2354c35f4e0b80be37cc17082df09fa1a640978e0b1bc6384e622839f1605382e90d92151fde2a3c24d8c569bf737ec700914b05224012700c293052e3eaa6fdd21b227a0a547f74a17942e37de6fb9005051646226fbc297051a3efa50bd21b242a3fbc2d38a16888f1e3c2234df386fa017c17082df09fa1a64099812f0d3a35c46f1cdd1144e573467e8a95091e34f45104213988a301c6148c5b0426316239ed35528391a366098c232ce62d7a02fc2e11baa1a3409a813300be0b8416f85352eb62cac39e468d8d3a1a7c099869909fa017c17082df0d1a37565d293c917611a36346859d0e7a291c506d5cd2d211a3634689ff8dc21c3a346c68d252628341cf838d184d1a366b8870f2526) (q (ReplayFast.packedGroup 6 0x1e45824edb96262edc1c68c349db331b45d4838f18553b46ac7841325e51cbe316872e99a70b7466992f2879b158c1e64ecf82920c3a766d3a30ca13b2611887a108b53b1e29584fa97370b7472987a109d22a3415a965b17353b1602f85009d831864be24385976a2e841c28b9e9d7b115454684e097db2fb45e68385177d3aee2e98a8892a73aec7bf440b92a6102c6094ebba0ea0a548204c3387360e04619447788ee2ec275cc6772592042cbae4eb5932a2ec44cc8aa116962edca448ba29d672ec45728bb5099a2e92756d1a917622b945509139176a2e74b078eab81de50326e1c87d160e370c46484d5051e4602754cdad2bba0b62734c6771d0d334e16e84132b1d2bbe7348aee96472c8c1c683a519a53a9602f80e29d4315149bc4b9780be2e5a74ec5011d0f042c16c4e69979a0e445f64b978f425dbc0714b2396462c42583ce69172e0a5c145905285670b3474382e307e60ad458382b296470e3c5914e9b80f22b3a74ccdc3244d3a5e2dd8dac9d0f0b347434e9189c2175c3764e89802e06fc4e04e858b4e16b491e4e7f806200ec7ca4e798396055a73bd0e7244e48fc23d91e49c6748ac8708e3323c539ae8db8fcd051e4592734d0751efe0a3c8264e6782920c4a5dec3e7037d1b2617682e3024a0b62361c12f281115de36485770d852b9e6108bc715ce13345de4e318b8e44d21bfce3106fd18a616886289ccb18e45d44c9f88122182590c2db173a197cb6d8ba8962b2c8464f8b17070e2c5264fc39f071a327a178c90304c60bc48b74e638ba64aba172c43b05c9398603f85f51fed387632f9712902b387440a8b1107362bea72ac3930f3e1afc72a8e6107320e0457e4e6195ca0e0c5d04e5f82025a5272dc14b07e9395657d8b9f071a303a511ca232279394e3d0931a995f05241884a779c9639340714393995e0e4c53b4e4d8f3e4c6a725c2330f3e116a724d03f0396428a172c44105c70b941714ce399de3142670cce30be63382722d51917f138fe71f84909c871b14aae86a523f50f8e1f1842885cb017c172495786c60f7410840db92ae036a0bac2af02e938fe9bc85d68a7f06a429f4bd783fe2f5a0eec1dd03ae084271dc623276138e60ec81d3042118c63bb86309a8757d41c68c32924f00ec9f941498292249a574c05f1ae219421bfcae906fe2bb2666c33b02a2350a5f0cccd17c138de5d38c5f0be63172718c3992c252cbeac090ec94db29b4537ca6f09a6135487d450f84f2143a58dcb2f163538ae6a58e27977a33bc5e34caf98262bec1cf8b9e96372c6c1cf8cae9b13052c0a48d89061932f66108e27177e17cc65e4e278bee5d82712c62709950e4e1cc839316012c861cc839307022c8270ecbb52c122b92597c39907262cba530c79b1c39189e3138a60963305440c74a77ac162b924ebca7713ae2c646564e2194fa0eea70fc6bf14f5386e62b8c6918d62c144a88c088bc300f42f0401b80364142666c5f7199a33b25f0cccd17c137ce3ae947a8b331e5c2cc4df19a4e2fd26f1cdf31889370627695ad2b75367ebd88d849ae31a0440f461f8c3e2fd2234cb052e662ea2046c08d08d1354e587839f17651ba6374944c9a4f16342c28608811b0234613838d160133d601b8d9e8bc300d401c903484d71a042f0826a96932d2458043f78ee21a041fb4ce592a230c266dcc6d160a311c2668c689737297c2704b598cbe5b7a323c647169526ee4dd8b9b0bee2d62323cbb1176e191c5d14cd9a42e486c24a9214999b17d42f88be28c9716543254cb798d62ea42f98c6c99530ce4b974bd783ee0782102c3370409097619a825c930705c44c1495f8646257a57bc4d517ad0936044824c8413082457b4a4980be29224cdc03b1335328e2d797c087f71acc1fd4b998f162e62394c6710e51279622089e493bb05c44ee4c8b8d66370262cc34307b6161c2c296e70571158e1308562989717742704137847204da5f9c0312f75058621c816097d31e2ca8f4bd78c325f7a055c23b01552f462d697aa970f10dc78446d9880a535a30fc61f0db101d61478074970731a45bfccef188d2d4e19b833921d516762ce8b82964b1a9c5ea4091816e02424d2c00f13492c661cf8b1896171e94aa84b0996122c2c1cb895317e52c2e5ed839b19c92c265e08953195d2c1e2c68017269529de4eb8bbe942f285c58e837f1649285e1c48395194527d6aa9837f072a2c8a4b1cbf110c22f6a493c14b042123765df8b5317d259345ec48c99fe213547fc4895912a2324658840119b123265bf8407195122565c58b7f170d223e65b8cf319b633d47378ccc84330864b7a961f0d9e2f3a3facbd117f62f1c5fc8e6f17ad1f8e2a4855685bf167c68b40fb81f60b7a39ec73d1f0e133c7c6473d89aa134480e47258a9a155a37cc78728225a6a371d5ef16c919262048bb685935a2c58896bd18a509263248799059209243714131826227d21adcc4506b635c2346ca7709c1166e330859a893f308c24f8c128cc7389458046619bc65aac62a4647880a23222cdc68d183913f67108c4e89d709f4693827a88170e6c4a98c5287f70f7c18640dd81ba0c4a1e6c9c126950d666368c69188e31bc3308b6885c3320c5868c2f190a316c4b18c0a841730343c3820a85bf1c5c46e420b9816300457c8c0700fe59c206cc1632985) (ReplayFast.packedGroup 6 0x5d944a08c5f071e30a21acc9f505c60d643378ea50d3a026c5aa89eb2ca60b6450b8a8086b327d4752869d1b860d6250bce4f004927d6752869d013608c421d89eb19964aec0d1805f0cf626445d4965310ee00942358e889323026c764867b224a2c1c6698f1e930b0b8c34782d889831304372498193020cd418e90ce930343dc18d91f48ed703bca7b4397974a2ed41cb8b9e8d8b00ec0188f968d472d946778b708c83580c32040b7816e26421c2c385099330cc610838f181d11ae5dd8c5684bb149474841a5891612342c681a4804b00944c0898482f74f2450b409b88d61a7404d825d02f50e0eaa989f5165a0e0c664425d94565c4472a417b8d3a11ac3ce89ff0d321a8c0bd809b0d3a11ac3ce805f04ba1dacb2986c504b20b9444392930b0a00340078011276213240bf896389e20842362c45314d509765d4817b0d4611ac34e879d2526026c12c8887002200340bf80290b0a1684377825d00be19ec7738e9908e6219c46b92ff1cd6334c97982cf194e29ac108417b8d3a4494351809b02f60fe45d88ba115ca37545cf96930846581a0bdc69d224a017c0bd46a38d3a11ac351869912c51a8e34c8af50d46026c02f8a8f0d8a29da3b5c0e31a56010c07092931ac6005c0bf876a94ef017c34e82571b862bb2362c05f0d3a11ac53b86c495eb11ac4878af50d2e11ac34e896315eb1a74892809b08d619ec57a864895db2f947138b1108121e1c5e58aed154a53245e94649a24a0b8c32482bd242a3fbc90d849b1e112bd63ce931b17622edc5728ef5173d1a8e235869d0d46026ca21896315e9097612e804e95eb1a8c04d869d08d619ec5cb8b5b0d3a11ac351809b172e2bd46734b978f3a19ec21d82dd2636221c12b92f300225c445018f0d16963ab45db840d173d2d6e3248eac962b058c4bf4b1197be10245fd4649973e19245d249639456345a351c69d224a2ea204dc69d08d61e744ff869d08d6358c04d425d85e63544769828f1c61026e04d808d0d3237dc209842108d65ddc04d805f062a19ec7528eb5062a1a7402f9125160e2d441a18b5b09aa02fc8d490131f32403c12e8fc081371a64235869d1bee2c4402f97110dde19ec171809b084a3784280854f1d0e1a8c6c29652813737dc58882e308d61a7402f97110f3a1bbc33d809b0d461b166e1817a8d470fe435189628137038c69584190efa0d3404d8f048d470c547938ee71d322c1c2d5891b10d2237c362857d0d452c4634c845308261084235977705ba1a7402f83150f3a19ec9498d4d1d4a2c4458a8dc31d692c5602f867b162a456c5cb8a3a9bef1a6479e8df701193cf634e846b121e37dc0dd8f431e7a339c6e18be49e8f31546778c8499cf339c6778d069e871a74235805f121e06ec57a817a9e7b017cb88879d14563cf257acf271dce1cec57a4f3d81c634ac79e94fd0efa0d2a79eca7506a13c367738e9915ea370c5838e6b0b5a028c97f88d511b24afc3e695792f8e4332397c3e90e5d3b6e58693c916013ab690d92151fde126c7864df78d3211acbbb82dd0d3a017c48781bb1d5a37dc5d091a915ca3b6c5a58aa117622e7421b81630f0e539c2ad80ef2a5a062a6fbc69d00be37dc5a891a91db61cec813828d1f913ab6235869d00be243cbbb81bb062a1bbc0bd805f1dce3a6457a8f270e7615dc47b886b1236038c5834d4b96ce101461c417b974246a45728bb12d1a2eda033c17b00cd350e03d8aec96b7017c33d8c2b1d6a0e345824b238c32352a588d1a91fe12bbe0578b5a849713543514109849611ca033c10900cd23264648f7e88d72bbc2358a4712292bbe577846b00be0b7429b96271d5a350c57c8afd161a078c5884aef88d614dcb138b2315dd3cce48d8863258620d491a849b1fe93cae5598cef1575009691380251fe11dae0ed876a88d71a642354b97972e3cca351c0370d453c7e6e18ee71d3239ac5cbc037168b1864351446b8a6e589c02f8b4508d61a745cb8dc3170511ae235869d172e28ec02f82dd1e3e46a475688c91e553cce8db849b1f993cae7738e991cd600dc7994f1f85ba1a745cb869f1e56334cadf931b1e3d3cde0e58b7688d72e5c34e846b1d3b2f4c6e18cde88d73a7416e8b970d3a017c33d846b1d593a7616e8b972b7e594c62b4b978d1e3cac02f8b9705c629d474e4b979e562e5c12b4f358172132a799c05f0cf618648d486a31fe13cae34e85372c4e449402f8b45a3522d12789d2f908dd3c2690d92150b4e3c225f2cbfb19de2f92675d3c91e492d1e7898ceb168e2cc2675c39d072a33aa793d23f23060a3c7fd4f2596ca03245594f1f80be594c5d48b69160a31a46368ab715ea2c1c0e5878d00f2528278cc32306764332789cc2119620e8c58e4b47872e2d1a786d21b1fde48548bc8031284d3c2690d8fef00ea45e2783ca751e0b010c0824f03a24a375277fd241237248ac7fd8af720f1092e97c824a9deb176c5a54e8990fa3a248364a8f9dea010c5474ef5a4325e5c5474e85802e56f2235ce991cd6370c742846b10ce235c97f8ee79ff24604147923c9d133a1473f847110ca1eac2fe85c71dce41326a5c5af262e095264cd1e3227e0c9c9154b15959a32647de437f962a0dfc6a54b9180323a22595cb2b17213bbe31c8a3e9dd717d46434ee789aa4602732cbb31cca2eda76fcab71752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c410c4e4599de391266ec651132636b466e4e5b976a1bfc5d34e5598a64f246414cfb8206258c27d464bad6a38b43254bcf8bea33ea598c9e90779280e33e9650927324e450146018ae25be445c8bcf11fe1802565c939166208745654a5f836a4a6c52f8e249bef2fdc5f8863917f53336536820d199a29b4106833b065237dc05f91f29c67003c4434e31a49a47a419490ec966324e45018b309c3b08745474b87970e2da26fbd061133641ea6e3c8f9152a13546e348f991f242026e3cdc71b11370e14791969b67444c26a90389b1336249244db1806e3dd26d5c95f1fa1362693c91fd238e257c93b4d63a022402c2698f8295fb038c0ed8a1094e75b1457e4a03844a29ca21ec43d1405319e5828c6d185659a46344ac7958633bc5634b879856319c6368b8718c923e67c0828f209d0976310825d11f1354622f846124cd35364078f4a989719bcb9645d984fa17649bc8c4a9a2b3e5c8798295215129de53b90ec998b39cc662467580be193a287c6750a1d1b9e3c8941e8ce719cc3734a6188762982655c417195528b61208a2c84e30ca41384a85825a2a1252bc21728a51206230848085f7117c17d448f89da123a158c243056128c61228a308c9b0e246d5464b8c9619343d18a569a23196432d8802804f0d3c022802699c7338c64046298c521382676c30f1cb60c32675c625274a51f2673cc2719de30ba647c0c9175130cea868db0871f0e3c2704ae3973e30745718c1e94471894a3e96951d9e4e920a5c30f061a052c9c84a139a2233bc67646858d0a323c6198cb08657288c1958ce7142642a2673c32f065a42c2511ca2316a6451419d90a68ef71d9c3bd4cddacd60c4a66bc2252d2d0cae198832b066643da4c0c98123c12c7e65983a3163d2e660a4830a96ab4a849648b988edb2d543b691570b4a454a669c5a7298910f621e830a998b243c662801488a311443d14cc99082072c5344c93892a3f8a645c3b90c192fa645c88ff17d2335c37e4c339c3a32ca5f7c54509c1078610081f903c12fb62f886832bc22fba5c9c36306ca0fac4ac8210970b2fb46194b7b96f6322c5c28b92991710342008cdc98eb0cec8574c338672409c14391a497db0ce414a82891f912e66ae6827b0bb2017427d49c797321e1c3c88d1481e703cc2d982552a9a271a5f2c1490ef91a166778cc30d0a324a373c4870dcd2f2e26483391f65258e9d8896297774824268906897371e2c4f64b978b8e556a1f5c21107d632ba5adcf2102712d563b685b30b5249e23c4c789294d2cb64208fb3099217bc05185b301991a1632f8684962317cc3414aedab8a2bb257ac72312052bb613e8a871916158a555cfb722c60a3c8944a8f88725ed2540c0c9022d29de81984d121e129ae268910e8cf319e468949bb839626ea3bdc76f0eee1dec34649f18c4627c24fbcd89061d27d673492a12591242e7bb8297208d102e26884d525090e5e20583968ed705c49d3464998ea31241ff8c3c8c7f3c4c31f453d84fa158c391853b84c20bcc13e827b150e158c00b801913ed132680c8e9324da126493c43ed81760fb21c7c62d07d214ec3be425f8022007c29e825a8137097c29a809a86b3594c5c1425f86b2155404d835904525d6c12f838506b2026c264825f04525d6c595425f81360d649d3816d04520e3c0fd8ccb13d64aec34e80251512163cbad876b061e553c79c915b0b06137c43b816f03021544485825f10a628ec2148f33078e3fc40158e3284bf0d6434e867b03be097c324490b8f4213a471f477f87f237423b5c09b06b20e3c114869d274e07ec66589eb257600940b785510ed6540c34f8e3e8ed7026c1c7835904521a740fd8ccb13d64aec0128a890b06077c99d83508993107c764438f8d3213241c7809b06b208a4bad8f78899313241c7869d1d3913261c7809b06b208a40ef93a72eb605b43b584c914151dae04d8359274e05b40ef838f0d3a017c33d82e30d1e132478386488993017c171868f1e0e0d421c7c09b06b208a4487843b1d921e84ba884e903be075c4f593a712824aec5cd838f288601142c586231b663ce4376890a871f026c1ac89410f425d441c2843b01360d641148ec913d6075c95d89411736077c3d097510d3a19ec1c7977f1dfd0d6634c83590d3a1dac04d84c9278227ac3bf92e913091dfe1fc83431e051326264876b16550d661ac876b0992026c68b876f289e2caa264c69d099200947528a3b00be1dac28084ed246e2e0a3b5c359013625043b58e6d07091dae04d83591cda1324752869d00be00941c7869917521dfcb2944c98ed60fe434e8ea500be11ac58384c91ab51dae34c835901361daca27876f1a2d1dae2648f790ed526466758a7689931dac1ac809b1cda13244a08bec899339b44a084c88ed726443b5847693231a747528b0700be11aa3b5c3591d4a1a7404d8e6d174e0e3e892944313210d6634c838f06b23a9434e805f0ed627d45354a77957603245b84a17a12e133c84649f593ea2c1c5a88f2509aa2a041d08abe8ed70e3c1ac8ea50d3a026c02f82dd142e1dac5838b5109aa25045408a7715752a0603e80c92026403c37a8b7494ef2aac55f81e3155d1dae5508b4b176e2ec43b58b9c94d731bc5b48c6928b2311a1c7c35901360e3c5d34a1792823b624facb4b176e2e94a2c8bb0871f) (ReplayFast.packedGroup 6 0x17c06582db08b64e8c306876506b6205ca828ccb09fe0bf439295bf09da0fd42478d4b18c10bf61ac82fc891f29a442081cb03c50d6e117818d2eb608bc009818d0196116c3b4876500be14d430693a305b614c40c084ff278e332c1ac84fb05fa56fc1fa8a1316f50d6643b872485fb017c306810f0dfe1caa10cca0b0c1a0864300921a819708bc50b89e90a6a14c4009818d0302017c06593c703f60b8c1ac87a305fa14acaa784f30c960e3c1a542fd80be183417e8b4d1bc50bf602f860d021e0bf21acc05f0a6a06349e3816d0026153c1a584ff06b2361473493912b56457a1accb2b06b10bf63958a271ef21b8a15ac73b1e6d032e1178a1713d214d42988013031a017c3068a0b17ba180490d90e720ea072c35140138266017c987822f031a017c29a860d0a620fe49e3975b02de2cb416d827b002639b415a823f06863b4417e835b091e153458386ff03c621f40658b5112da02fc53489fb099115363068ba7147e37dc5d981e30c1e2eda1adc05f09fe137c2c58029048b017c306810f0dfe091217ec05f196e2ea46368c6518d630245cd8c2a856b2cb400984131cda0634117975b278e05bc16d827b00be14d430691250c8e2ea2009c18d045e5d6c59682db08aa017c27f82e50a6a14c45278013110e0964979800f0b06161c37682b509de2fbc71242b5831a4f1c12c85832c32221c014805f09fe27ac29a860d09f61dc42a685570e620ad45369653041a0bf42cd42b580be1834087835b18ad004e0c6822f2eb64f1c0b78b2d05b609ec02f85350c1a14c4892801310ee284c5d34013831a4f1c59682db00be14d4306804509fe27ac1728a4f0b2613ec3b88671008a004c2c582b5082e1c922c9c52b2c3213cc2c98ebd0b152d365958024965b06341fc8535045e5d6c02f860d1ba21bfc595887c95c7160c12c4ad58c1a356c7bc86011ced0bf619a82fc8dff1bfc72d4a59850a464a323c647176e18e45d946ff9c6e1bfc7754a4f8266285e0c68cca94270e1401249bb804a3ecc19984c883c72d745a58b6716e22dd40f18b60831b04cc0c6459b8b36285c4cfc40b09a649ba079c32701e524769b685ee8c97390416c8e692dc90d1e6a79256837b362449189b9006e246ca66899e831b06040c681bd0682017cbb9834706fa14c429a83b30dc60d144dd83a903320b9417181250f7a247431985bb0c9636b450947b18b621ec2509d3c5276a58c46748be919de569c5b249bb944e373a48ec05f0a6214d43718181021e1cac48e84ff259226e42a38d849373362449189ab89aa25c248ec10f03021cac117805f09fe59dc964891d12c51cae513872a868f017c0de9773031a0d041a283b306fa0d1a4cfcf3f0006072c8634971a0ba427c4af90669247477484e9113251a483c0199590868f14c472085350302017c69484df020613b41718bdd0c020d1c2dd8ea8868f043c1a389231ba22dfc27e4347862a1cc44cf8347124729b4b27802d04890d1e4b89677078e248c7c59039213e0d1c833499fa13a4a2c93b928d2e564a124b8d0f32492498c8f8925b028e15b2491c923123600dc43687cf028a000c0e5910a924743fc93a8d3124f11de626a92488dc718343008ad517a621044dd8a68848b58ec50b92d70489166e958840b213906f60de81990a620634117818100be166c1d682db19160964443944325e6160c2c28587001a0044248830f0dc61de44b68d3716f639ec2ab47798bde21045138a69147e13244af81cb067602fc5be46e388761b8a2cdc1bd031a221c006853104b2160c24889b9087e16141179443259a066429a837d0302017c08786e30b36289c56a86010e5742049309249200a493c26a89708dc7017c0c98cfb09fd0d6e51f84c90b560d6a0dec44f031a221c006853104b2160c248800f0b0a066402f8427196604044f281bd17f213fa1adca3f1082527c2f74245881649ba0c6c22f031a0ecc02f97730752066429a853106fa0b8c4f2824500be0b8c08084ff2e822f741728315021e0d3c39586e306b62faa395c14907ce2ef44cf8be486b727d42768cc9165909161be805f1425063602f822f03320b941ad822f05ca017c29a820109fe06343198651132609141d6844f1d9e036c5718c20848b18cc17281990a6a0df44dc82e32e82091440f86cb06ca036c61084a917da2fda122c201149e1d0cb0b872a831b017c27f8201045e0b9429a853106fa09141d6844f05b611643bc80db02922e6421e8cab09de06323bcccbd18421de460f8c1b181e2e6c5ff4779978e2d344918bc2848b017c27f8201045e0b94b1a853506fa26e41719741048a052472883651cd21de45de899f8a9e1e8a395c369290d0d6e4b484fe848b0d6c52c8ddc8433282c10c4013848a1cac00989ab2c46267a659c44f05c531d6172821097f3132cba084fa97ef32cc6778cc2977b02ec5de4be38a1a18325abcbff181e30740f18c1495572e1463a8aaa8c0318046778b5695ab2e3c56a8bf917be2fdc22385f11e412f3eb578bb695ab2b544308bce97bb2e9c5d88ad519de2f3e5ee8be317c25be2509c3f904321b8e509886116ae39543718ce696af2f846704a138c0239546278c811e42111a300c601179e284a300c5f70be633e210ccba70c020864674927e8c032e9c10c8ad510c22f843008be284332fe45ab8bdf17ee)) (q (ReplayFast.packedGroup 6 0x336c02f87a306fa521c1b48e25068e139c331915100fe180439341e3869e5ca41b281e31cd213fa0f1c2d10b2506f60668139025e0784115837d00260f0c16d84590cc2078c1a084eb0aaa004c02f810f0dfe0ac414c845104d206f41fb807f2049078e0f0822b17ae540c009805f069e078c5f284f32dc214da0f1c679186505d65d08bb515ca0b045d840cd8272070418a837d0026017c08783f9083e0d142128419078604bc65981250f4607741b5836702ea37544578b3709a6078c168938f09c235f4a7585af013a03320f1c2d90cae191c2a541758026017c68c858b166d04e60ba81e3025e0e9c1be820b0026017c37f8beb1692338c3188f2100fe04e49dd8b648417004c75941e382ea082c340837d00260f0c11982db0f3632ac29d812f024a2f940f14269935636220f1c74f1aca004c02f81e30dfe4eec6c482690532371c4dc89ab00fe0fda134c6ff03c62ed45d095ef1761082e1be8269056a0e9c16d820a88a32a543bc88f8853330ac63382631811082e123801300be078c37f82b105c2271c10595a7117222ec40d88e705324d0c1318c3085630ac45d342b584d20d0415a436389aa23e215ac13505c6017c3d18013078613fc29b917302fa05b43f1896884d30d8c16d83a7046605d41a7837d00be04bc22c8aed056a017c27f801303c61bfc1588269277622bc59b84ed00fe267c582442b8a4e14da1b1c175069e004c1e1836306ca0d3c182972900be1e8c27f81032e8204d410886c909c218b463d43f798521bfc6038ba704c6468a15ac96d166e2e9a158c05f176a2e845db8bb317521b4431c8bec84d321045348a3f09920ad45134175867e05d4340842100260f0c395801307860da43a54175868a16f4009805f08a2113c659812f024a04d41e1842b057a0114134872f07ee05d415843f79966113c19f83f68e5f0d9c4f9816c8e5745cc39243f787ee07fca4347279b1236cc3d4803b08e221b43f089ab213a4a2c6de928c8e4b004c29b470989ce0a5482246e9a012493424d92628dc7218462846858f1a1b8a338c01300be1a143388b1d043e32c2122d407048a5dc4b1846e38f22321a358c75f16811a8e3cb819315ea28ba0bfccbb10c232b2031c06302fd19c61108227162d191e7a386390c8d19865eb878117ae15fa07fc36301fe0842323cfb51226313a318c89318a518169fb8c508baf421c93384d324d5166e60a8c61185239bc61c45978e162a622c9c5e90e5e13822c5d36110c2311a2a6cf7d017e3faa260c4c10c61152e009805f161e320464393ad18a1127e300849f17a514b61068347067629b21b9c3730dd251521fbc05f07ee1b22295c5d70921139e39e8d62891b13ec126c0bd049a2562245c48d09160034b7b44cb814a5e2a24fcbe10c023912247c619043110a697d891a882b49ec814849725010ff63fd92dc87eb2e1c634430d8f52168c2d5927885e70984179975b19961c2217ed5d7104509362a584ca848b31245b583fd187908be7bc8bea841302ec0a483e714c507ee6108b57173d05b616a872681ff02ec1f38dc9195d032e3bd852c802704cc097805f0a6a183429a80ff0026154411785310382060402f80cb2eb6068c42981fb02de1554987816d2a060d0c20f87a31c7e2cac104416d84b2160c2d08491070a05b2104c02502da39dc3d482fc82db00944b6922921d2139c91d40cb8a6a03fc0098551045e14c402f819901960ea4a8183b3068a52dc10181b50aaa1e8c52f816c837b06f44b8892282db017c27f85550f4605b471f800d07e906ce1949262819703fca21853500261544298818100be043c4438259001a003c2c185850b0e12442aa84cb02da0eb416d8987089e0c3497980cb1082289c37f81bc8197032c666888e82db017c17192c909fd03fe07f805f134503fe009822f02da5d6c1be894113ba05c421f8535008a14c402f82e3057a04044f28269119606d40d9860504ee03fc3258a431a5e0ae42ca831113061b2c0ee80db095232f46108e271ac22fdc5f6899f115d05b629a80130aa208bc298805f021e09140d1885303f605b40b785550eda082420a82db083e115471f830b04f644943fa89c9179232f4af994248413004c117824500be13fc2aa81fb10a627ac29a87a3041210641a6974117c90826009822f048a017c27f855510a614d429887a307f227ac0d1804503020b8cba084290412299456a864b142509160cc8013008a08bc092824d002e0912126c24d089e0b941718211057a09a430242458026066409288cb0a6a4a442a8853100be006427f84df091e10ec1d9844f08b21ac452f830b0aaa194406d8245182d123e02f84ff0026066409288cb0a6a01142a8853107eb017c17282e32e821ac42478b5507ea297a247c01900be041407f82b90b2a18b474883f58aaa1e8a1adc7672fb10d663d482fd24f216ac93b42fd8b46169493d42198b56190c97c92e4831b198424f40cb984232f46508cb9177e032c648412196ce101c62240cb94b627b2009c12f031a004c1038121278d004e09980cb043206349e3816d199608bc40b801300be0d441a585bb19b90866117818d2eb6032c29a8531002602240c6805f021e1834a2180450b2e027417e82db141608645ee860112a6450487389c304090bf602f822f1d9a0b8a065c22f0a6a14c4009818d0302) (q (ReplayFast.packedGroup 6 0x174c7014817825e480499d85a10b064cf490886f31fda484c40b92010086038405a9209099e3b7a40bc49b07660ea417682e30cf60af403a9177131e0a020cac1db060e065448646f3a65e484c0208eb70de61fee09380e10ff328649b147f5936e4372379d0dd24024e5490885a3008251dc8fa9069017e072c37988d90f9a21ac0019441021e1254bab92048de74374020947723ea41a40e5920100764e549088eb704b601c42c281e117ae1bcc3fa82b918f604c404847f591965082379c071017e168c8fa91af2fea028c37992ff0a0a1cc42fa91510266078a3e4c0a310421f2446b957701aa1014be040bd817a2cca346c68d0a551f8e6078c15184630745568b1515f51f1e23789091b611ea601d803720791e8e6918eb08ef7260478c96e321d51c0e38196268ef3508404d4771ad66583a3b6c3c927091d96025828706f11cf632592c88e5f1494332472ba1aa133c8684727820a0b9a37dd2c91cd219dc5258e408def00d46e995a28de755eca4e97c08d6f2ab460a807d173d1a0e1038ec68cf3104c0df4663944603fc675465b880e01c232cc0130775191e3668c3288732e4c4fb439f8b0e160c379438782660104bab4381995e0c4400f810c85e31a445fa418f8d7e34020b3c01305d901c65b8816715ae004c54d822500e22ddc99688bb0caa063c0b38ad700260bc454d418f873e2dcc0c782dd16c90bc63418b4a80e30e7c5b9816715ae004c54d822500e225ec5a582f1031e2d9416e8b5d01de19845ba92951176195433c418f969633bc1d0818f16e90bc65a5816715ae2d841788e6d16ca0e1c67742f196c22d2c1cf8b7302ce2b5c5af838119de2d941788b750cc62da2178c16715ae08c421d8b4b16c22d7c1c0879900e20ee484982dd082e2d7429e82f116c50e7e1cf8731031e2dd40b38ad700262a6c11293731182217c45d88e712fa25e45a58da7162217cc5b297250dee198c73686590cb616ac98586b716bd0e7e5bb818f16ea059c56b8013153608949b988bb11ce2d2c588863916d1063e21c8167831e2dcc5b8808f16ee1e1c1108b4b02ce2d941cf885d117a4dca0b3c18f16e62dc40478b7702ce191c5b4416785b62d740c78b73011e2ddc5b882210cbe059a219c787086625fa0c7c05f15362dc40478b770f0e08842b888bb0caa2d2c03c8a0916ca0b740c744a187be10b2047cb7104422d2c5b3807f011e017c54d84a116ea1e341d2960f28da17fe45d81ed28651286250852f16d912865b88b4b09422d9c11085ff0fca22e42b5466194fa167c4c544a1811e2d2c038897b07320e345af8b6114fe167c53e408f96962d9c03f8b710e620884038897d12f22dcc3c8895113ce17d49b98b5d117222ec46087e510f6229c32a88e710be5614250839f16c22d940478b750dc20b6c530852f15362dbc5b6971f022e5c940b284790b5a135432c84b12615023e5b8822116964dcc5b388b90fca56145b089e708ea06043778661011e2db2330cb4b074a2dc43c682212df2570c2f980790cc11b8e353813d14811b06a83843383da53d21cfc39f086517fe0b28b2687470e8c5ad418fa5462d7203bc21d00f61e3c1d194bd2a6d01c65b8807716e619b45b5805f153601c45ba8b670f1a17fc765407780e22dd45b386572e2a23ac45e8077153650045b8407780e22dd45b385f10cae004c56b818f16ca087c1d18076831f1b040388b750cae2d9cb8a88e511fe17c43c5801315ae595c5b0881b0fca2d2c03f83a5053e2d3c4aa818f04c22db419e8d9116bd1b060388b750cae2d9cb8a88e511fe004c56b86fb169517fe03e8b4a80e301c421cc53515ad01c65b885ff0a022dcc21c80711535140602f866d0a0117fe5b885ff16e619b43608b6a8bff088432b971716cd10e65a5805f16e61e4432b8b672c1a17d47534167adb62da2038c2210f22195c4be897928025c4c45a88bb1182209c446865511ce1a1c2d186e302ce2d7433b8b6b1d96538c9de94b300e2134c0528c8d0f8e03520b3c5a30442156c21c80ef122e4dd4a1d811b0096171c30c802b014601ec2ff88cf255a1e9405594ef02ce1fe2371c8bb0caa01e4a42934516ba19dc5b546c180be2a6c3c68ecb00f22d2a331c66316e6004c54d82250f1a1b042b8466380262a6c1128b4b0be6191c5bb8e6d16be0e6c33146c1969622ec32a80131536089416e868396ba03bc33cc11b00fa2d9a331d6f90a622db2323c64715361e1c11285711176239c31c86830bc62d2c5888b752126262c56b8b6100f20e34b3846478c72191c54d822507f2504c3ae97d28c8f004c56b822100be2dcc16d86468cc32dcc02f8a9a8c8f24fc5ae46298026017c70d406d8026017c5728bb317422ec40b1806c89ff004c02f84fe8c0353ac314458b96362f6c57883951781141601b8505291d152e1718cb32f7114ee2f08cf489ff2bec5cf8c1517fe307c4a88c1c8913088424444eb8bca1b02228c7d5022d0fde2e994e886f300bc99142c19d8a13fa15ac3292b6d0ac616682b325e5018e293806285333a5c134c05f12c1082e0d09420812b1a446f840198022006404a41e387660262086c055021906f603d8b48836b0da413e41398dc63202066c1390aaa017c0668139025e0784ae781b9037a0e9c17187a303c60d040da8bd70456540c009820b05660de429b420b8026) (ReplayFast.packedGroup 6 0x18618a85ed100e1eac4028833255a0a5401785a906fa3a3c745817900c245a42e3849329de5c9c7ac85fd02c60874368878b0cbe03bc9ba882b105e20b441f81f30ec60d740a186ad07aa0c0a030c3150bda2014419806104c205e418a85ed100e1eac40687c1100a21bc14a802f0b524a848e68c8d272e34e469f9435112220fca8d8bcc82f30c542f68805106616a41ba9517239a45a4950831500c30d4c1b091ab06024752003c06122ee001c89d8179050a0a1c14491e71fda26b49084179a402001c89d8573242616bc30f880d0f9a1f041fb810f026604bc7f6906903fa02fc90281792c72393c8d743f7800e44ec900803d0ae6484c2d7861f1012235c40687cd100a4b0c1fb906912ea35b490488171fda207490284952422223e34e89a32841207630f880525860fdc83480072276480401e880d0f9a202446b8573242616bc6b69209017e393c27691af0a0619ec97f48178936125c90892050d3a32d21fbc0072276480401e85732426187c406886b102e003401f8fed07ee592490443f7800e44ec900803d0ae6484c2d7861f101a21ac238849b092e48441fb9204902f4804003913b0ae6484c2d7861f1012235c40292c32bb646bcbcb9209099e5f9cbf795b08ae71a642b990690c9704bc2844573a402192c08785728c97205c908881d1fda030c30f880d0f9a1f040fe8179240a367400b83f68ae701848bb92010c9646bc003913b102e484440e8fed009615cc15e9480903b1a6430f8805255a01848bb8133139a4814bca8e18902f1a6430f880d10d624647f6881582661422325c0c30c3e20344358805255a01848bb8db72422192c8f3820b1fda3d9c7ac8bbb057a56fa325c699000e0df4325930f06922e7a325c37d000e1a6498783168c3f001c89d8945240117563fc92f488db01941fb41fd809a125cbc44179a0d2001c89d920917762812030c46d24220184306846d0d3a4842030c46d24221c340308fed000e44ec8f382910c9501860308d4920d101868f38061059a46bc15e81fd1fda01640bc861f242505e62369211275604cc2ea8693279a0bb4054817883fb11b4908806105aa3adcab9881103fa484c34980a883fb11b490880bf03f91f160e08de08de70d345cf446d800e44ec3798fed052a11b45d3461f8c3e4bb2379c0072276082c8f3829323ce001c89d864ba1ba0d3472c461f800e44ec01f906921ba0cc49b6451f903a565a050c8a903e6028428f44c58b520a547588499098909062d484c52c65018630f824105c601847f6944d197e160c2c683ad19fd187e03094211fd901860309211000e44ecae692051d6239c4403810f0f560184908800722760a542d495cd240a0b9c24c8a2884cb1b849f3406180c241a434e89b4841f036cb9a4061a89601841078fed0baa09f475b81fd017e484c34993cd0c3e09920fec5d50c9609f4a2581fd00c20994ab9464b800e44ec3259213005e0b3440a91af10464afc05187cd10d62014068969f00fa566c90041fd925e001c89d864b242600bc087800722761bcc0fe80d10f8a4afc40a8cb301b5205615e82cd11251bce05280a311f24822325c5d50d26333a003c6f3000e095c83440078de64b3440a9201000e479c90885a7111e3fb414b849b102e3d9c86e886d03121f0c26b8d1d008e4814bd085df2542573408e92ef0c95223e379932e902b030c900881509aa2eec90985bb0c46346a40bc00723ce4804034881522ee026c4d884d5261e484a40ac00723ea205c40a8e4d00e2223c83481cb21b9223e3798256902b1bcc00391e7102e4cbc40a89410709205e3798817259a484240bc6f3265e3fb41719201000e126c40b867b01360b3412b9443235e41a457b9212902f001c8f386f3265e3fb414b92010936169c12b944305da41a486e9213021e062405f96248feb010497646f3911e481446787f51fda1bcc909881720d202fc00391e7122648442d18297093217149008f6709ae3bec89a8181179a1bbc9778536922748042dc888f240a205c83487f51fda1bcc90980bf000e479c2d68497121221b43e190dd092e3474145957122ed223e3fa8fed0de6484c40b9069017e001c8f3888f22ee480404d89b1242224362dc974a911f001c44748f9938a46ba467c7f51fda001c026804b240a45dc447d2a125de39023fac7f5272a48423fac6f32426010440b9069017e001c8f3825b2402160c3fa8863257e223c8bb944d05620af4449d597235d223e14681332eae2e9c24a9204902f04bc00394090695024e02d80928de71a64003930f0695001e00386f324223adc40b805f0c3d205e4b080068de71bcc1a291f521ba001c1058fed27fa41a40e592010936169c14c91af014601c440b8877821e258240bd20120d2082c7f6896117e6573c71d8bba8de7510c003c6f31fda001c40b92112402125c43b4817800e1bcc7f6846d89364802003c00723ea11b4bbd921088db484c00391f5054a41a405f86f31fda168c9008cb312120af443192bf255a565c7ac91af056245da003c00708da095a003d0dd08da1bcc7f6921320d202fc0e592010b5a14144848007014a028c4319209235e4ab44e292cd25e645dc90882bd051e5452236d20121ba0d148fa881720d2072c90983150de63fb4236849b092e484443bc853240911b62d680bf21ba11b428248538b72)))) (q (q (ReplayFast.packedGroup 6 0x4bc81e910302663e8404a911509360a54403858500ea35e432880a9035a04d45f384d106e2443c16a80e686e30df400991031c1e1344887874d05825bfc40f89630bda0dc41c14807a20601d432795470c4629aa3fdc0750a111a5688184df09da443c26895b086f35d2c88443198b522224961880f11aa3d2c2fa9306815316a40d680a9221212641bc41d98c0642ea03ac07521960c640ec903c86331a6488b83191f42440c33d8af7093622a20ecc1d921621a6488b910306323e84018869500be19ec99e8043222a224424d8a1b284e171485d9109105e57320ecc699222e01d48658619220616b434a83191f4219ecbf5894509aa201c34e903d0f564454b7781d9035901d618c8fa10cf61a7488a80750ff642c203ad10306323e8434e911509361a6488b85ad00621a5433d82b1217601d4a1382bd09aa293481e47fb835a1314bd0910883b344240ec95cc8de70ac4865469591520c647d08295052e0a3c85890bb21d61a6488b83191f4219ec15891032196126c57b827320791a3601f975686330c642b3d1030ace078c96d90b08acf223c88a81e321620a4c10590ea8633017c88185672212016c8ac97570ff6243c26a91170d2a0c622b3c1e32162440c44791150b5219ec24a8567105a5bba2b3c88f222a078c858805f0526512487543199c1e1344887826f0c4613b4aba868c83b322a402f867b131e038c16e89a711260b4c7078e3903b2074c7d082cd052a091c337867b098a44242ef92a12c02159c18c86f291273e841238893222a0a54262910925425ca45cf80db06c20caa449c9d1166a43ac1a8876b072520be02f8d2b0cde20bc4498f072161224e417805f134e3e840d688a8905f20bc858805f134e3e8444988a98d3a4452417c2cd2196017c4d38fa10cf64cec99e93fd2206168488a9117093600c44174893852a2ea21bcc295009a00bc1bc8251264e524c262821d100a1e2c6b9978c84ff016497640a9af42432cae682bd04fe3e8405491151d62201495f89072b5e443a13fc0a9222a177c70a869902661bfc29980988153383c34980a926b609fc408482d91a621acab341e3a20620b44479115008204cc176932f2eae5e140f19109217643ac24a828d174d224626a84cf207a5e5c887482f8c3218fa3d4c6190f5218fa416c04100be5d5c88489a5111e44549cf91172206125497a903d09aa315a3fdc03f20791f06097978484e7010c0979797221e4cf488a93fd222e0c348818e0f04e619ec3fd8fa10936133c30b97dc84e7010c0979797221e4cf488a93fd222e440c17382bd0f82126c13947c184ae04bc17683b328423e82139c4cf2c0a218c13992bf21760ac448390ca84e7218c95680310b8e012c14794270cf65e541394765816a09d6021931e835b42ec881828f0b8e012c0178f4b100a4ab413a88070f5620343e085a909363b5404297c30eca1e2c0d6464b8d32192a18cc36706da43ac18c8006903b0134ad2956c80af5bcc9bb805500ae0c1a40bd2ef1462589a3dfc9d1144d166e2cd8c5e8e4f1eec98d8e530ed21c9a3ddc98505d91d8e01b8f6e8e9300ec0ad937b2601194e6c78d9a840707fc10187488c3f004c1e245ed8f360fda249c05f0d9204d431280b7057110e62d886c687ef08cc22d43d59c9244721cfc5e908710d9618a8e0506550d561a1932e831f1ddc3b78767001a00440c7433994aa02da0dac76f0ece158c0da42a58ece0d9421e41799d920b9a032c78f07425872030c6210ca500061fb8065218a01848da91db00be124c016800122d2012c087828f067202143e1886d13424712040c05f2c690186862800122d2043c04087bf0fba062418a8061025e416c73c91bc80c300048b48061225a043c0328345068646d48ed91ab218a0d5404096b713390196030912d00ca4b348eb4065800245a40258061225a043c1478257238a416c2d3849b2bca510c26a91d880030184896805f0bda43148e2849b00ca46f4030912d00020a9412b91b523b60d0c0c4847b235500068e2849b0b4e01948de803100c244b4009810f20b6476c23888631066000414b91b51df2113c1a283bb073e05e2000c5a7093600c4238886d0f86218c4198ea303fa000402391cd0312177c95091b51a4205e61a9899d23550196032905b238a0184896805f02f20f548eb90c50936072c8ed899b235607961a08361146905e6032905b238a0184896805f236a43140e5832d02f207942f6d1d70ae716e44ea41e5a18a06244e74179893607948eb4065a38a018489693fd23b216b402192b7110e475c18a91db12321cec43488df0d8e15dc35386f523560d048da4061a38a01848e68065092e0fda032c3f700ca0a4414a91b513a2475a032c061239a01342da810f264d01862b98c5700c245a4097905b00be09fc03281788ae70fdc02f849b23ae58d48ea91b5218a0576148833102b905e674684d523b235e432884910a4a207a030c13304c23f54030817923b5018602f8061092758d48eb40619faa018419cc49b238901868ed85b31faa0a1c017804b0026043c04280612a2e1eec19c92ad237a32941a9896487ef04cc7ea43d58b724b349dc93d283cb01a41be85b906ea431437791db0b6207948ea43758c1a19ac04d4253866a15b20bcd1b5021e05e440687c122d2020486241798b6600bc199829104a5) (q (ReplayFast.packedGroup 6 0x322233ac60f188230c4a9a82ef2e8919969b08c85190230fc38b87850e7e238cb8f466385b6004c02f8b0d0c7f2c3c57c96d90dcd168603f8399119101b616d805f021e0c245d88bb30b421e44b068e65116e25ac9a884ff00da392cbdc83f9082e01c45d1815125b101b6087830906fa0ebc036815109e71554038420580be19446bc8ccf0c6604cc16d85a1040a113c210944309fe4494ae689ba840b13cc10245a180be043c1848bb1173a2d645d9420580be35e46678027025e04cc16d810f0bde289c42080a30c7e602431186750b4216ec7d9820514d118fe02f86511af2333caee86810b762f2c27f44f389e608cc02f86512746004c21d87410b2e207a312c2db0c4918a627f852d0c4b18a45d4429d871a098c14e44e5a66e1d4c9a144938f4e252cbff8f3e8823237c48f41578926133c269815721190e8e1a9899c82af124c26792790926133c272861721fe0cf4312900f1bc207040ef924926e21cec406880b10121f7c46f885111ae055c2bb8411074655aa312d0ff0c4a1a9493a4625807218fc0ef86248c7f04a407146258d1249222ffc0b32631166609e86a72569139624984cf22a643fc186c493099e134c84686c3249213942cc9227065a29d4021804f24f20c3439d80e315fa34ac10385ff201e1f0439345ff81c6070401684ad24e916669248a75238e49e42b3844923f9159e19d813d0d4e4aaa272c4cf09a604bc84644938926425c319899e89af1a3c2844493825e038c943926f03be49540e0910b007616b419d873b095a4a0a220d2dd1146203c47d442b8026017ca8442038402080a1f5c5ad2fcd0f9e2d396ee8693042c39e42a58eea0d2208ec7770549017602e811c87071ddc341430d8c660c321bdc93915950de62318d50804f017c0134227844e2b6c0098cd686e316b431f43498d660faa184cae500262a8216ad0412a8e41b215bc0b7056d09ce2ff9506848b01e4a6d95068213186408440bb9eea3df41948f8e80cf01c46478aa0804f02ec13982db0026009c1e283c3059a0b44220853702fa0dec2494027848a264c74b827301760b3408084410026090c29b96270c9604cc09a82c11cce27dc16a8067055e009a122c27301760b340098a471d2e09cc12280bb05b6004c16a831706922b9a16ac01301760b6c1398915132618945fa8d79048a19441688441194e1d0c37685290a4a04c40128bd284e709cc3288797048a02ec16d84410c4a3a5c5fa92931456099416a80130c4a04cc09a8ba70612199404680248613329c1f38349062e38aa16ac65104e618945fa82650f2e4a4c05d8441002634bc09a833884e7091405d82db06fa11da122c65101760b341688441026609143a08272848b02ec16d82d5061218cc0098adb08820b44166938f06e20914697800f273e04cc328860d0e9a33f21b8c013301210ac24943098176110416882cd0ca204cc391827305b6004c18483c3078a0c1420d8299069d0c2605d844105a20b3432881330e4609cc3068e97224909ce312824310221c2c89285bb0b3102ee32886250e9a0dc421f82b728fa33ac05d966f06120de4312969504e50de63a685ed05c50dc63a68625056e33ac00f83712b121d3400989931b5a14dc18785bb15d21c141a84371ab12189415b801f0e9a33ac00989930a5e36b418785bb15d20d4429480b704660f0a16ac5550ca109ce09a866283c7107c33c41d982361f6449241bd837a3caa055ca5922a502a61d98b0480eb440c054911700ea383c05584d5099e40f48879329016a5754ade8fa101f644240ec9115102218320ecc0a9222e440c3b290b1052a5ba207dc4ed058102ae0ec90b1015603ec15890ba81f7076485885671f4202a488b910301f644542dc81e305aa2e9a0f1c1d92162440c05491170ace3e8407d91150b7201d424b83788157076485885671f42440c054911700ea432c05590bb01f644542dc82d50c12174c8848497174d03ee02580310b5a3d9c24d828f0b8e218ca1395e509ae44d4956867f043a359c65240ab83b242c42b38fa1220601d42b991151ece126c431886f258603ec0f19109009a171469c80ab2ad9078ead786032fca443a07dc5671f42440c03a81d9216215cc88a8f6710c64b0c130829701f643ac88482730c061a5481e40fba20602a488b85ad092e242443388d710c621bc95f861908be0a5c2e28d392ada43aca3c82730da640f43d49597271219fc07d97c0815702a488b91030b5a242443388d710da1f0c431803108be38447068a1b226a021426b867f0cfa1b3c078821d02ca35cc4d890bb03c6185c15d86f328f202ac389938283c702a488b910308be38348878897138a432c30c80aa83b3076412391030ace3e8405480750936125c88a91090ba64b6c148860d0c1258dc87541d98ace3e840ec911500ea58d4875829117cd076688181ad852a126caa340e789da56ea054c0a901ce4ff481e40e781ce02a40f18fa10b7606b416a911510ee076216ac07513aa274485d828b21d5076688181e31f4200c47b3828f10da42ec3e782b11e7e432a0d6c0e70152078c7d085bb047e440c03a8e0f1d2e35e4aee864f2196018431184e5221e44542d3849b1ece218c43692c30f8656c426f81ad021e140a0d6d1032bca07f402581d92211039e05485bb220601d4268864f0c46443a054d0b10ff6) (ReplayFast.packedGroup 6 0x2444bde804903e5166601685988bf717ec15a45d5809a37f22d0c8330569152e30b80a526de5274be344ff99de2e22069d2e510d2237c4318833027a1a9c4ce82b52aba15b421c8783042a034c6c5912e86af04f411e883b0016267402683532542490a0c3c3450286492c926834123d21a9c11e861708c6061c1ab930a89d70f1c07243578b8e171426f9185038b180c92140cf8936249a035c7e10f9e054c005806b019d021601d81cb038a072484c909f1f1e372c7b3849b10c621b443392bf255a1f0c46b8f4f20be0ac482a828f009654546528357151e02121fec13f07f9139635393fa891300cc016803b1f05019611186d100c9103e78d89052cad0f3e2d585b124950c0e39d85ab137d086607c857d04310b660e58033027a1a9c1e48e2302b50ace4af856724e10ab62d8813d0d4e325a134d0091ffa266c7ef414384d24e7c00685bb05322584aee82e500da1b245198ae8812f1ec404b40058286001414c85bb273e00341da82e30756258434c812514920b646bc8280832b16ec0afc6231b41001603a80050682436c3538143076e50847cf89d10dde0c548808a712e1d047e058811f15f9050e159804304b6160c0ca80051c0e274410580cd2f2e4434880845f0606030c03a91130b4a0d0486d86a7047a3e7c704834521ea0c5457e8a7501c603840af82072c0243243dd97f5013a42e41e4861d0766171c1478b79118a2bac0a188211c3a0ab2181c195000a381c4e8820b019a0acc02191131f3e4cec2c18a71154e0a3c85c960115f90ace0028195207601d44e891130b4a082c7cf8345068244045388303079e0acc85c85c7051e103c3e38a4510c619ec95695c105cd103e1f88a6e879f065410589d1000a29c47cf8341068a0c5403a91010056025c87a90db21920f2403a886310664c348884303832a082c4e880051c0e03320cac2e5053216ec4b0805f0026292403683c30d920da457440e594ba4cea002c075062a001439d81950606039407cc5ab0d8e4f9448d40e5868203948178075000a03e44af902c81f30d0407c834507e10c0e18180f9000a01d41a28341079e0fc66c297b1271d0f3e4af90c286070d04868419580ea0d0435386a521ad03e60728075000a1cec2d58633068229b407c857d0d4e190c81790d521a2236401b886b2c9103e631980e514da01d4002873b0b560c5436388f711e621ac46b86430c2e40dc48d90fa81cb4cf43b2804300ea001439d85ab06820c540ca81570e5608f435380f9016629d499d80e500be16140e09321078e10742078bb7140e322442786351ed103e6353873b0b560c5418190fb21864ae41e480f9079e235447784eb2ad50c0e267895f218906563b2804300ea001439d85ab06820c54272830309125f041f888d511b2376c86892bf258621ac7b38f9321aa241cad8813309fe0af426f94f1021a07540ca44ff82661fe2244d0bd218a122486144e580860d0499d80b118de161471e932089131a9c39d85ab0f5a0aea1f8c73b0b561864be088d501f34afc41980f88607436488590c70792280207cc6a7193900161a2800501f205063b290f0822318bc6cf932081f30d1407c8f97000a010c08892b721da126c879411181f2001403a83450682433c353823d0c2e118c7cb80430b564adc87690f30d8a133cb02837125fa218c33d87311006179c73240f9868a379c093800584160012028c05b25d900161a2800521d9002623080f8800b0d14819800921823e5c03a8341219e00141e983d1014616ac26a8de51bd204440288bf28223126c24440518226044405185ab09aa117c30c802b0d4e08f448492fd0a0a0dc44318737039e344495f87ed2b2e209c3db88c72906245c02887b880130d148198f97005601d42d582a1001243b426a8005056242d49c7958f21e20af430b80a50282043c089830325fa1b642824303893646a41f890f2828357442444009868a0f1c8768005868a40cc7cb80750682433c3538de51bd20c5426a891b10c621b441987cf060600240a080050286523c088811329a912264e890f2853b1b1c9f28918824f049c2ea4233881a01c2108d65f105508163848156811f289c264833b14d101b616082db00be01b414e8233011e4e8c3cd8125025e0b6c009843b040a12241da83af0e0a20c427284ff04222954712862889ff1e6c119808f2746122416d8205025e1d3c38f81930e0a0ed4126862889cb14bc244c2050466023c9d189d1024a04cc16d8013087614dc06683c102fa08443cd8cab032651ac64d420580da0b6c3198204811f01b404782db00be0a764b682058026017c62d8b0318ba2d64603408f87f201b416d801300be152c210841718b630e45818c1518ba023c0d381510f2224a2036c2050c4a04bc09982db0026017c03695730dfe12246418bb1161a0e9403f829d2c9e13b4b48448980da0b6c02f810f09ca0c245ce8bb309122ed2272c05f00da1bfcab982050c4a04bc09982db002618fc2d0807f2c9e03ecb48406d85b601b427f837d075e18fc14ec01300be32046058b0d185e17d403f829d1032206c413883d11ca139231fc05f0b4208842b588b90fca56146728c008b43004c02f863e89ff1894102806d0f3e04bc09982db00be392c1fc86630b4213fcb9e976f082601c410a86650ad622e445a87e5108e561433a8c0d12a2))) (q (ReplayFast.packedGroup 6 0x3c041e786a7027a08f40e081c7015a031c1a3811101f61cc49288497091d044601680fb0aae494492e8539009a2b7496e40ad88be1a9c016813d25ca15b44318869030620cc46f82b52aba1b1c3c18624812f0d140a180971dfa3c0405f86a7000a03dc016813d04160c5492583cf08be02b49308d2d053a24644cd847b2e421e0c4318185030620cc31282b4815b0d140a18097267a420a053c85324a1025e18a8345000a02fc04b80f710a64cf46d1907b20fa125c0534097822207042d580bf000a03dc1058345062a0df404b80ad04e2126c069c0d301f60c32056c315068a001410580bf01ee04440e0809720f6076c30c8345249216ac05f86a7000a03dc016813d047a1d949228463015a09a48c28e4106ae491c28b81e8812f16ac353823d144e025c1389249248601342e2848109be0b02138c02d014e505c77940978d4e00b430c81db012e029c31b97911de5076e83d843b2375047e30c91ba814f16ac353802d012e2684b9087370e66218c05388648223044430c81db068a047c99e907a823f16ac088861903b602fc353800501ee00b409e823d068a013c83d924900861d949228463015a09a48c28357100216fcb00811e84d3118c05694d283e713b49a441db8b5602fc353800501ee04f411e8345062a117c459899b0e921f6c3ef849b092e200c47b85bf2aba1bbca56815701f6493a0e8c0fb1dd904462d580bf0d4e001407b802d027a0d1418a837d03a2266c9fd8749092e10dc26781111cfa3bb47278ee883a3001407b802d017e04f418a815b0fb620cc15a83c7068a41ec07291ba822316ac353802d027a08f422f89bd1166266c9fd87490e6e1ccc3ed87dd0fbe126c31b88330b0223dc15a86d72aba0bfc37e85c911fa20f44238dec81ef001405f813d0416050c1a28341062a0df428c841d201235646aa83cf1ffa03dc150809f1f02044421d90010382159a04fc03b08be1a9c09e84d501f2246c2b687490e6e1ccc4318869042a070c41988df133a0ad4aae816328fe1b44425884d109220fc0f988cd06be027c309827081ef082c1a2841d1ffa1464804800500760c5405f86a708be050c1e78d551ab204f411e837d1f9e18640ed92e50ada1d24431886910ce085495f88331006237c46b899d056a1b1caae816307a60f4439b826903a25ef497f959701ee344449542698dae1fc43f6883f118e17241af41db8a320d1420e820b1f9e18647fe9009000a02fc0a183cf068213542678f812002010c801942f20123ff422f86a71aae08f40e081db03aa09a445987db1132200cab285bf0a2e11e45448ffe819b017c30680cc883b146400280bf04160d141a08315083a10e4809843f0af6407c2e084d50eca3e3a2e0c20b068a001405f8519083a10e418a9013027a0d0421f85ad0e9115ee2d6813d0acf133c3a4443f8872072c7c781c11fb60f248098043087d10e618a86a70b561cec6d5803b137a257c10c843903823dec47b804310d65924a178fd4883b146400280bf027a082c18a8567202616b420e8f8f03960b1220ec20b1afe14641a080e5267629d421d933d0b06161402f841d1cbe25b418396190991159e28c80bf062a1a9c2d5873b0ace23bc36345678a3202fc1058005062a20cc44c82b5078e03942b38f831a6240322b3c73b0d4e10e407c88f311ae0aec7c38d850a724b747c44519817e082c0a18005068a40a480390110ace3f6428c88b30fb61f74419889910d20ad497283c701ca139c6c2853925ba408a2b3c143041640a40029011017e0d14803831507920b6415a8f8d1072010c3ef88b30382159ca17901c8a3307040e5843b1f1912b62699306891f00ec04b443f816250bc1f7901f099e30ea21dc04327a90b1626a8748843300cc0e586e2817f27441a0820b0286001418a80bf241e3fac8ff80070b4a2464431889910da1f8443488df241a00b409f857925c645ac29c8518817f0d0400382c50e76082c0a18005062a02fc7f48eaf23fa00b421d86ef019a10fc83384d5043110fe8fe80070e7616ac0218a75235a123c18680b501be0704256920a887747f47e38577092e23dc901886b01f60c3497240bf8682001c162820b0286001418a80bf1fc210ec09780431fc200ec003873b0b5629d47e5848f099e3f9405a80df038212b47f3443b8e763df42a68218817f001401680bf0682001c162873b0b56001418a91fb1a6212b43e29062817f00141a08007058a1cec18a849b1f8e1bbc05f820b0286103e00980cd087610fc1e140bf858a0d040038005005a0c5424d85ab08e221943d5873b053a15ec43388d71f8e1a942be840f0be618ec05f84cf240e1d94832440f8bfa0bee33d8508858b0d04003820b028600141a2837d23e647c47ef8e9f23d2126c162840f0dde033417d85c70b8a17ac8b891eb25420e9c5c742fb8d6a47a424d802d23e616ac238886308be51e48d38a7507e20ac41a391ed22e2185c11c82fa881f0c5424d802d0b5611c443488df26d247ba162c20b06820d147ef8007028647cc2d591f1062a0a7435291ee814f266c23d821510660ad40d3899d0d4e04f411e803b08be0b141ec86191006012420785c11255012602480a70f490b16368843702c604f411e803b08be212c4268849107e23fc0f988cd178a595c07a85c10cfa184c16286668c4b069caa187f7253e) (q (ReplayFast.packedGroup 6 0x2407b831500d5021600480bf02860f1c1e480e5239101ae021802d027a1f6c0ad81c108764724a1782b2803702fc00186a70012001407b802d027a08f41058143062a0d6400d806b0396021493b82d902b647243ed886f014e49ac230804d0b8a34e46fe880309be12d43229270814f001400481cb000603dc01680bf027a08f40a1831505b213940ad91c906a61f7472792a124e2465423180a500961eba042c06b039604f4493874905b228fc24d840b1c9e4772035c6a7005a04f484e908f0936249c23880810392218c39c87f70b41006e00480030e76050c1ac80bf0416001418a837d0036086439d86a7211a123c4de80d31081006e00480030e76050c1ac80bf0d4e03dc0028315003601ac040895f20b1020624d848e80d71cec10c401b82860d640358315000a000c004873b017e072c2fd83c7137a1a9c07b802d027a08f41a2834107e20ac4ac782bd0036012c2e3828f2a2a2664409813711860274b8e401b8036152c8c8406b8012000c0a18359017e001407b831506fa1cec353813d0d8e0a7447788f31066235c4ce82b50796422c44c86a7047a11942bc95650a72361484486172ad6200c33f8d110b8e15d2001c009000a03dc05f813d02860c54001808113a24a3485081cb00d649ea040c00302861f1400280f7017e04f418a927b267a4a34035c359019d000e001876506820d1400183f10012001407b80bf02860c544e8835901f601ac82f909f212a0f2430c85c51bb2426a035c0fb005a04f40e582c5047a472c93683c90c32028c9c48461009a532a001c9d10006002400280f7005a02fc09e823d068a0d04035804314ea4cec2c182e5016203846958afd07de027405781992c021eec1da83a700c60de40428a550a2e0202042c3c9184a2ac457f8ba3187e54e46214081a3be20748e9406b8286000c07b820d06fa2adc6348ba919de01e40548c46800704bc05381430102043c004800501ee02fc105806b0006021407d820c810b0d6407d8084800700140a180bf01ee00240878081014e04f4035831506b2000c067909e8007043c016837d09aa000c3e587cf0fba21b40a9890900fe01b459c406b805a49e484881cb0eda472c158806b1b862ea2053c1430416020420783b50992025e1be8bea80d7393c106404f8b72398a004c009068a082c4e886e90286499492685ad000a02fc09e8315009e1354267908524b2010c05a812f01be0704493404f80120d144e89263249a117c00280f7005a02fc09e823d1ece218c0279085008601ac929804d0f4a027498f406b868a002407b89d124c6082c374806b231a0a3c5f3406b868a002407b924d13a2498c7b38863106602fc18a92a106a60c0492f404f868a002492680f713a2498c7b3886304161ba422f8005005a02fc09e823d06820df4027804b009a463492992a1074e337a027d7bd0f4a470405283f124b10026105834500121efc18a8345000a02fc07b809702860f3c05380ad0d4e00b409e823d10a6492407d82c1248a137c2318617014a20d4a69888906ae4612004c315068a001405f80f7012e050c1e780a7015a013c9248853068a0c5400280bf01ee025c0a183cf014e02b49218009009e49242dc86a7005a04f41a0870d07e246ec30c80a308ce19ac8c24009862a0d1400280bf01ee025c0a183cf014e02b4004802d027a08f49228463014a01ac2ea924280d70d1418a8005017e03dc04b8143079e029c056804f10a64922027c009062a0d1400280bf01ee025c0a183cf014e02b4353813d047a0d041e7802d062a013c69e924508c6185c05294d300d646144448801106a171426f81c4809f0f3c016804f01f6490a027c461009a17141f896f12375002618a8345000a02fc07b809702860f3c05380ad0d4e00b409e823d0682002469e80c713a2492407d924308c201342e287b30ffe0fc408f4009862a0d14002820b017e03dc04b8143079e029c056804f0222060400492490e1a03e2004c009068a050c1e780bf0d4e0c5436388ef10de0c541a28005017e03dc04b8143079e029c056802d027a058492280fb248611840268d392f7a137c32291ba82c30c541a28005017e03dc04b8143079e029c0568186822300241a28315000a02fc07b8143079e1662004c0090e620d1418a8005017e03dc04b8143079e029c05681c1005a155c29c83fd248d0026002834502860f3c18a80bf001223bcaae86ef041603dc04b80a7015a060402780f9819a2b32004c345062a02fc0a183cf06820024aae88f10f5603e46c1870d19e503e600280bf106626741a9886f014e1ccc39b8315068a03dc04b8143079e02b4353823d06fa03e48c292a124861184ab685c51006184c2ba40f9851e26ba004c005017e20cc4ce835325864ab41a2831501ee025c0a183cf014e02b40c187330e6e070c0e38ee50d4e00b409e823d0da2002492480f924864a848c28f5902c220d407d924481f321bc2308d390b8a03d440186131255002600280bf106626743688345062a03dc04b8143079e029c05687330e6e3b8477286a7047a0df42f1885312420bfc9218613001102b6353802d027a135448d80f90ada1d2443188690e6e20cc46f899d056a5574138845f093601bcb2b97bd29f1029e04b80f7017e082c0a18005068a0c5492580ad133634b424b80a6815b030c925845f1dfa) (ReplayFast.packedGroup 6 0x468a066c2e501990f361728e6686730b9419c405785ca015a05ec2e5017902de17280b687970b94397438185ca0e021e4c2e50df50e7e1728600873b0b94351438f85ca14aa07fc2e501fd0d5e172839e86a70b944ab420985ca08221a7c2e50b2d0d16172859282db0b940b6434185ca2e6212ec2e504b90c8e1728afc863f0b9452f430d85ca0e3a183c2e50bb10c061728be485ff0b944b142f585ca0c1a16cc2e514210b2e1728e3e858b0b9465742bb85ca3aea15bc2e517210ad61728e2482930b940a441dd85ca0772159c2e51c7109ae172826a855b0b9431342a785ca35c214ec2e51c3d0926172824882630b94098428b85ca344a138c2e50e9509a61728a8484cf0b9456c423d85ca285210cc2e514f5083e172870a84070b9454341fd85ca28920f4c2e51381076e1728902839f0b9440f41c985ca1ef20e3c2e50f010716172877c83870b943b941a585ca1bc20cdc2e512d1061e17285d0830b0b9434d418385ca17a20bbc2e50ac905ce172850c82d30b94270416185ba57320adc2ef010d054e10e947282870504003833b21a23e4c24d90d882830c841918074827b0b94408412bae2e17c435841278b522e5a089c2e5045204aa073c4ed0349039626b84fa81430b94009819d0de1024618f9308810f0d3c001834a802b0054876405d9d362fc200ac0871f2e049c089978505ca039487990a901ce43bc24a80871f2e044c02c812700ba163400a95470526437c05082cd01223662050c0e521e642a407390ef092a01742c68015014243d42d6803d08de218cb9785c508be430430c92fd28f21ae403a401585ca021c7cb811300b2028487a8089099e13548789033007e385c05a8015269205dcac6896280bb0b9407290f301ce43bc2e28495010e3e5c089803d00b2049c05090f50112513402e82bd059a430408f90f1027a1354819803f016a0054662958d145904f605090f50c3200f407290f3010e3e5c08980590b5a117c23795472e5e218c14992bf28f2437c1538d2105ee433a08fc5ad099e4bac48340e7810e3e5c08980a121ea177cae680e70c065e8415e90f109be430426787b481cb021c7cb869d01c9044e0438f9702264e540438f970226010409390f3023e1254bab90ee823f42d487985c7023e021c7cb820b00ea437c37a828d19a5047e08980a121ea133c26a8140822742d4854811f022643cc1449580822742d408990ef023e42a4ab3886310de146c26f81270d3a140a089c11f215200f40438f97014243d42d6805b022643cc09e97c9089a29b42374113810e3e5c08f90a9216a028487a8127051225d4089413d90da203c43192c3023e42a485a80871f2e049c05090f52f5a4e6404c80192eae05cc26f803f206625d441a93ff050a43c418a90df09ee13e40cd814305ca0a9408e869b17c504de431891a823f047c0a990f2823f42a485a8289092a43bc09e92da82271a34819408780d2056c8548087092e126c87790f310a6044c04d813682271a742b94087814243d42d6816120661354484886711ae21b43e78863258621bc0188de51bd2021c8788617014a20d40a283eb057612f428280f10cba044c3c281a90e2a073c3f687f3111a22ac3db88c711ce4ef4a0a851d2ada1a1a043c0a121ea16b40b0903309aa242443388d710da1f3c431886f257e056c85480310946021c85a82b12182565c97f8f3f2f820af4077865f0fde1e14ae682cb21de209c69c88e0810f056c854808721e6047c5d340878096028487a85ad02c240cc26a890910ca1eac43687c310c64ab40ad90a90062021a0b0c15b02c242a2043c28f0b8e252465280872716437c1a981810dde000c1e04161a67a43cc04290df052e2e9a0a0c1412065056e0a990f30936091c0348d15014243d47589547291604f48774153824e50fa0a1c247041d049e05090f5024e04bc81984d521d904f687680a121ea133c07d90f0826f126c24b90f3121a43ba093c1331f2e004c090cb0518ae01fc5d4411f8516001486f411189de0b02050c0a11f2e03e6099896081ef0b9409340a18142192c81940a1812a43cc876849b0b4e117c07b90a90b7600ac06186331bca37a434c815f21e229dc052846f10c621b4432886f255a4b0c3e187ab017e02b415e90df1eb20a5c85a82cd218208ecad884df0c0643bc02683e703fa55b4ae58c8d09c61e943678169014103de04a90f321da126c14a8b2e81cb04cca10860d21260bb2050c21d0f16218c437956d1a723654a8e80a111d5037e23580131605034e0908c14819f0b941668a8d05c6114c22a8203079902fe171806d05cd02c617282b6815b000ca2140a9873a586a053c2f52e210216001825681031004564406f8b4e531a035c73b0fd5006e2da803d04a22034435891a8013099c8594005a59a000e4e880bf0006002400280f7005a0c5400d806b0b561cec3e286e280d7006c0218003017e050c002835900d601bc04e8081056a20e43ef8d448103006c05f80030d4e002407b8143000a0c541e383c901ca477424d8081080a266a037c003000a002407b802d017e04f411e8143062a0214053804b00de20cc4ce82b506a60f2427591d1254245b2037c02d0fb6218c0ac806f1341029e22f813d047a1e943d787db11de20dc156408588be013424b8b0a80d7001400180bf0036021415a88330286))))) (q (q (q (ReplayFast.packedGroup 6 0x32e018803b1a75013e0278da91b0e013c0238dc5007600ac05e8db50aba03ec6d78db925ba505c44d8441092e21c46c68d35022204ccbc28d92817b10ec43f9648809f00ac3ab855f0ab603f42d580cb006e1354bc89301017a218c4378f4501f6340c79883bf0a5e14c4027811119aa34144908b3c819705cc01580fd0b5615742af855b1e223c5c23286a50a22228c44d889f104a21c416084ed1e16044472e80cb1b0a2a2c6848e83077e1864acb8581057a16fc13e40cb82e63c4401580fd058213b427881ab0a8e1ca4261854f0abe156c2a880cb1a0634345ca86390192342c02f8ad081973c2c78b8511113223bc44d887111461f84352823f077e14bc0b581f7019614c42dc8def1e3a36f445f8ee515063b0a0b5c1111cba08fc2af81e918ea2cd40b58f1d008255b46af41ab805638a478b85111146203c47d8dee82e700ac07e8561106a221444f85111e2d04462b0855f2c9503f60238f23008e03f479d802b0b6202f407d8f4c81fb011c07e8f650222125c4478d7a8223011c01b802b282e3d6a07ec037009e00aa023c047022237ba023c0fd005616c405e8111008e361a09bd4171e8903f607e8df9022303f4023802b022204dc01981731e22013c796931103a2072c2ae855b18fa154403841738056011c07e81110b4a04dc05e81ab10162214bcd81731d0506ae09b81110b4a02f42ae889f25ba3c5a0b9d3111dca23a414c8e28826f36d409b88852f36365c0afc02712c104de2ae889f25ba36e2088c111012a36fa088c111012a3d22088c111014a3c7434885b70ac21574ace82f12bba1cc4308862104da12fc3778173110a3b0c46f83350aed04462d880bc81fb188c2af855b0d3219444b08e3b0e821d1c08880fd026a31d40b4852918ed02f626897f70971013e24a9304808f04bc34c80c30c66378432887610aba079c0f887570ab6154c687937f15a500ae0158f71008e192c6e54047808e391c05e8f51005606547b84047817a3d440278d8100563dc409b85b704de3dac26480471e8104de05e8f510056057c7b840bd9e52013c6c0802b1ee2134425c888125861a644388863087e3d9c7a089cd1ed5013e0d58dcb0266013c05e8e4100563dc44e98f6b026e3d4479484d10d3202642998cb6817b04dc7a88f290ab639d405e81ab1b9613445f841ab80563dc40948960817b02f4723804f00563dc414489d31ed504de07d804e817b00ac76b8f70809f00ac7b8804f1dae391a027c02b1ee2013c7b581330d221422027cf411e52125423e886f10c6559a023c7a308f900ae01580471ea23ca405e8e470eca372c26a84ed0ac2318a023c0471e5216b4267843b1106219ca208074808f00ac05e8e47009e3dac0238d8109363ca2023c02b017a0e1c723402b9e8200ac0238f6b092a3ca2023c0bd1c8e06ac7a0802b008e360424b8f28808f3d0405e8e470ac2157c020813325da3ca4bc280471cea1734242886f026d00ae05e8e4700563604218886f10c63ca40f98dcb087300dc073427f808209fa218c0410ac2157c23f804725d907ce0158d810ac2157c03a81f310c621bc23f8047089907ce01d81858b5a11c2015c0bd1c8e15842af804d08fe21cc441802b1b963ca421d87651ea100ae2b0855f009a11fc437886300563ca4073c5ad086102f605e8f2901ce372c26a81851e82125c989843e830b039c6e58f29017a16bc0c28975129e0a1c14a8f511cea11b47b5418581ce372c05e802f0ac203ec7a8883525ae222403e97a281cf3ca405e8439100a21bc961843b1ea204bc21f8f4103e613b431584670936039c2818f6b0a4a0612233cf29296210e221fc5610abe013424b847e8877133cbc7443988723dac05e802f0b5e094414889d11db910e675880bd9b0204cc05e943f1ed502f66c084391b963ca426a80bd2d3e0a4c1058edc817b201440692c310d612e4acd8f51092a3d046e080b9017910e679484392f323d4221cc03f025215842ae855f0c2e133c25b888110e25d5c2268f41008e016424285cd1ce910de043835107560f3220ec521189d08461088916868b0f6c9e04277826609da17ec013011909de13b801300da023213bc06d04ed000605180a5000109de17e834505c609e413b8491002614bc2ce42fd85c60af40978125068a017c2c8837d002607041c9855505fa0d441a6836d03b90bf602f86510026043c2b98e13108217bc51f8a690146565c24482fc868b04bc009805f06fa0d14892859d12625fe45eb83432e22096462c86c8868b04bc1be957312625fe40ff95cf2ae61c1c380801307260b8c21282c12e8239a42a88344881715fc16243fda27e13548a141ef8cfe5ab40f786a70fda200c2e18a0285e70bcc04d43f18dea331c4a343e7807e07540d242e585ca02aa040ca9d01022b0a0c8c07b043a22e445d87e50caa06440f6815287af07a410c43d380fe0e6458c43d194f20f4403a8325000d0f461938936879f069c1eb40a181f20282072c3cf12b502ae0558d9a81430f44020813328421fd4050975700aa0f4c2c282c1276203921e9cbb907a3082c1e883d30157194c05543d387a2082c6cd4285850a0f4a1e8c20b13520b92142c2850526468a1e7c3d1050a0a4c82942e5879e0b941e884d507a74584146912687a3411c146903e879f24b426a895a85cb0a14149905309aa) (q (ReplayFast.packedGroup 6 0x262d786f68003438400490e9012a00ac818800921d203e473f8f9521ce00bc01890e509a23d9c431886d25861f3c03590a71d2e42fcad880012fd901ae00490e901f23e5401590310062439426881ac8063169c0159031001243a407c8f95123221b44078195214e0a54ad1402f80121a64874402b8012192c87440098b5a0024818802b1f2a39fc01790e7093606144368867101e235c7ab90a7006202d403590e50cf65f9a035c02b1cfe3e5401790e70936061443192c3001240c404e80b5016643945fe84cf0976137c09785068063002413a9030805f0024818812f287d00ae00489a92061002601790e709aa00dc2d6845f1bbe002424d8f6710c621b44338075257e4ab43e7880f11ae3ac48538031056242fc11d861901462bdc15585cb1e7e5f0410b802a806301a42184009805e439c26a800921ca03ec871849518ad00267ca8133005e439c01883f909aa185c03590e3070e429c073883509be180c00483da81cf135401b92c30632218c073406b814a135401b85ad092a039c282886310da4b0c3e7978b106a05140d484e31ed900be34e88151f2a00c42d6845f0c1a01d401790a70b72173c668825b027a16fc05f8283001e53ac15e90cd164a42fa018c4d521be0e5c0188f9506ca04cc34e94210c1a349c84982eb00d6141c0cb819d05fe4b22035d7c900d643921b2c0311f2a0e5c85384d5006e439c1b2849521c603ec87280a50c2e0c6425d84df0c06002409983dba5ce5f121b2c397214e1354195972e80630e5c85384d5006206b4873403186ca4394018849701f6438a018c4d5072e00c4853436589aa0e5c86f806b8c2e429c03a836500d50e5e86f84d5006e0e5c7ca939521ce0fec073886910ce4cbc46f88d707b50e5e86f84d5006e16b41cb90e70b721a7430686090b9e349c2e990e3092e039c43392b7259a04f43e4800f217e0d2c1f482b8872f135401b85ad07f63d9c4338ba70f920a3c1cb4431a166026c1eb8f5888534bfc452959687f7126c24a8f95070e438a1cbd0b3056242fa018c02f21be32a403a402f88521a74870849721c6174c0178ccf21d100be870849721c616d4123803107f611cc436880f1cae00bc1cb90b32f4242fa1fdc4d507f510a612390e1006210a4874818510da203c68f836507f510a634e930e87f71b0c81843db862a0c0c03a43d7857a02fa1cbd0a721c200f41e882ef139621b443387cf11ae328c24990310d860caa1b2d0e100ea429c2d9832b07a213541cb90bf07b64e3c872891b014a185c433876311ae0704321873106c90e5e87084d5214e01d42d9832b0c3210a418a873112961e9c0e08b3e8727106c51b435f84c6245c3af835e871f0fecb2e83d685bf1a9c19497208377243c0dd890f0d260b7a1bfc26506fd0dbe2cf813c81a308f4a104001821e000406841fb858201b4ba04137826e066417a868f0d3e04dc0cc82c100be08a416c80431a56018c08582e319660ecc1d6843d01b607ea09bc2290d3e1a3c29882c1026e27ac04d8e4104fa2bbc27d95bd0ac509f68af81a2826f017c4d340cb88a24a52031c36f04ae1a6409b805f00c658dc382870d0f3a243c29a82c109ae2bbc1c782dd2592032c13e438f86fa095c69580e305c632cc4c58555087a036c3f1413780be269c4c7809b18961a7402f898f0f3a04dc4d3809a86df1a741b7879d00be5c4429a8099131e04dc04d436f8f3a017c1da80630582135c57782e325921c14107854505690cfe3878a2b0dc237aa14ec5551d49018e02f898f0d3a0b0427a852f1c82017c346879d071e12442c6809b01c634ac14e8063067e1eec1f49320867f026c1be808704ae036c6ee40638a6a262c03182f4853b1e7414e954102d2017c22789330f760bc617182c782160b0206ec90f058e037216bc68f02d10a763b786df071d0a66227833f12b90a1e02a84fa84fb05a430382b482532afc557812915750436278810c84f3316c0388c3929123182137d52b183909b65568c1d17fe0894755929484a3017c05f423f86de0b5a0a4c135024a05220f9c563269507be1dd82790d9100ae01581ee813f00ac04f41f180564b120f4c02b0ff9079e01587b683a300ac46341ab80ee313a0b9c1e9050105ae1c98535072d01866bc85b7270e018409e413794560a72094c78d15220884a0786d10722058c3c687e5107e23fca89835f1dc62a82088c02517d5032e171850f077502f61ab80da805f00bc143825080af14c4a10404f8d3e05a2023c1870c1500ae02380571e46013c01580bd03be3b9439d855d0ab631f42a98c84817b02f402b804f1bde00ac0218e290aba110478b40bd80ae013c6f780471e4600ac2ae8f1725ba227444c888311de3cbc77285ff1d065e6ca178f1080af013c02b89a9017a02d407d95bd019634ec24b8df481974ca4015855d0196125424b8d751ade04f496e84411136350443885b9022219ac6a340cb81f6011c015855d1e763cc496e8441113238bc47780431e5e35dc77440bd809e26a402b802b0aba04a405e8d691bf2126c7a48f4508824cf471a40bd819602f2094c9a900ae0b040238d7b092e126c79d8f6509ea174cb0c80fd85ea378202bc55f0ab603f409480570a6233da07ec0470056156c065941701fa3cc407d8cf1026e133c7ad40fd8056032ca0b8dff1342218c437843f1add) (ReplayFast.packedGroup 6 0x107c0d88c310722056c0e641b1850e2c3c63589731182217c0458c51048a31e43c688b911fe02a460f88a72cca11d445a88ab044205941f986cd18821da421a855118fe24f4a2881b118e6128c4a681e6856f0e945d941ff850e2c3c1e98bb280f3091463c8287161e539c45c87e50f3e059462081ff183e0ed420983f307ee30c455e8bb3071a01e4a8941ff850e2c3c0ff85da852b0a1c587815318b9059e628824518f24f240b38cee849351945404245848a14c4587424584922af42978c8719020884b0788bb0caa2ecc1d28244849309240368c50849314bc1248c8684c722e45074249899a32020ffc399176507a617783052a6a31020e6d4d9108a5a0a0b3cc510cb6307ca03860518a231740e681ff02ce2c3c4768389190e250c61841cd98a259bc61883890716321c29a8b0e82b3098c60b407587a201d41998294821f0adc0f940eda65e278404d40eb80e62ec40758ba52792153cad940eb80e6153c0388bb1176e03ac5508ba929ee03bc5ce82dd05f62eca075c07300e22ec410d805f1766153c5908bb680e701c45d8821b0aae01cc550805f00262ecc9b988c110be01b45d28cef25660df40b5859d011a2e8c37096d480e7043c2ab8071175e2ec410d8ba900ce01cc3a887590f2a1e343c88ba5176a2ecc07589011156382a075c1a9094a2eac336829b174203ac52b81e907f2058c8498ae481d703bc180407397622ea40878baf0352086c4ca89992e0a07342b883f9117222d445b88bb10f6229c455888b0caa046408b94b303da03b407780eb00e62eac5ce8677060e128c964831909ba092409f800b0f4a21b43ed89191d022ecc5d3946702b2101c16e8ba4849311d44cb85410e361d6c3ae8ba30a465f4c5d68bb3090e17e4124835a863311d45d484ab0e62133c18c85410eb6148c5d6853123510c664ca8999027e1ecc46c85090cf618f45d385a309390c1e10d8571116e222c45a88ab0352073439885430a7e136426d87110eba185409f85ad0c661ecc0058a2f11b221b45da863d2e2e11c2180c2dd17390a06a8893bf2d0501961d483b707660df4009847705020c040328abb157e3254557406599de320c0328c2e86032acc613841d18a50a0623b85f70c61077e0a081df04ae42120efc141065200520d9c1b323e20cec00341b3864206ca070d4e1289d02be02f804301c202bc752898f2bb6095c00181af26761eec2c1828103be021c1b6832283bf077c7524123980630341ff8c04800b16e400283748013134c004410d82460432156c5af25fd0aae3b782aa849b0ab4126401f801e007a019c53b006507d610081f4830f017c0c342fd845a191a179c20109190b963bb834e837306e418f42b596520c02142c28512590aae3b383ca853724ec33041278512049a104c17106e507d60fa8208852b0c7419a90a480eb01d4003831b07a10a1e009850885070f34043426795c608c416e932f05e5098e0648aac84bb37cc56f425185a20ae438f816881cf039c5628bbe820b4db414d40b3a886064a00fc01f01660412108c263042107ae1ca8c548067178482180332155062e9d882b51e6a295463a41878cde19b4b3f41538f0e06140a9818700da05e4550818b075e2afc35e85f70ee1062e0c091a90f0e05e4550818b2c4e09840f58abd2c1a17d4a6888b883d70b74381418b830246a43c395c31571061e0c2806d02a61e1c0bc8aaf02a606048d4968c82a706141cc8153030e0944550418785b62a820a9c399030a1e1c03d952b28ce22c445a88bb018601c4423865502a607ac0f6818b06360cb44c39533174506163c38315030a05ac0bc4185862a05ac110818526e61c6445d88e7188e18e4b8f8476830b327c0bfcc5100be2aca0bcc1912a5504e66178861184d04c60a88070825b004c0bc40d38d320b9202dc05b050d0326064807080c30184023874d0529018606981cf0e821d1c030801300be0a0c375853681a71d043a380610026017c023874d0bda18cc32b97112bba1a042dd832b18422c7c7da8b4680c3017c2db95dd0309011e2aa80610d32011c3a68731058214242f6854f027200042dd80d32bba04b4aa58043039e0e0c13340d3a0f241ac836907306761a9424740618e9a011c34c874700c2034c949855508d617b46bc8993058204e42dd95dd0c9e205c311825d3011034e2aa813100c2099437786991326011c3a687410e6211ac00080270bda034c18a817f039613fc5c6417fa43e3f1c90a40d381a633b43bd817e82730d4419580d302fd04c602385550e4a11aa044c22708ba2e2a030c7470e82061c2db8d33014e04f2023c7470e82018404485b7008d022634c82c10e9a02243198509132617b409884a70cee1a042dd832b0ce104c60e785090026018429b8a530a9e1494012980b13e204c2053c1fb09ad01863a680890d2e1424155874d0112017c4c980a7039e1b7c36587970e821afc2f6801316922fac6738c2d00c215540388adb000205446ee835106963b5c177835d1bc2210c41e8a3b117a21540e5856b027250f462742ab8e9a022402f8993014e1e5c3a086bf052b17b417e428384ca19420eccc570bee31b20d6cbff183a2ab46ae8c1e830b04f402340e795262a8a05ec37f0591027618a80bd0655025671083c480d70adc1404031840606e4183402f844a0762015d7bf25fd))) (q (ReplayFast.packedGroup 6 0x2ed2063c49f10f902de05481330036004c02f860d2e7a0b0405b84ed2d22245408840b780be02a4b9e801b002614dc04382c1017e04d42a7860d009a2b6c340980b0a4e066ca5589f52cfa167424f80c7243502a602f800b0152013403684fd00262b6c02f9361189e1e4c225885b11ce316cb8f825d17f502a60548bb7016e01b462a40b78026282458940a9809a01c4a7388c110be51140368ba5188e01c4a7388bb11ce017c005860f0c725c7c6f1404d81521554026805f1cc902a605480f3044204bc2aa804d0456540c05b40f3815204bc2aa804d0456540c036805f001645445ef8bfb043e097205bc06d00be002c8a89713143a1d7437c40a9809a004c572406b80263b6a026c06d0266013413b801300be01ac005807f17d617d46f88ff680d704bc0368133009a09dc0e0801300d601fc039cff91fe2059c7bf406b845604bca81804d04ee4e3cb29806d04ee2e0a026c12f045601b402695030aaa57646e8404d93a204bc00180e304560c5409982352a064e3c02681d70456038c09983150006540c9c7804d081e107c212812518ea0b0402f80bf271e5d0473496010b1a163c6dd820e809b09dc099805f2b9e290c03680bf17d63ecc15e8a3f123a210200dc13500d629fc00d896b0f2e1a04009805f009a1dbc515872301c6000cb1b86c9017e090c128826b016e149c19c404d92d61a0400d806b024a04d42aa8a7f0f2e083c0b4804d0db6106c1e6834d0f2e4a4c09a81250026017c364833904be0ae42c2825b031e5b2c63a401b803601ae34080a90aaa04f439080728037006c030c0e300c1006e09a8125025e02a44b58681026629fc95083590e621bbc18a854f00d60df4001820f17a61c7439188411f66132451f83cd003603cc0f4406b94fe1e5c9ef8a39048a106c03540a9829214bc4b58135015229fc9f3804d0dba109420d81bf0a9e01aa0dfc1350d0204cc009805f224a1b249c7825f0672602c2a781bf055502a6340813d0e4604d4297896b00be098c364938f01520aecc0542638d0204f402f85730e8a0d420a4c681041e0eac3828263010e052408342638d0209c2122c425147101fe5a4807f17d5025620b841b012908d6384821582ae58ea0a3c1470965080622c8457061a0b3c1d380fe83ff0d8422b845915d907be5528d4317b1027e194809e83d3093c4d9880b11be390a0f3c4d5299d076e91b80fb167501260248952828300640d289a5037d001e7188141000e0cec86841d98e1a392ca1f41cf87fa41020e6c017001e56620d8c857080506a62d784c6830f000c1e2415182a200020b3c94b1f9903ce07982c282cb0e9c141414b84425c92037c5c700dd038e34c80e30a1104de6038c5b16062ad463080ef04425034996410188ae08d2071c0e300be009c03681fb0d920b8c00981ef0bba0a9c71640e380be009c03681fb0d92580402f802700da07ec36482e3020204d463a8651058238ec0e7836913e9031ea0396312e1604ac9da40b189ce29b41068347067612a4563807d1c4d01161009490800b14c409b8231089e0ecc3d083ad000a221c00983b90166036c06393eb00e20b74576819928920df4058814b008a0594ab980e28297036c34586930306038c0a58165976a2f3c5d84137800a08c4009819905b1038e67e88af15562e140e583d5051e3e42002c01328920012059cc2113de2e7a056c1d9175101163d080db1956031a002c013000a04dc0714005815a0eb41dc83b3008a09642988583001a124416e8011089e1e8412c8587061e160c376858525e60014009815b011e135c160859b05e60fba056c3ad0766011412c8531001a160c24880ad07720b74007844f0f42004c05985550e9e20c4ade82c109f603a40ad852d07e9056e61086b704d902c60e3850b0161013e28484d7009d053e0a78c931fd1053e24b849b240500be078865d005d05365d88ae5173e2edc0a98ba6818f031c0ed40f5ad0a046a063c30b030e0d02054c62d07d9022e1048cbe80f3574c134404d80c20d6a024c90b05260a447c5400b8116002c55e8287161e08546358c5d00f62a0432a88bb0ad63202005c00b050e2c3c02482b7190d01260458c81050e2c3c10a8c5d0ad622d442388b90fca07040b3800b06fa1e7c72582db03fe2ecc60f838d084230c464481e92e89002e1438b0f011608540e08c6b048a31e40b289fd13f232040b380a901ea3224a73878714ce22e445a88b7029e05343f2884711ea511c0058c8700f210d438b89892a6a51fc0d3840525be4c74aae804911dd002e10a94e711721f94a2388b7111622d445588ff114e299c0a6814f0f0e1b3c3f386b50d76549cb32969d009a12642e2815b0a2a228c44f800b10d216040638471095e13620add34f300212ac24040f5815232040458c6b048a31e41438b0f042a05944fe89f90e62153c63f81a902b6321c34286cf05025a0c57082631d2a22d40a7814d0fca229c2d2888d288e599425886c7009a126443a88ef094a3c3c07a82f882b702a460f8c81011607040b38287161e08544b58abd0ad6064462e40a99902022c1228c79050e2c3c0b2815115c1022e03880a900e2022c643815b18a25ddc60f82951901056e1438d5319de3202045c0711902022c054c5551911022e3c68287161e08841228c7912e622e446088ff10be02a40458c1f18a2) (q (ReplayFast.packedGroup 6 0x1d603a808309aa31aa041c4d5006e020c0b08dd081071a7c347804b1ffe289c50f83711bf6185c30c90011f9e4e3c6c282cd036a4cc203ac4d50096168c24d8f6715ee218c436886710de203c46b8eb122565e848a38d3909be191425691488097020c80280750096486c071926124921354049c0130199020e025820b243501d68408075002a492407d80d30182498a03ad2490096486c042914b0096486c071926102ae0054b17926280c316b444488db00c1012e0258021802a498c010925a809700548a583310096395c924404b8096492400a84d502ae420405a827522965e6492d815d2009012e93080418d3200ee0098508805b56bc5134021805a401492480750416486c041804b005a401492492e510d2237c43192ad0076010409f86a500260cd4129802126d206041c8873523125c0c049924e809716c4924402da49201d4025802d2492020e26a84d124c2065492a404ba492004c0c081892436038c025926109aa3b7a025c075249100b609f924901c2486c00192e510c62264ad4851710da1f0c3f0802d00d211942b68155036607948c4823900961e940598083144e122c03a80a509da4952059c0c501664202070c18904a5030603a82a3229501d684080c100e9034ebcc8a2681834ff43b2815724c101d692d9081002a4b9443488df10c616c49fe926100ea45ac059c3350366112490d407590ce235c43687e12102004c03a95db14ea3784014914b0382591400a40758e661cdc35285b108be46fc11d861910064bfc35285b108be22646888ef703e21b54ad4801480b704ac11486990206038402d81b702ee0b04226965309e208f202dc0c10256016c99782dd0f42017c00c812f058219b40e1820900ea02ca02dc11102060b04336812f00be006409580c10d3e1a740e193c100b611343fa80d300ea2e7a02dc12b0cda08a402d81770a6206e2088c1030582017c07086991a92594c27889a52b7a09fc33680190256030434f8559038605c40ee83171bb9038609780e1025608a4060805f0221038609580c100be0384089808b289a163c00c831082270b74060816a81c304ac060805f070a05c400c80e0822306dc089803f0349040e081812f022204ac060838502d60b741044111818204ac114810300be0f9c0888113930e05aa088c05f0032040c09580c106160c440b8851303061e840b5410382060b745d4812f01ad040e095805f00d230246348ab701de017c55b82250236120c32a8c4711763b24211932d18dd030609781af018204c409781af022603040958c83189e1e3c02f8abb0d3201a40889537032e03a407789a718d2232c605965301f63ae2060c12b00be04bc0608abf0cf606bc0bf818119de0e8418440c1825e06bc0818b2b025e06bc09581130d3201a4a278589018204cc2b493c90f2a0fe4765835b0c923ae40914133844a314c3c681332529040e097812b044a044c0d780690c6233bc081878d252a162406081339d9622ec62486551d72046c0778c04820708bc3188cef184e148408141138256243c02c81af05c60b4c0cb8113008204cc11e413182622ec2099c1d706a104c664183a1189d0156ba181cb19b1005e095819d04fe010402f812f17724cbc4d2801925da06942c185850b0e015409893c106aa3b2400b413180be04c43dd8ec903c61e84347896f0a9205a2098c1f5194e021a00bc7f517724cbc00b80550b0a3c5415c87ba825f14d4095c05f013104960bf8c55022e08943ea932c8223313c55d893518e1040e5d2974f1761035e6238c6d01ae31a2066cab718ae01f45d4404da6060134405857d0821031e1108225152d030620c8f14816f1a7410a40a9aeca2e9a036c5450aad01ae33d831513be276c13c8ab480c3004c41a97ef260d013639d81a8804f00dc98a401b86c63732009c06b015233bc0358c69016e013400d8013004e00042aa8c1d02622c32013c12f016e006c160804d0152155442c8c1d020601b400d8659004e187c370804d0f2e017c09a80bf2e820184107809d068e38ccade4061884e1d14030835302da540205bccef015301b4627801300da2c0403680a90036304a054c04d00da017c00587910152309caf684f2815301b400d816b00be002c0368c450152195c0a585f5174902a60368c4500be002c1109373116a211c45c881b01521e44026801314fa2e9406087210e4617d414f94a1189a30dc1928337266902a602f800b044201b400d80130592314c0958c44809b0134054806d0036004c2c540a9809a01b45c14079960a31bc0a98c68809b01b400d804d1bba01ae00d806d02d50136036804d00d6017c005842b0c7207aa035c04d00da006c00982c113ae01e4197806b072a313c0c28c5480f3009c0998415025e13b4106404d80f201b40138133009a04bc83b81db17d501e602f800b06fa01b40138133025e02a416089d1042a01e42768eef1e8d02a6009801b00be002c03c85f5029901e6036809680c30abc1cf404d80be002c03686391e8d009e026806d00be16dc4ea81fb004e1b22026c0e3003604cc009805f00da05ac5f58b4908ee3984005401b8152006c05b80a90d0209c4009853700be183405b8061019a02a420d8421009a294c375854f0786245403c80c680c3018405440cd815202dc210877e816f02dc0718133019a006c05440f38dea) (ReplayFast.packedGroup 6 0x4c05a40c78026031a098c01303dd04ae0098136809f004c027410180260402058c0130161022600980888247004c0d6411d802610a208cc90f06dd0176009805c8103004c04040678026019a089c0130f75006600980188223004c1c0410f80261ada084c0130fc5041e48784c081ff004c1bd40f5802611aa076c0131e4903ae009899081cf004c4c740bb80263caa050c90f0dc9027e009845c8133004c30d408580260ba2041c013154101d60098aa480df004c560406180262ab202fc0131575012e0098ab2807b004c55f402980262b3a013c013155100760098a9e8037004c55b4017831a003a00ad5b120e10046a1081a1002e0a1a007cffd2012005400e8f810052038c803891b10ce235c26a803d1f56000c1be80270096169c6aa801b25fe3f3c04f92f31fbe221c12c82cf05a2003c00885850b0e0ae4187811d07d203fc100820f033e061a00dc029003a3e0407190071236218c9618027002619ec00d8a2700be141a00dc67b005200f47d59009002a018400e8f8101c6401c26a8003006e009c025801305be3f7c0f28fbf00de006c7e792f305da0b3c168845708b203fc15a4061803a3e0401480e3200e246c431889910d6135401b845f004e012c00a900920064b74352853900c23f3c5a285e528f1018601480e3200e0df401e8fab004e012c2d3845f003a3e046aa82a1013e3f7c0f28fbf0472171c3ff86171b0a4002014c061062a00747c08fef004e012c2d390090dea0104803891b10d2237c0144061803a3e0400a8fef002601848038dd72012155419a815880c300747c08015004e012c2d3891b10d2237c7f780270096402437a83350051017e00e8f8109be13b4041403d848e00747c0802700be37ec67e80e3200e01d401382471bf6038c803803d19fa00747c0804b002619ec00d8fcf059a0bac0ff8fdf064e402202fc01d004e012c02f880f1f02010480384d512ea018404c8a26803b02147d580e7007619ec0138085007a192c803804b1f5616a45d3801d049e202446b8ffd07d60262042c0a1010a1d9480084cf1ff90216013804b010a3fbc05d90090dea31b2073d009067a005205dc063007502869fe9006813303ec8004083906a4002013c0130d3a55cc0ec82ec8037168c33d85f50bce004c00d82e7057a277c5ea401b8132178c0508fdf0bea168c2f180a30186186404181e51ffa3efc00d803708724bf4282802710c61c4c10b92bf2b2e55dc15f80f5079d020e2fa85a3014618647f7828d1ffa135401b808308724bf4282882910c6212495f95352aed020e26a85a30bea19f421c8027122e147a01ecfab1bf633f405080bb01060af41668fcf01c6401c02585a91ffa00f468f8bd1101a4004435802d08e1020e071900700963eac2d48013036a039c7c093ff1012235c256900105ce1a7c347824d05c6115c04140e7ab9a038c8038013003a03ac1758459074e039c6f540ebab9a00740da80e3200e1a7c347816901cf3ff410984cf1ad6400200ec01d1ffd02ee0508dfb01c6012c7d58cfd1c02004c05d82e719fa3eac0258e011bf6038c05080bb0512004c5568bff05c603bc0028afb043a046c3e88655104e22ec48b875504dd02ee8038013057a0b347e7936d1f02002c03182dd18422ab460992f1088d02860258fab0bea005480482a31ff90266353900880bf16a475895a31f0100a69b49002801b1a740068535001a0014bdc8e6d1d92099c11882dd0d3232ac3cc80290a9e1d14087402980e21cc434c805f0cf6153c2988099224a0a14050814100521904055409997462ed45d78bb1173e26345d6400d801a1a642108cab05ba345c6b2871f0f32064c0438183053a1cc402f867b2842026422b8003074e05940ff82fd2522041c103807101d659fc67e8b3712ce0bfc85b82050211026634c800d084250841ad976d274607dc04d816128bd003616e800d1966026429b8799067e1de204cc2dd001a32cc21184530f32017c381853d0132026a006c2dd00be00340dd80ed0656056a006c69903260b74655879908ae0034160852f078227640be8c9b09ea51ac63a400d81ce1a64a1081930a6e0a6c1ce80db146a036c443800d04b2160c14e805f0aaa1244047846b174e57a405d81df051e412a073c4570d32345c38f942106b6064c3cc8831053a017c088829b0226305c0c580e709cd044e29781118a6e0f04a10829d0d32017c60b82c113b2039c27684e682070f0400283bc81a7053c8fe91f709323f8205ac37b0c623cac5a481bd020606aa035c01301a60df405a80c10a6a02a45d38c5f0736305473683f300d502d605a8c450026044c2aa81108227034c33d801302262e9c55a807118b62c0c4ef89db073215bc60a83f31871044e5d38b0301a60e641d28c1518c2317c34e8a7e81a702d462280d30226001406041138226037e06f8c5a8227034c00985550a6a044616e91a9026d034e0698535002646a45f580d3075e004c37082dd0d3a4f9c09b40d398b6034c038410384e6583a069c0d301bf004c55a8b0318be46a43c686c081a7086c5f5801303020b7406988bb0caa2ad460380ef01be0462070c171019e0d140e340d3ab4e1e3462f40cd80262ad2062c013235102d605a8c5a818305c402d93a6816b110c05a879d0dc233bc1be8976816b02a467740b380260bb2041c3a70405)))) (q (q (ReplayFast.packedGroup 6 0xdc6d2402b947a48f2004c0090017223c0204009808e0104004906d007e44fc91380510002488401c8d4922f6014c09382bd009e02fa004c0430016010402380f9245244fc4e180c3006a48dc0048055236600ac15e806126d900ae02a91b300b203e4914913f017e0b8c015867b00b61a7c00681f9164607cc22d83150941015602c82cd019e3664171812d039900260218041008e03e491b92292446185c89f89c322f602acad1800901065f1440282170cf64ab496180bf106a0af470c88ac8087002c02080472f32010c8d9805501420194015c0f9245246cc30c913f20da00d44e180bf05c619ec34f809900560ab45918059197e235418a81f306da4afc152938908a6100490a406580aa5e6483680650192020c05f82e301561a7c006805900da07ca032c05b017d015607c92290c325e6483680a3227e270c9138237057a4db41548315257e2094402969f01560b4c07d922108c2171440086a100aa01c402d80b3130e08b41624055af3203ec83681c101a203d4000961700a9018630c80a3057a0aa495f88d510461f3418a80d52f824bfc0e08731081a19ec90a80b3085a115422983df07ba01941c74043808e44fc020979920da00d44e19227138a56fc8bd80ab057a171caad805300c1002e020804701f248a489f91e300165e648368001064a4ffc40292ad008646cc4e295bf22f602ac15e8e1900c303ec9104043a27e5e6483680f92452478c000832527fe201495f92272b2e01848bd85c70085018615e808b2841010e912883308ca1abc0a39479078e4e3c8d9400ba3c60104023913f1386488c021906d2e0e46cc005806100720002005d06d100a002c6f0406184aa0c94000400ba44e010402380f92452016c005867d0cfe41b401f80730c2e118c89f89c3046e3afc95f88032702241c5a186ad0d560bdc15e921503a202143e8841f022e0182021c041008e03e491492230c2e118c8f1913f1386489c11b8ebf006a48dc05280bd23660244402880d10124b0c3e688d7106a010c06a8145260e190c0788715042e046c33f867d115a1f440e885c50d56200a048d13f13865a7c04880ab019e485205ec047227e010407c9229138602f464c93fe817b201440492bf11ae0472039c5c500a24882027c05b1bc1011e008804180823fc2021c4d3099501060208ff9008e375a020c073009e01040398043099e1d947fa404185620102021c04f00e6010c0008ff11ff64b94431886910ce20cc46f88d7017a003caff80af04b602cc12b858308a60d0c0b983a31fb902f619d830280e700040278fa91fe23fecb1782a3099e3fd4ad780bd0049013e04d803a80833fec0208fcd1fe23dfc05180370b5a18cc464891b0f4e01cc0f3886310ce069c95f87c92b2e03bc7b640419efe3f3430c863311923fc4972824b10c619ec95f83d72b2d00ce01d80bd008219ec00687a105820b7433680d3046205c406081a3013e03846f080110e5a01c401980c10b7a041c2ab4033806608c40b881a30082513c0b4944d06ee16fc9bc854506f2036c10a820d208a013cb2940db98d231bc00d89e30ade30ea069c7a1017a27fc16e9421141a026a05ec69d007502e6077811b0fa61f4441f882706bd023e04780958076025438280810a0209c204ac5350aaa2b6c04a84f3017202041fc8b0500761a74132817b03610256059802f0d3a155418a81810102109c39180bd0d1e02540a884f2817b0df405e40b98a6a2c02017c08f0aaa02041fc8c15183a0184038810f173e086c9e48c13001a105c0058c1126e61e442fa93f1005e069c45c88b511765d9c0918b8108ea306440d88470caa239c3ae8eb907b2045cb8f82610209023e04785550102108400e83f905c619bc08c8a7f07c214d4062808d169204e405d864d032215ac627408f810210840594081810206ec01d408181c628bc38e80810726000c1db83b50aaa04041788436810300ec29a9421008228bc39181930aaa003414e811903760eec1be806b0102003c5108a271a5a048407d8d3c81030074a109677112a02c4677856b01f602040c8808f162d013e149804e814302e4086404781c6011a04fc0051d91025e13e809a80cb0db411f404f8b4a0fc2022c07b086500863b782e4800f08a4002800703ae0b0433680210752109420c82e3021607740fe816f0d3e011427d8eb902e63a8410c40458aa20b2a010c2c1000e008429a800703ae00141148b308043042c65940078a6a001c0328005012d001e0cc8045000e0b0427a82f4800f06845eb81e1296e00141be8229004216142c393b1081604a434e8007013d008634e8021296e4ec40f08129020602845eb800506fa08a404f8007054a013a04fc041184235845cf85f70429008611481e117ae16542059781008a0b04002837d008213b4094800701623582003c0db0286001c010849b001d011600283bd058219b4020822902e2027ca5b81e1008a13ec2ca97810c5e102c094820b01a617bc5138a3f12be132204fc1710582001409d82f481131a7c16b401d813e089c00e8088802b005482b40998d3219ec91491b3015644fc760906c803b088c00e401f9bc2074c00f81c9058e32ca00fc09900c61a7c659844f1bc20f141e1801f05a60a6429b401f813232cc337844f05660d9c1b58113003e0e7a094c06b0205004e0098128816b) (q (ReplayFast.packedGroup 5 0x5e46068c350ea61d540b18210804f316c0668c291606301c063802382c602e200bc01d00420df41dd800700e2005c46e8c1518b619a46224017803a00841dd8007004e0df400080170045009e1fc8034804719ec5d28c470096313c076809500fa049200bc01710c2017c04a8c84802f01c43989459002e2ec403e805e80430df41d783b100d6031405d8095169237747a38045189e601420481ed0fd1007e222885d0fae33bc3f494db00510076160869d09e213b4000801300424a441be866d0d3219ec00e8841147e3ecc34f801f016a115c22784c9013a011a00fc37d003d00761be801d01bd0086001810305821a741be8001002604a427688412d22007e00280071706032405d401d800a2faa00cc09b0ac606bc00c801d00721afc046401d808201fc23b40198452025a00ac07519de009a008c4770017001406240099bd63a1413d400180261a6433d80692ab2004400f820b006e006400480012ca6073c0058dc12b7a008c00a84d5246200ac120806b050a1a7c2ac401984160b04336812f00220064a10801d0f42027c0198385082607141a6401d806e04bc00f801d189e01a4629804b01da032a00ec069003e04bc01b803f003a0e84010401d8f2a00740348071049200f201fc12f19060e845d84037841604bc00f8011007e3b640198c471612010c9e4803680870fe43549676807f015c00f8071025e31a410d8c6d015a5be463240379a0a0e845f8403180261a642eb4021976a019c04180cb1761007ea10800700b5004e00f804f0025007e07b80138d3a00dc031853700620b0400983c102fa00fa009c031003e010c0318037015e0e9c0ba82c100c600dc6f080430aa20754018801f11420e9c05780a70f420a2c0438313268214dc07382dd04f619cc34c85bd01ba008427d80e9053a030c0628013022a0b82023c04d144d010e018837d006e018c1e180b500d500feb4884f501f900de6f080070063018c04d869f1bc20a7401b82dd09d208b40b08031077e5d6c29b40379bc200dc01cc59d01822caa01bc09b0d3a37840208beb004a4a843b583e4802f10bc00b403581020632011c87d247a5ac40ab4015804600fc0218039002a00dc5d34015a0ae41c430e9041046e00d483a85a708be41dcb29811f08de0b54b978371057a218c02485e7062a19ec04292bf2586200ca10823127020054350808b078e137c088404381ca2e9a01fd07502be010c072904d007e0394692404382be410401c80cf2ca641ac5a9972e807f00d48208e4f0c8a41bc26f805311a2353443c4039a08256bc8379075007619ec035869f098a0104aac95bd0ab100de07c8048806b) (ReplayFast.packedGroup 4 0x365798cef0261001600b800d000a0df45c1400d80322c1400d800d003a31a2006c00d18dd007600b837d008a315a00ccb05002e0df46238019188e03fc582801706fa00741e28cef003e33041fc84090102341a00ecc47160a005c1be801d075633bc682802900ee01aa00ec017062a311c07f8b0506fa0f0c0178cef19aa0364683401999de017200bc0090002005c04d82c116aa00cc00c80411752035c29a84688033024c00bc00900261a64b29800900261a6405b801300121a64000809b001e0a5c1608b5500d6126424d80311c82083429780f2801f000400480130d32139a004c69d002e0064000800f013603ec01680090d3228fc0098841013619ec17189c5057a17bc30c80a32b264afc46a956b0991002600780010012026a00cc0170032003416e809f018a04aa00ccbeb00d64e8429a80a8802f003c000809b002e002600787a105ba00cc00440178582003c00080fb07f219b400983e11ba20094420816b01d61a7c00c8a2b0071003e00e800f076e0ed41d5837d17d602ec0478b491e8e01146278789185d003e160866d003a13c43ce837d0002004c34c8021002e003400282dd08ae113c0a680c5021256fc1ab800f004e01e42a680350056017c6058c2f043a008a015c153005601ba01aca7316265fd4119402b808a))) (q (ReplayFast.packedGroup 2 0x1400b820b09ce1a741be82350021000629a80050032005c382808905820024006800300020b8c3a283e30a5e0d22000c017000a0064006800300261a64004800106fa02c2006c00f000a006400b869d00020df400480130d3208d45e9801500f60032007c00f00090066000800900261a64273800b002d) (q (ReplayFast.packedGroup 1 0x4c002869900120b0400b820b09ce1a7410a8001000604a424c849b006213d434f837d030e001c0e480b11de2294417187450791003600486990026) (ReplayFast.packedGroup 0 0x3b00121a640098005002e082c273800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37573 : (runProg 6 (evenMask 217) (s37573,get4 s37573 0) p37573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z6831,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4306 u22 22) u86 86),(R (R Z7596 u98 98) u122 122),(R u79 Z748 79)⟩,⟨Z1506,(R (R Z5314 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2678,(R (R Z6148 u74 74) u105 105),Z2678,Z2678⟩⟩,⟨⟨Z162,Z3663,Z6989,Z162⟩,⟨(R Z967 u84 84),Z4644,(R Z7796 u122 122),(R Z967 u84 84)⟩,⟨Z1788,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1788,Z1788⟩,⟨(R Z2880 u40 40),(R Z6310 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R (R Z7135 u74 74) u98 98),(R u79 Z334 79)⟩,⟨Z1259,(R (R Z4941 u22 22) u86 86),Z1259,Z1259⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R Z5795 u102 102),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u108 Z3105 108),Z6527,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z565,Z4132,Z7341,Z565⟩,⟨Z1396,Z5115,Z1396,Z1396⟩,⟨(R u49 Z2524 49),(R Z6027 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z6720,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R Z6871 u105 105),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4376,(R Z7643 u98 98),(R u15 Z765 15)⟩,⟨Z1539,(R (R Z5338 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u113 Z2731 113),Z6188,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3704,(R Z7036 u122 122),(R u1 Z199 1)⟩,⟨Z1023,(R (R (R Z4768 u22 22) u84 84) u86 86),Z1023,Z1023⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5511 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2912,Z6408,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z3886,Z7179,(R u88 Z385 88)⟩,⟨Z1294,Z4980,Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z5887,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6562 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4200 u84 84),(R (R Z7387 u105 105) u122 122),(R u108 Z611 108)⟩,⟨Z1412,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1412,Z1412⟩,⟨Z2541,Z6058,Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z6747 u74 74) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,Z6905,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4448,(R Z7687 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5360 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u22 22),Z6226,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z244,Z3764,(R Z7071 u74 74),Z244⟩,⟨Z1142,(R (R Z4798 u22 22) u86 86),Z1142,Z1142⟩,⟨Z1911,(R (R Z5555 u102 102) u112 112),Z1911,Z1911⟩,⟨Z2987,(R Z6454 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z420 1),Z4002,Z7235,(R u1 Z420 1)⟩,⟨Z1316,Z5035,Z1316,Z1316⟩,⟨(R Z2318 u46 46),Z5963,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3211 110),(R Z6599 u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z671,(R (R Z4254 u22 22) u86 86),(R Z7443 u122 122),Z671⟩,⟨(R Z1444 u84 84),(R (R Z5226 u84 84) u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2595 49),Z6092,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z6769 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z6960,(R u65 Z128 65)⟩,⟨Z917,(R Z4560 u100 100),Z7730,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2821 63),Z6260,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,(R (R Z7108 u74 74) u98 98),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),Z4918,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1989,(R Z5714 u100 100),Z1989,Z1989⟩,⟨(R u127 Z3051 127),(R Z6493 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4086 u102 102),Z7290,(R u15 Z513 15)⟩,⟨Z1369,(R (R Z5075 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5992 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z6672 u105 105) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4276 u22 22) u86 86) u100 100),Z7567,(R Z718 u74 74)⟩,⟨Z1481,(R Z5265 u84 84),Z1481,Z1481⟩,⟨Z2645,(R Z6122 u74 74),Z2645,Z2645⟩,⟨Z3420,(R Z6808 u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z6838 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R Z4312 u22 22) u86 86),(R Z7611 u122 122),(R u79 Z752 79)⟩,⟨Z1513,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1513,Z1513⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6163 u74 74),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z166,Z3670,(R Z6993 u98 98),Z166⟩,⟨Z974,Z4692,(R Z7817 u122 122),Z974⟩,⟨Z1809,(R (R Z5416 u22 22) u86 86),Z1809,Z1809⟩,⟨(R (R Z2885 u24 24) u40 40),Z6316,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R (R Z7144 u74 74) u122 122),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z4946 u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z5853 u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨Z3115,(R Z6534 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z579,(R Z4152 u100 100),Z7350,Z579⟩,⟨Z1400,(R Z5138 u100 100),Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z6032 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z6725 u105 105),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z6883 u122 122),Z35⟩,⟨(R u79 Z785 79),Z4389,(R Z7650 u98 98),(R u79 Z785 79)⟩,⟨(R Z1548 u86 86),(R (R (R Z5342 u22 22) u86 86) u100 100),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2739 113),(R Z6195 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R Z7042 u74 74),(R u1 Z207 1)⟩,⟨(R Z1046 u22 22),(R (R Z4780 u84 84) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1875,(R Z5528 u112 112),Z1875,Z1875⟩,⟨(R u49 Z2926 49),Z6416,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z3934 u100 100),(R Z7187 u122 122),(R u104 Z392 104)⟩,⟨Z1298,Z4989,Z1298,Z1298⟩,⟨(R u108 Z2225 108),Z5910,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),(R (R Z6567 u98 98) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4210 u84 84),(R Z7413 u98 98),(R u15 Z622 15)⟩,⟨Z1423,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1423,Z1423⟩,⟨(R u49 Z2545 49),(R Z6063 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,Z6752,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z6915,(R u1 Z89 1)⟩,⟨Z878,Z4460,(R Z7694 u98 98),Z878⟩,⟨Z1629,(R (R Z5365 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2790,(R Z6232 u122 122),Z2790,Z2790⟩⟩,⟨⟨Z262,Z3771,(R Z7080 u74 74),Z262⟩,⟨(R Z1153 u24 24),Z4838,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1920 u102 102),(R Z5598 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2991 u42 42),Z6460,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4036 u112 112),Z7240,(R u65 Z446 65)⟩,⟨(R Z1336 u122 122),Z5054,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u110 Z2331 110),Z5968,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3218,Z6619,Z3218,Z3218⟩⟩,⟨⟨Z683,(R (R Z4259 u22 22) u86 86),(R Z7451 u98 98),Z683⟩,⟨Z1452,(R Z5232 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2607 49),(R Z6098 u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3375,(R Z6778 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z6970 u122 122),Z141⟩,⟨Z925,(R (R Z4576 u100 100) u112 112),(R (R Z7735 u98 98) u105 105),Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2834 127),Z6282,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3830,(R Z7116 u74 74),Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4924 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2001 u40 40),(R Z5747 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3062 127),Z6499,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4100,Z7299,(R u15 Z525 15)⟩,⟨Z1376,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1376,Z1376⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5999,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R Z6706 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4282 u22 22) u86 86),(R Z7578 u98 98),(R u15 Z731 15)⟩,⟨Z1491,(R (R (R Z5273 u84 84) u100 100) u112 112),Z1491,Z1491⟩,⟨Z2655,(R Z6127 u74 74),Z2655,Z2655⟩,⟨Z3437,Z6815,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6846 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4332 u100 100),(R Z7631 u122 122),(R u79 Z757 79)⟩,⟨(R Z1526 u22 22),(R (R Z5328 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2700,(R (R Z6167 u74 74) u122 122),Z2700,Z2700⟩⟩,⟨⟨(R Z188 u84 84),Z3683,(R (R Z7000 u98 98) u122 122),(R Z188 u84 84)⟩,⟨Z984,(R (R Z4735 u22 22) u86 86),Z984,Z984⟩,⟨(R Z1815 u100 100),(R Z5421 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2897 104),(R Z6328 u105 105),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z354,Z3878,(R (R Z7161 u74 74) u105 105),Z354⟩,⟨Z1286,(R (R Z4950 u22 22) u86 86),Z1286,Z1286⟩,⟨(R Z2104 u42 42),(R Z5869 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z6539 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),(R Z4176 u112 112),(R Z7354 u98 98),(R Z590 u44 44)⟩,⟨Z1404,(R Z5155 u100 100),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6731 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,(R Z6889 u74 74),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z4404,Z7658,(R u79 Z790 79)⟩,⟨Z1553,(R (R Z5349 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2750,Z6200,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R (R Z7052 u74 74) u122 122),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4787 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1885,(R Z5538 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2953 113),Z6440,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3980,Z7215,(R u104 Z397 104)⟩,⟨Z1302,(R Z5008 u112 112),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5951 u122 122),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,(R Z6579 u105 105),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4224 u84 84),Z7423,(R u15 Z634 15)⟩,⟨Z1430,(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2549 49),Z6068,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R Z6922 u98 98),(R u1 Z102 1)⟩,⟨(R Z887 u22 22),Z4508,Z7703,(R Z887 u22 22)⟩,⟨Z1645,(R (R Z5370 u22 22) u86 86),Z1645,Z1645⟩,⟨(R (R Z2803 u86 86) u102 102),Z6244,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u22 22),Z3794,(R (R Z7097 u74 74) u98 98),(R Z270 u22 22)⟩,⟨(R u88 Z1159 88),(R Z4890 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1931,(R Z5614 u100 100),Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z6472 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R Z4056 u84 84),(R Z7249 u98 98),Z471⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5062 u84 84),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5982,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3232 63),(R Z6627 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4264 u22 22) u86 86),Z7459,(R Z695 u46 46)⟩,⟨Z1464,(R (R Z5243 u84 84) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2622 113),(R Z6104 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,(R Z6783 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3644,Z6974,Z152⟩,⟨Z937,(R Z4588 u100 100),(R Z7746 u98 98),Z937⟩,⟨(R Z1736 u42 42),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2846 127),Z6288,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3843,(R Z7120 u74 74),(R u15 Z309 15)⟩,⟨Z1236,(R (R Z4928 u84 84) u102 102),Z1236,Z1236⟩,⟨(R u104 Z2007 104),(R (R (R Z5757 u100 100) u102 102) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3073,(R Z6510 u105 105),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z544 79),Z4112,Z7321,(R u79 Z544 79)⟩,⟨Z1387,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1387,Z1387⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6008 u105 105),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z6711 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4294 u22 22) u86 86),Z7585,(R u15 Z739 15)⟩,⟨Z1495,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1495,Z1495⟩,⟨Z2664,(R (R Z6132 u74 74) u98 98),Z2664,Z2664⟩,⟨Z3454,(R Z6819 u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R Z6855 u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4364,Z7635,(R u15 Z761 15)⟩,⟨Z1532,(R (R Z5332 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2707 49),Z6174,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3697,(R Z7015 u122 122),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z992 u24 24),(R Z4747 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1828,(R (R Z5464 u100 100) u102 102),Z1828,Z1828⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6346 u122 122),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,Z7173,(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,(R Z4969 u100 100),Z1290,Z1290⟩,⟨Z2203,Z5875,Z2203,Z2203⟩,⟨(R u63 Z3136 63),(R (R Z6548 u98 98) u105 105),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4191 u22 22) u84 84) u86 86),Z7367,(R u108 Z601 108)⟩,⟨Z1408,(R Z5188 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2536 113),Z6050,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z6738 u74 74) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R Z6898 u74 74),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4426,(R Z7675 u105 105),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,(R Z6210 u105 105),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R Z7066 u74 74),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R (R Z4793 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1893,(R Z5545 u100 100),Z1893,Z1893⟩,⟨Z2972,(R Z6448 u122 122),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3988 u22 22) u86 86),Z7224,(R u1 Z408 1)⟩,⟨Z1306,(R Z5018 u100 100),Z1306,Z1306⟩,⟨Z2295,(R Z5958 u74 74),Z2295,Z2295⟩,⟨Z3190,Z6594,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4240 u84 84) u112 112),(R Z7433 u122 122),(R u79 Z648 79)⟩,⟨Z1439,(R Z5222 u84 84),Z1439,Z1439⟩,⟨(R u113 Z2571 113),(R Z6079 u105 105),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,Z6764,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z6936 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4530,(R Z7711 u122 122),(R (R Z912 u84 84) u86 86)⟩,⟨(R u88 Z1650 88),(R (R (R Z5374 u22 22) u86 86) u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2808 63),Z6252,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,Z3816,(R Z7104 u74 74),Z275⟩,⟨Z1181,Z4908,Z1181,Z1181⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5659 u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u63 Z3037 63),Z6488,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4072,Z7262,(R Z483 u42 42)⟩,⟨Z1356,(R Z5070 u84 84),Z1356,Z1356⟩,⟨Z2401,Z5987,Z2401,Z2401⟩,⟨(R u63 Z3236 63),(R Z6666 u105 105),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z711,(R (R Z4272 u22 22) u86 86),Z7466,Z711⟩,⟨Z1471,(R (R Z5258 u84 84) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R Z6112 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z6791,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3651,(R Z6981 u122 122),Z158⟩,⟨Z961,(R Z4613 u102 102),(R (R Z7767 u98 98) u122 122),Z961⟩,⟨Z1773,(R (R Z5405 u22 22) u86 86),Z1773,Z1773⟩,⟨Z2855,Z6300,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),Z3849,(R (R Z7128 u74 74) u98 98),(R u15 Z318 15)⟩,⟨Z1247,(R (R Z4937 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2016,(R (R Z5783 u100 100) u112 112),Z2016,Z2016⟩,⟨(R Z3094 u44 44),Z6522,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4125 u22 22) u86 86),Z7332,(R u79 Z555 79)⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨(R u49 Z2514 49),Z6022,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6715,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4301 u22 22) u86 86),(R Z7589 u98 98),(R u79 Z744 79)⟩,⟨Z1500,(R (R Z5308 u84 84) u112 112),Z1500,Z1500⟩,⟨Z2668,(R Z6139 u74 74),Z2668,Z2668⟩,⟨Z3460,Z6827,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z6833 u105 105),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R (R Z4308 u22 22) u86 86),Z7602,(R u79 Z749 79)⟩,⟨Z1507,(R (R Z5315 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2684,(R Z6158 u74 74),Z2684,Z2684⟩⟩,⟨⟨Z163,Z3665,Z6990,Z163⟩,⟨Z969,Z4648,(R Z7805 u105 105),Z969⟩,⟨Z1789,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1789,Z1789⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6311 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R (R (R Z7136 u74 74) u98 98) u122 122),(R u79 Z335 79)⟩,⟨Z1260,(R (R (R Z4942 u22 22) u86 86) u100 100),Z1260,Z1260⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5803 u102 102) u112 112),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3106,Z6528,Z3106,Z3106⟩⟩,⟨⟨Z567,Z4136,(R Z7342 u122 122),Z567⟩,⟨Z1397,(R Z5123 u112 112),Z1397,Z1397⟩,⟨(R u113 Z2525 113),(R Z6028 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6721 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z6872 u105 105),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4378,(R Z7644 u98 98),(R u15 Z766 15)⟩,⟨Z1542,(R (R Z5339 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2732 113),Z6190,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,(R Z7037 u74 74),(R u1 Z200 1)⟩,⟨Z1038,(R Z4770 u84 84),Z1038,Z1038⟩,⟨Z1871,(R Z5517 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2917 49),(R Z6410 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3902,Z7180,(R u104 Z386 104)⟩,⟨Z1295,(R Z4981 u100 100),Z1295,Z1295⟩,⟨Z2215,Z5890,Z2215,Z2215⟩,⟨(R u127 Z3154 127),(R Z6563 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4202 u84 84),Z7395,(R Z612 u74 74)⟩,⟨Z1413,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1413,Z1413⟩,⟨(R u49 Z2542 49),Z6059,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u112 112),Z6748,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z6907 u98 98),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,(R Z7688 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1606,(R (R Z5361 u22 22) u86 86),Z1606,Z1606⟩,⟨(R Z2778 u22 22),Z6228,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7072 u74 74) u98 98),Z247⟩,⟨Z1145,Z4815,Z1145,Z1145⟩,⟨Z1912,(R Z5581 u112 112),Z1912,Z1912⟩,⟨(R Z2988 u42 42),(R Z6455 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z4006,Z7236,(R u1 Z423 1)⟩,⟨Z1319,Z5050,Z1319,Z1319⟩,⟨(R Z2319 u46 46),Z5964,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3212,(R Z6600 u122 122),Z3212,Z3212⟩⟩,⟨⟨Z676,(R (R Z4255 u22 22) u86 86),(R Z7444 u98 98),Z676⟩,⟨(R Z1445 u84 84),(R Z5229 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2596 49),Z6094,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z6961 u98 98),(R u65 Z129 65)⟩,⟨Z922,(R Z4568 u100 100),(R Z7731 u122 122),Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),Z6264,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3827,(R Z7109 u74 74),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4919,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1990,(R Z5715 u100 100),Z1990,Z1990⟩,⟨(R u127 Z3056 127),(R Z6494 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4088 u102 102),(R Z7291 u122 122),(R u15 Z518 15)⟩,⟨Z1370,(R (R Z5076 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6702,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z7568 u98 98),(R u15 Z727 15)⟩,⟨Z1482,(R Z5266 u84 84),Z1482,Z1482⟩,⟨Z2647,(R Z6124 u74 74),Z2647,Z2647⟩,⟨Z3432,Z6809,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z6840 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4316,(R Z7620 u105 105),(R u79 Z753 79)⟩,⟨Z1516,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1516,Z1516⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6164 u74 74),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z167,Z3672,(R (R Z6995 u98 98) u105 105),Z167⟩,⟨Z978,(R Z4693 u112 112),(R Z7840 u105 105),Z978⟩,⟨(R Z1812 u100 100),(R (R Z5417 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u88 Z2889 88),Z6317,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R Z7149 u74 74),(R u79 Z346 79)⟩,⟨Z1282,(R (R Z4947 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2095,(R Z5857 u112 112),Z2095,Z2095⟩,⟨(R u108 Z3116 108),(R Z6535 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4153 u102 102),Z7351,(R Z587 u44 44)⟩,⟨Z1401,(R Z5144 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6034,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6728,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R Z6884 u74 74),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4392,(R (R Z7651 u98 98) u122 122),(R u79 Z786 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2743 113),(R Z6196 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3733,(R (R Z7043 u74 74) u98 98),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),(R (R Z4784 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1879,Z5531,Z1879,Z1879⟩,⟨(R u49 Z2927 49),(R Z6426 u105 105),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3974,Z7191,(R u88 Z393 88)⟩,⟨Z1299,(R Z4993 u102 102),Z1299,Z1299⟩,⟨Z2235,(R Z5915 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R (R Z6568 u98 98) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4214 u84 84) u100 100),Z7415,(R u15 Z630 15)⟩,⟨Z1424,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1424,Z1424⟩,⟨(R u49 Z2546 49),(R Z6064 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z6753,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z6919,(R u1 Z91 1)⟩,⟨Z879,Z4464,(R Z7695 u98 98),Z879⟩,⟨(R Z1630 u24 24),(R (R Z5367 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2800 u102 102),Z6234,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z265,Z3773,(R (R Z7081 u74 74) u122 122),Z265⟩,⟨(R Z1154 u24 24),(R Z4855 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1922 u102 102),Z5606,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3018,Z6462,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4048,Z7245,(R u65 Z449 65)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2341,Z5970,Z2341,Z2341⟩,⟨(R u110 Z3219 110),Z6620,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z688,(R (R Z4260 u22 22) u86 86),(R (R Z7452 u98 98) u122 122),Z688⟩,⟨Z1454,(R Z5236 u84 84),Z1454,Z1454⟩,⟨(R u49 Z2609 49),(R Z6099 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3376,Z6780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z6971,Z146⟩,⟨Z926,(R Z4580 u100 100),(R Z7739 u98 98),Z926⟩,⟨(R Z1733 u42 42),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 Z2837 127),Z6283,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R (R Z7117 u74 74) u122 122),(R u15 Z302 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4925 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5748 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3063 127),Z6500,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4104,Z7304,(R u15 Z531 15)⟩,⟨Z1377,(R (R Z5080 u22 22) u86 86),Z1377,Z1377⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6000,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3251 127),(R Z6707 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4284 u22 22) u86 86),Z7579,(R u15 Z732 15)⟩,⟨Z1492,(R (R Z5274 u84 84) u100 100),Z1492,Z1492⟩,⟨Z2656,(R Z6128 u74 74),Z2656,Z2656⟩,⟨Z3439,Z6816,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R (R Z6847 u98 98) u122 122),(R u65 Z22 65)⟩,⟨Z758,Z4348,(R Z7632 u122 122),Z758⟩,⟨Z1527,(R (R Z5329 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u49 Z2701 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3684,Z7006,(R Z189 u100 100)⟩,⟨Z985,Z4737,Z985,Z985⟩,⟨Z1817,(R Z5427 u112 112),Z1817,Z1817⟩,⟨(R u88 Z2898 88),Z6338,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z364,Z3879,(R Z7170 u74 74),Z364⟩,⟨Z1287,(R (R Z4951 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2107 u42 42),(R Z5870 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3125 63),(R Z6540 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4188,(R Z7359 u98 98),(R Z591 u44 44)⟩,⟨Z1405,(R Z5156 u100 100),Z1405,Z1405⟩,⟨(R u113 Z2533 113),Z6039,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z6735 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z6890 u74 74),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R Z4408 u112 112),(R Z7659 u122 122),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5350 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,Z6202,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R Z7056 u74 74),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R (R Z4788 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1886,Z5539,Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z6442,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3982 u84 84),Z7216,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1303,Z5010,Z1303,Z1303⟩,⟨(R u108 Z2278 108),Z5954,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3182,(R Z6580 u105 105),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),(R Z4232 u84 84),(R Z7424 u98 98),(R u79 Z645 79)⟩,⟨Z1432,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1432,Z1432⟩,⟨(R u49 Z2550 49),Z6070,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z6929,(R u1 Z104 1)⟩,⟨Z888,(R Z4514 u100 100),(R Z7704 u122 122),Z888⟩,⟨(R u88 Z1646 88),(R (R Z5371 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6246,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z271 u22 22),Z3799,(R Z7098 u74 74),(R Z271 u22 22)⟩,⟨(R u88 Z1161 88),(R Z4894 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1934,(R Z5615 u100 100),Z1934,Z1934⟩,⟨(R u63 Z3030 63),Z6482,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z480,(R (R Z4058 u22 22) u86 86),(R Z7254 u98 98),Z480⟩,⟨Z1341,(R (R Z5063 u84 84) u100 100),Z1341,Z1341⟩,⟨(R u110 Z2384 110),Z5984,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3233 63),(R Z6628 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,(R (R Z4266 u22 22) u86 86),(R Z7460 u122 122),Z705⟩,⟨Z1465,(R Z5244 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2623 113),(R Z6106 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,Z6784,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z153,Z3645,(R Z6976 u105 105),Z153⟩,⟨Z940,(R Z4589 u102 102),(R (R Z7747 u98 98) u122 122),Z940⟩,⟨(R Z1737 u42 42),(R (R Z5394 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2849 127),(R Z6290 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3845,(R Z7125 u74 74),(R u15 Z314 15)⟩,⟨Z1239,(R (R Z4933 u84 84) u112 112),Z1239,Z1239⟩,⟨(R u104 Z2009 104),(R (R Z5759 u100 100) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3082,(R Z6511 u105 105),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),Z4116,(R Z7322 u98 98),(R u79 Z545 79)⟩,⟨Z1388,(R (R Z5085 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z6018,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6712 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4296 u22 22) u86 86),Z7586,(R u15 Z741 15)⟩,⟨Z1496,(R (R Z5283 u84 84) u102 102),Z1496,Z1496⟩,⟨Z2665,(R Z6134 u74 74),Z2665,Z2665⟩,⟨Z3455,Z6820,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,Z6860,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4368,Z7640,(R u15 Z762 15)⟩,⟨Z1533,(R (R Z5334 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2717 49),Z6176,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3699,(R (R Z7026 u105 105) u122 122),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z993 u24 24),(R (R Z4752 u22 22) u86 86),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z1834,(R (R Z5469 u100 100) u112 112),Z1834,Z1834⟩,⟨(R u88 Z2903 88),(R Z6348 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,Z7176,(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,(R Z4970 u102 102),Z1291,Z1291⟩,⟨Z2204,Z5879,Z2204,Z2204⟩,⟨(R u63 Z3140 63),(R Z6558 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z608,(R (R (R Z4192 u22 22) u84 84) u86 86),Z7374,Z608⟩,⟨Z1409,Z5190,Z1409,Z1409⟩,⟨(R u113 Z2537 113),Z6052,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z6739 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R Z6899 u74 74),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4432 u100 100),(R Z7676 u105 105),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2774,(R Z6212 u105 105),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R (R Z7067 u74 74) u122 122),(R u65 Z237 65)⟩,⟨Z1075,(R (R (R Z4795 u22 22) u86 86) u112 112),Z1075,Z1075⟩,⟨Z1894,(R (R Z5547 u100 100) u112 112),Z1894,Z1894⟩,⟨Z2976,Z6450,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),Z3992,(R Z7226 u122 122),(R u1 Z411 1)⟩,⟨Z1307,(R Z5024 u102 102),Z1307,Z1307⟩,⟨Z2312,(R Z5959 u74 74),Z2312,Z2312⟩,⟨Z3195,Z6595,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R Z4244 u84 84),(R Z7434 u98 98),(R u79 Z658 79)⟩,⟨(R Z1441 u84 84),(R Z5223 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2574 113),(R Z6080 u105 105),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,Z6938,(R u65 Z118 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4542,(R Z7720 u105 105),(R (R Z913 u84 84) u86 86)⟩,⟨Z1655,(R (R (R (R Z5378 u22 22) u86 86) u100 100) u112 112),Z1655,Z1655⟩,⟨(R u63 Z2811 63),(R Z6254 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z284,Z3817,(R Z7105 u74 74),Z284⟩,⟨(R u88 Z1216 88),Z4910,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5663 u100 100) u102 102),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z3045 127),(R Z6490 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4076,(R Z7264 u122 122),(R Z484 u42 42)⟩,⟨Z1363,(R Z5071 u84 84),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5988,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6667 u105 105),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4273 u22 22) u86 86) u100 100),(R Z7467 u122 122),(R u110 Z712 110)⟩,⟨Z1478,(R (R Z5259 u84 84) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R Z6118 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z6792 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3654,(R Z6982 u98 98),Z159⟩,⟨(R Z964 u84 84),(R Z4617 u102 102),(R (R Z7768 u98 98) u122 122),(R Z964 u84 84)⟩,⟨Z1783,(R (R Z5407 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R (R Z7129 u74 74) u98 98),(R u15 Z320 15)⟩,⟨Z1248,(R (R Z4938 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2029,(R (R Z5784 u100 100) u112 112),Z2029,Z2029⟩,⟨(R Z3095 u44 44),Z6524,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4126 u22 22) u86 86),(R Z7333 u98 98),(R u79 Z556 79)⟩,⟨Z1393,(R Z5105 u100 100),Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6716,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4302 u22 22) u86 86),(R (R Z7591 u98 98) u105 105),(R u79 Z745 79)⟩,⟨Z1501,(R (R Z5309 u84 84) u112 112),Z1501,Z1501⟩,⟨Z2669,(R Z6140 u74 74),Z2669,Z2669⟩,⟨Z3462,(R Z6828 u122 122),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z6836,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4310 u22 22) u86 86),(R Z7604 u122 122),(R u79 Z750 79)⟩,⟨Z1510,(R (R Z5316 u22 22) u86 86),Z1510,Z1510⟩,⟨(R Z2694 u100 100),(R Z6160 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z164,Z3666,(R Z6991 u122 122),Z164⟩,⟨Z972,(R Z4680 u112 112),Z7815,Z972⟩,⟨Z1791,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1791,Z1791⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6312 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R (R Z7139 u74 74) u105 105),(R u79 Z340 79)⟩,⟨Z1262,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1262,Z1262⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5812 u102 102) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u108 Z3107 108),(R Z6530 u122 122),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z576,Z4140,(R Z7343 u98 98),Z576⟩,⟨Z1398,(R Z5128 u100 100),Z1398,Z1398⟩,⟨(R u113 Z2526 113),(R Z6030 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6722,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z6881,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4384 u100 100),(R (R Z7646 u98 98) u105 105),(R u15 Z767 15)⟩,⟨Z1545,(R (R Z5340 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2733 113),Z6192,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R Z7040 u74 74),(R u1 Z201 1)⟩,⟨Z1039,(R Z4773 u84 84),Z1039,Z1039⟩,⟨Z1873,Z5521,Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R Z6412 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3911 u22 22) u86 86),Z7185,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R Z4987 u112 112),Z1296,Z1296⟩,⟨(R u108 Z2223 108),Z5903,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z6564 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4204 u84 84),(R Z7396 u122 122),(R u15 Z620 15)⟩,⟨Z1414,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1414,Z1414⟩,⟨(R u49 Z2543 49),Z6060,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6749,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3579,Z6909,(R (R Z87 u74 74) u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4454 u112 112),(R Z7689 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1627 u24 24),(R (R (R Z5363 u22 22) u86 86) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2779 u22 22),(R Z6230 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z249,Z3767,(R Z7074 u74 74),Z249⟩,⟨Z1148,(R Z4816 u100 100),Z1148,Z1148⟩,⟨(R Z1918 u102 102),Z5587,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2989 u42 42),(R Z6456 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4010 u100 100),(R Z7237 u122 122),(R u1 Z424 1)⟩,⟨Z1325,(R Z5051 u112 112),Z1325,Z1325⟩,⟨(R u110 Z2329 110),Z5966,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3213 110),(R Z6607 u105 105),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z677,(R (R Z4256 u22 22) u86 86),(R Z7445 u98 98),Z677⟩,⟨(R Z1446 u84 84),(R Z5230 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2597 49),Z6095,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z6776,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z6965 u105 105),(R u65 Z130 65)⟩,⟨Z923,(R Z4572 u100 100),(R Z7732 u122 122),Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6270 u105 105),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3828,(R Z7110 u74 74),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1996,(R Z5723 u102 102),Z1996,Z1996⟩,⟨(R u127 Z3057 127),(R Z6495 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4092,Z7295,(R u15 Z519 15)⟩,⟨Z1371,(R (R Z5077 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6703,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7575,(R u15 Z728 15)⟩,⟨Z1483,(R Z5267 u84 84),Z1483,Z1483⟩,⟨Z2652,(R Z6125 u74 74),Z2652,Z2652⟩,⟨Z3434,Z6810,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z6842 u98 98) u105 105),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4320,(R Z7621 u105 105),(R u79 Z754 79)⟩,⟨Z1519,(R (R Z5326 u22 22) u86 86),Z1519,Z1519⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6165 u74 74) u122 122),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z172,Z3680,(R Z6998 u98 98),Z172⟩,⟨Z979,Z4724,(R Z7852 u122 122),Z979⟩,⟨(R Z1813 u100 100),Z5419,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u88 Z2892 88),Z6318,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z349,Z3874,(R Z7150 u74 74),Z349⟩,⟨Z1283,(R (R (R Z4948 u22 22) u86 86) u112 112),Z1283,Z1283⟩,⟨Z2096,(R Z5859 u112 112),Z2096,Z2096⟩,⟨(R u108 Z3117 108),(R Z6536 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z7352 u122 122),(R Z588 u44 44)⟩,⟨Z1402,(R (R Z5153 u100 100) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z6035,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6729,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z6886 u74 74),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4397,Z7652,(R u79 Z787 79)⟩,⟨(R Z1551 u86 86),(R (R Z5346 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2744 113),Z6198,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R Z7044 u74 74),(R u1 Z213 1)⟩,⟨Z1049,(R (R Z4785 u22 22) u86 86),Z1049,Z1049⟩,⟨Z1880,(R Z5532 u100 100),Z1880,Z1880⟩,⟨(R u49 Z2930 49),(R Z6428 u105 105),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3976,Z7194,(R u104 Z394 104)⟩,⟨Z1300,(R Z5002 u100 100),Z1300,Z1300⟩,⟨(R Z2241 u105 105),Z5918,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3166 127),Z6571,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4216 u84 84) u100 100),Z7420,(R u15 Z632 15)⟩,⟨Z1426,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1426,Z1426⟩,⟨(R u49 Z2547 49),Z6066,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R Z6754 u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z6920,(R u1 Z92 1)⟩,⟨(R Z885 u22 22),Z4468,(R (R Z7696 u98 98) u122 122),(R Z885 u22 22)⟩,⟨(R Z1631 u24 24),(R (R Z5368 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2801 u86 86),Z6236,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R Z7095 u74 74),(R Z268 u22 22)⟩,⟨(R u88 Z1156 88),(R (R Z4859 u100 100) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1923,(R (R Z5608 u100 100) u102 102),Z1923,Z1923⟩,⟨(R u63 Z3019 63),Z6464,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,Z4052,(R Z7247 u122 122),Z460⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5059 u84 84),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R Z2347 u105 105),Z5972,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u110 Z3223 110),Z6623,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4262 u22 22) u86 86),Z7453,(R Z693 u46 46)⟩,⟨Z1455,(R (R Z5237 u84 84) u100 100),Z1455,Z1455⟩,⟨(R u49 Z2610 49),(R Z6100 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z6781,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z149,Z3641,(R Z6972 u98 98),Z149⟩,⟨Z934,(R Z4581 u100 100),(R (R Z7740 u98 98) u122 122),Z934⟩,⟨(R Z1734 u42 42),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 Z2840 127),Z6284,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R (R Z7118 u74 74) u98 98),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4926 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u104 Z2004 104),Z5750,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3068,Z6503,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4106 u112 112),Z7305,(R u79 Z539 79)⟩,⟨Z1381,(R (R Z5082 u22 22) u86 86),Z1381,Z1381⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6006 u105 105),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3252 127),(R Z6708 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4290 u22 22) u86 86),Z7580,(R u15 Z735 15)⟩,⟨Z1493,(R (R Z5275 u84 84) u100 100),Z1493,Z1493⟩,⟨Z2657,(R (R Z6130 u74 74) u98 98),Z2657,Z2657⟩,⟨Z3451,(R Z6817 u122 122),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z6853,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4356 u112 112),(R Z7633 u98 98),(R u15 Z759 15)⟩,⟨Z1529,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2705 49),Z6170,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3686,(R Z7008 u122 122),(R (R Z190 u84 84) u100 100)⟩,⟨Z986,Z4740,Z986,Z986⟩,⟨Z1821,Z5442,Z1821,Z1821⟩,⟨(R u104 Z2899 104),Z6340,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3880,(R (R Z7171 u74 74) u122 122),(R Z375 u40 40)⟩,⟨Z1288,Z4966,Z1288,Z1288⟩,⟨(R Z2108 u42 42),Z5872,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z6546 u98 98) u105 105),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z599,(R (R (R Z4189 u22 22) u84 84) u86 86),(R Z7360 u98 98),Z599⟩,⟨Z1406,(R Z5179 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z6040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z6736 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,(R (R Z6891 u74 74) u98 98),(R u1 Z41 1)⟩,⟨(R Z810 u112 112),Z4412,Z7664,(R Z810 u112 112)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5351 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2756,Z6203,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7057 u74 74),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z4789 u22 22) u86 86) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1887,Z5541,Z1887,Z1887⟩,⟨Z2966,Z6444,Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z3984 u84 84),(R Z7217 u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1304,(R (R Z5012 u100 100) u102 102),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5955,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3184,Z6590,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z646 79),(R Z4236 u84 84),Z7426,(R u79 Z646 79)⟩,⟨Z1433,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1433,Z1433⟩,⟨(R u49 Z2551 49),Z6071,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z6762,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R Z6931 u122 122),(R u65 Z115 65)⟩,⟨(R Z889 u22 22),Z4522,Z7709,(R Z889 u22 22)⟩,⟨(R u88 Z1647 88),(R (R Z5372 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6248,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z272 u22 22),Z3810,(R Z7099 u74 74),(R Z272 u22 22)⟩,⟨(R u88 Z1162 88),(R Z4904 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1943,(R (R Z5621 u102 102) u112 112),Z1943,Z1943⟩,⟨(R u63 Z3035 63),Z6484,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4060 u22 22) u86 86),(R Z7255 u98 98),(R Z481 u42 42)⟩,⟨Z1343,(R (R Z5064 u84 84) u102 102),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5985,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3234 63),(R Z6662 u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4268 u22 22) u86 86),(R Z7462 u105 105),(R u110 Z706 110)⟩,⟨Z1466,(R Z5245 u84 84),Z1466,Z1466⟩,⟨(R u113 Z2624 113),(R Z6108 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z6785,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3647,Z6979,Z154⟩,⟨Z941,(R Z4592 u102 102),(R (R Z7756 u98 98) u105 105),Z941⟩,⟨Z1765,(R (R Z5396 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R Z6291 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R Z7126 u74 74),(R u15 Z315 15)⟩,⟨Z1241,(R Z4934 u84 84),Z1241,Z1241⟩,⟨(R u104 Z2010 104),(R (R Z5760 u100 100) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3086,(R Z6512 u105 105),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4121 u84 84),Z7329,(R u79 Z550 79)⟩,⟨Z1389,(R (R Z5086 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6019,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6713 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7587 u122 122),(R u79 Z742 79)⟩,⟨Z1497,(R (R Z5284 u84 84) u102 102),Z1497,Z1497⟩,⟨Z2666,(R Z6135 u74 74),Z2666,Z2666⟩,⟨Z3456,Z6821,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z6861,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4370,Z7641,(R u15 Z763 15)⟩,⟨Z1536,(R (R (R Z5336 u22 22) u86 86) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2719 49),Z6182,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3701,Z7034,Z194⟩,⟨(R Z995 u24 24),Z4757,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5509,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6402,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,Z7177,(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,(R Z4975 u112 112),Z1292,Z1292⟩,⟨Z2205,(R Z5882 u74 74),Z2205,Z2205⟩,⟨(R u127 Z3151 127),(R Z6559 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4196 u84 84),(R Z7376 u122 122),(R u108 Z609 108)⟩,⟨Z1410,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1410,Z1410⟩,⟨(R u113 Z2538 113),Z6054,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z6745 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R (R Z6900 u74 74) u122 122),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4436 u102 102),Z7685,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5355 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),Z6222,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R Z7069 u74 74),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4796 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1896,(R Z5548 u100 100),Z1896,Z1896⟩,⟨Z2978,Z6452,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),Z3994,Z7227,(R u1 Z414 1)⟩,⟨Z1308,(R (R Z5025 u102 102) u112 112),Z1308,Z1308⟩,⟨Z2313,(R Z5960 u74 74),Z2313,Z2313⟩,⟨(R Z3200 u46 46),Z6596,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4246 u84 84),Z7436,(R u79 Z660 79)⟩,⟨(R Z1442 u84 84),(R Z5224 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2593 u98 98) u122 122),Z6090,(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3352,Z6767,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z6943,(R u65 Z126 65)⟩,⟨(R Z914 u84 84),(R (R Z4553 u100 100) u102 102),(R Z7721 u105 105),(R Z914 u84 84)⟩,⟨Z1659,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R Z6255 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3820,(R (R Z7106 u74 74) u122 122),(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),(R Z4912 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5671 u100 100),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z3049 127),(R Z6491 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4078,Z7269,(R Z485 u42 42)⟩,⟨Z1364,(R (R Z5073 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6668 u105 105),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4274 u22 22) u86 86) u100 100),Z7486,(R u110 Z713 110)⟩,⟨Z1479,(R Z5262 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2635 113),(R Z6120 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3656,Z6983,Z160⟩,⟨(R Z965 u84 84),Z4632,Z7794,(R Z965 u84 84)⟩,⟨Z1786,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1786,Z1786⟩,⟨Z2860,Z6307,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R (R (R Z7131 u74 74) u98 98) u105 105),(R u79 Z328 79)⟩,⟨Z1251,(R (R Z4939 u22 22) u86 86),Z1251,Z1251⟩,⟨(R u104 Z2066 104),(R Z5786 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3096 u44 44),Z6525,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4127 u22 22) u86 86),Z7334,(R u79 Z557 79)⟩,⟨Z1394,(R Z5106 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6024,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6718,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4303 u22 22) u86 86),(R Z7594 u98 98),(R u79 Z746 79)⟩,⟨Z1503,(R Z5310 u84 84),Z1503,Z1503⟩,⟨Z2670,(R (R Z6146 u74 74) u105 105),Z2670,Z2670⟩,⟨Z3463,(R Z6829 u98 98),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z6837,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4311 u22 22) u86 86),(R Z7606 u105 105),(R u79 Z751 79)⟩,⟨Z1512,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1512,Z1512⟩,⟨(R Z2695 u84 84),(R Z6162 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z165,Z3668,(R Z6992 u98 98),Z165⟩,⟨Z973,Z4688,(R Z7816 u122 122),Z973⟩,⟨Z1808,(R (R Z5415 u22 22) u86 86),Z1808,Z1808⟩,⟨(R (R Z2884 u24 24) u40 40),Z6314,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7142 u74 74),(R u79 Z343 79)⟩,⟨Z1267,(R (R Z4944 u22 22) u86 86),Z1267,Z1267⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5813 u102 102) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u108 Z3114 108),(R Z6532 u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z577,Z4144,Z7345,Z577⟩,⟨Z1399,(R Z5134 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2527 113),(R Z6031 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6723,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6882 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4388 u102 102),(R Z7649 u98 98),(R u15 Z768 15)⟩,⟨(R Z1547 u86 86),(R (R Z5341 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2738 113),(R Z6194 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7041 u74 74),(R u1 Z206 1)⟩,⟨(R Z1045 u22 22),(R (R Z4774 u84 84) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1874,(R Z5522 u100 100),Z1874,Z1874⟩,⟨(R u49 Z2921 49),Z6414,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3922,Z7186,(R u88 Z391 88)⟩,⟨Z1297,Z4988,Z1297,Z1297⟩,⟨(R u108 Z2224 108),Z5906,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R (R Z6566 u98 98) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4208 u84 84),Z7412,(R u15 Z621 15)⟩,⟨Z1421,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1421,Z1421⟩,⟨(R u49 Z2544 49),(R Z6062 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z6914,Z88⟩,⟨Z864,(R Z4456 u112 112),(R (R Z7691 u98 98) u105 105),Z864⟩,⟨(R Z1628 u24 24),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2781,(R Z6231 u122 122),Z2781,Z2781⟩⟩,⟨⟨Z256,Z3769,(R Z7079 u74 74),Z256⟩,⟨(R Z1151 u24 24),(R Z4822 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1919 u102 102),(R Z5589 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2990 u42 42),Z6458,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4012 u100 100),Z7239,(R u1 Z426 1)⟩,⟨(R Z1335 u74 74),(R Z5052 u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u110 Z2330 110),Z5967,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u110 Z3217 110),(R Z6608 u105 105),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z682,(R (R Z4258 u22 22) u86 86),(R Z7450 u98 98),Z682⟩,⟨Z1447,(R (R Z5231 u84 84) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6096,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,Z6777,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z6968,Z139⟩,⟨Z924,(R (R Z4573 u100 100) u112 112),(R Z7733 u98 98),Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2829,(R Z6272 u105 105),Z2829,Z2829⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3829,(R Z7115 u74 74),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4923 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1999 u40 40),(R Z5724 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3061 127),(R Z6496 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4098,Z7296,(R u15 Z524 15)⟩,⟨Z1375,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6704,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7577 u122 122),(R u15 Z730 15)⟩,⟨Z1490,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1490,Z1490⟩,⟨Z2654,(R Z6126 u74 74),Z2654,Z2654⟩,⟨Z3436,(R Z6812 u105 105),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6845 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4324,Z7630,(R u79 Z755 79)⟩,⟨(R Z1525 u22 22),(R (R Z5327 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6166 u74 74) u122 122),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z178,Z3682,(R Z6999 u98 98),Z178⟩,⟨Z980,Z4732,Z980,Z980⟩,⟨(R Z1814 u100 100),Z5420,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6319,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z353,Z3875,(R (R Z7151 u74 74) u122 122),Z353⟩,⟨Z1285,(R (R Z4949 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2099,(R Z5863 u112 112),Z2099,Z2099⟩,⟨(R Z3119 u122 122),(R Z6538 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z589 u44 44),Z4168,(R Z7353 u98 98),(R Z589 u44 44)⟩,⟨Z1403,(R Z5154 u100 100),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6036,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6730 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R Z6888 u74 74),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4400,Z7657,(R u79 Z789 79)⟩,⟨(R Z1552 u86 86),(R (R (R Z5348 u22 22) u86 86) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2745 113),Z6199,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R Z7050 u74 74),(R u65 Z221 65)⟩,⟨Z1063,(R (R Z4786 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1881,(R Z5533 u102 102),Z1881,Z1881⟩,⟨(R u49 Z2932 49),Z6438,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3978,Z7199,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1301,(R Z5003 u102 102),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5942,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,(R Z6578 u105 105),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4220 u84 84) u102 102),(R Z7422 u122 122),(R u15 Z633 15)⟩,⟨Z1427,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1427,Z1427⟩,⟨(R u49 Z2548 49),Z6067,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,Z6755,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3598,Z6921,(R u1 Z100 1)⟩,⟨(R Z886 u22 22),(R Z4476 u100 100),Z7702,(R Z886 u22 22)⟩,⟨(R u88 Z1643 88),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6242,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z269,Z3793,(R Z7096 u74 74),Z269⟩,⟨(R u88 Z1158 88),(R (R Z4872 u102 102) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1930,(R (R Z5613 u100 100) u112 112),Z1930,Z1930⟩,⟨(R u63 Z3024 63),(R Z6470 u105 105),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,(R Z4054 u84 84),(R Z7248 u98 98),Z470⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5061 u84 84),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5978,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R Z3225 u122 122),(R Z6626 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4263 u22 22) u86 86),Z7458,(R Z694 u46 46)⟩,⟨Z1456,(R Z5241 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2621 113),(R Z6102 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z6782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z150,Z3642,Z6973,Z150⟩,⟨Z935,(R Z4584 u100 100),(R Z7745 u98 98),Z935⟩,⟨Z1735,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1735,Z1735⟩,⟨(R u127 Z2841 127),Z6286,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R Z7119 u74 74),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z4927 u84 84) u100 100),Z1235,Z1235⟩,⟨(R u104 Z2006 104),(R (R Z5756 u100 100) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3071,Z6504,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R Z4108 u112 112),Z7320,(R u79 Z543 79)⟩,⟨Z1382,(R (R Z5083 u22 22) u86 86),Z1382,Z1382⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6007 u105 105),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3253 127),(R Z6710 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4292 u22 22) u86 86),(R Z7582 u105 105),(R u15 Z736 15)⟩,⟨Z1494,(R (R Z5276 u84 84) u100 100),Z1494,Z1494⟩,⟨Z2661,(R (R Z6131 u74 74) u98 98),Z2661,Z2661⟩,⟨Z3452,Z6818,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z6854,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4360,Z7634,(R u15 Z760 15)⟩,⟨Z1530,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2706 49),Z6172,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3688,Z7013,(R (R Z191 u84 84) u100 100)⟩,⟨Z990,(R Z4741 u100 100),Z990,Z990⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨(R u88 Z2900 88),Z6344,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,(R (R Z7172 u74 74) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1289,Z4968,Z1289,Z1289⟩,⟨Z2189,Z5874,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R Z6547 u98 98) u105 105),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z7361 u98 98) u122 122),(R u108 Z600 108)⟩,⟨Z1407,(R Z5187 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2535 113),Z6043,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6737 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R Z6893 u74 74),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4424,Z7665,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5352 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2761,Z6204,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7058 u74 74) u98 98),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1892,(R (R Z5542 u100 100) u102 102),Z1892,Z1892⟩,⟨Z2969,(R Z6446 u122 122),Z2969,Z2969⟩⟩,⟨⟨Z406,(R (R Z3986 u22 22) u86 86),Z7218,Z406⟩,⟨Z1305,(R (R Z5017 u100 100) u112 112),Z1305,Z1305⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z5956,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3188,Z6592,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4238 u84 84) u112 112),Z7431,(R u79 Z647 79)⟩,⟨Z1436,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1436,Z1436⟩,⟨(R u113 Z2568 113),(R Z6078 u105 105),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z6763 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z6934,(R u65 Z116 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4524,Z7710,(R (R Z911 u84 84) u86 86)⟩,⟨(R u88 Z1649 88),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2806,Z6250,Z2806,Z2806⟩⟩,⟨⟨(R Z273 u22 22),Z3813,(R (R Z7101 u74 74) u105 105),(R Z273 u22 22)⟩,⟨Z1174,(R (R Z4905 u22 22) u86 86),Z1174,Z1174⟩,⟨(R (R Z1945 u40 40) u46 46),Z5640,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z3036 63),Z6486,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4064,(R (R Z7256 u98 98) u122 122),(R Z482 u42 42)⟩,⟨Z1355,(R (R Z5069 u84 84) u112 112),Z1355,Z1355⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),Z5986,(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u63 Z3235 63),(R Z6664 u105 105),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4270 u22 22) u86 86),Z7465,(R u110 Z707 110)⟩,⟨Z1470,(R (R Z5254 u84 84) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2632 113),(R Z6110 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z6790,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z155,Z3649,Z6980,Z155⟩,⟨Z960,(R (R Z4605 u102 102) u112 112),(R Z7766 u98 98),Z960⟩,⟨Z1770,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1770,Z1770⟩,⟨(R u127 Z2852 127),(R Z6292 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3848,(R (R Z7127 u74 74) u122 122),(R u15 Z317 15)⟩,⟨Z1242,(R Z4935 u84 84),Z1242,Z1242⟩,⟨Z2015,(R (R Z5775 u100 100) u112 112),Z2015,Z2015⟩,⟨(R Z3092 u44 44),Z6521,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4124 u84 84),(R Z7331 u122 122),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5087 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6020,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6714,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7588 u98 98),(R u79 Z743 79)⟩,⟨Z1499,(R (R Z5307 u84 84) u112 112),Z1499,Z1499⟩,⟨Z2667,(R Z6136 u74 74),Z2667,Z2667⟩,⟨Z3458,Z6826,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,(R Z6862 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4372,(R Z7642 u122 122),(R u15 Z764 15)⟩,⟨Z1538,(R (R Z5337 u22 22) u86 86),Z1538,Z1538⟩,⟨(R u113 Z2727 113),Z6184,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3703,(R Z7035 u122 122),(R u1 Z195 1)⟩,⟨(R Z996 u24 24),(R Z4764 u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5510,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6406,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R Z7178 u98 98),(R u88 Z382 88)⟩,⟨Z1293,Z4976,Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R Z5883 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6560 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4198 u84 84),(R Z7385 u105 105),(R u108 Z610 108)⟩,⟨Z1411,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1411,Z1411⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z6746 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z6901,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4440,(R Z7686 u122 122),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),Z6224,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7070 u74 74),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4797 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1897,(R Z5550 u100 100),Z1897,Z1897⟩,⟨(R Z2986 u42 42),(R Z6453 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4000,(R Z7228 u98 98),(R u1 Z415 1)⟩,⟨Z1315,(R Z5028 u102 102),Z1315,Z1315⟩,⟨(R Z2317 u46 46),Z5962,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3201 u46 46),(R Z6598 u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z669,(R Z4252 u84 84),Z7441,Z669⟩,⟨Z1443,(R (R Z5225 u84 84) u100 100),Z1443,Z1443⟩,⟨Z2594,Z6091,Z2594,Z2594⟩,⟨Z3355,Z6768,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R Z6945 u122 122),(R u65 Z127 65)⟩,⟨(R Z915 u86 86),(R (R Z4556 u100 100) u102 102),(R (R Z7722 u105 105) u122 122),(R Z915 u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6256 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z7107 u74 74),(R Z295 u102 102)⟩,⟨(R u88 Z1218 88),(R Z4917 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1977,(R (R Z5708 u100 100) u102 102),Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z6492 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R Z4084 u100 100),Z7270,Z512⟩,⟨Z1366,(R (R Z5074 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5991 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6670 u105 105) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 Z717 110),(R (R (R Z4275 u22 22) u86 86) u100 100),(R Z7487 u122 122),(R u110 Z717 110)⟩,⟨Z1480,(R (R Z5264 u84 84) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R Z6121 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6807,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z6984,Z161⟩,⟨(R Z966 u84 84),(R Z4636 u112 112),(R Z7795 u122 122),(R Z966 u84 84)⟩,⟨Z1787,(R (R Z5409 u22 22) u86 86),Z1787,Z1787⟩,⟨Z2870,Z6308,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R (R Z7134 u74 74) u98 98),(R u79 Z331 79)⟩,⟨Z1254,(R (R Z4940 u22 22) u86 86),Z1254,Z1254⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R Z5792 u102 102) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z3097 u44 44),Z6526,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z562,(R (R Z4128 u22 22) u86 86),Z7340,Z562⟩,⟨Z1395,(R Z5111 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2520 49),(R Z6026 u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),Z6719,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4304 u22 22) u86 86),(R Z7595 u98 98),(R u79 Z747 79)⟩,⟨Z1504,(R (R Z5313 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2671,(R (R Z6147 u74 74) u105 105),Z2671,Z2671⟩,⟨Z3464,Z6830,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37573 ok37573)
