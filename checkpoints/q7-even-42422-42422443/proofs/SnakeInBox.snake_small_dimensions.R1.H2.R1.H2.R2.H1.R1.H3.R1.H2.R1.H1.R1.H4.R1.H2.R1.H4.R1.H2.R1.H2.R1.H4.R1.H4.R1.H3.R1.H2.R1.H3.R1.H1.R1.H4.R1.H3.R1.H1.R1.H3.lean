import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061338670) (lf 81369229656084) (lf 57349)) (node (lf 16040452263) (lf 98961684070440) (lf 8117540285406610391122) (lf 16040452263)) (node (lf 51133264076883) (lf 123159664312404) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122665) (lf 122608834707526) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 1080981571400237142) (lf 127550328700970) (lf 1171471)) (node (lf 9076653869361651826838) (lf 6863008546213539004462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004413776705437704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 1099005865245966440) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 864770298930003984) (lf 8560181064089500958776) (lf 12282159239)) (node (lf 680003) (lf 1135006070466347060) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 81370236354580) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1098953083654275080) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 8855247889082935050268) (lf 120952453726276) (lf 778267)) (node (lf 59929625469003) (lf 963875879145603136) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 972882534818578482) (lf 16040943791) (lf 16040943791)) (node (lf 3244397) (lf 120952453627916) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597579) (lf 918841538850160698) (lf 9002902902068126203924) (lf 1597579)) (node (lf 92487031319406406334308386) (lf 102260219002920) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 9298140915524447191126) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 1044946171204460618) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 6715317483540607893520) (lf 828760193340211250) (lf 44531361882121)) (node (lf 12953526453) (lf 95665565368366) (lf 12953526453) (lf 12953526453)) (node (lf 123709890977949) (lf 1098983321566609416) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 6789068426640514777096) (lf 3260675) (lf 3260675))) (node (node (lf 14563942537) (lf 8043708236831480463376) (lf 1044936275868319800) (lf 14563942537)) (node (lf 5436399685) (lf 8043744286519220420662) (lf 5436399685) (lf 5436399685)) (node (lf 16577781959) (lf 1044957719029415956) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 8560262102494514708488) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 837755300651417628) (lf 127550597431364) (lf 1826967)) (node (lf 1679562) (lf 1080969471739166784) (lf 1679562) (lf 1679562)) (node (lf 7852679251) (lf 1044940129259290680) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 1098989367538040844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 123158187737123) (lf 9002983966861419020308) (lf 9597689991)) (node (lf 64325255864371) (lf 123158993141800) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 1135039055815180400) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 14966161488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 963849490866176016) (lf 97863783186482) (lf 10403094675)) (node (lf 68723570860085) (lf 7527136372163099492404) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 12818350092) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 74772159741960) (lf 3227925) (lf 3227925))) (node (node (lf 12550643867) (lf 8855419019271705673744) (lf 111057922768956) (lf 12550643867)) (node (lf 7047159889) (lf 1008918479199895610) (lf 7047159889) (lf 7047159889)) (node (lf 131957033582820) (lf 1004418176765280294) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 91264028819468) (lf 3359055) (lf 3359055))) (node (node (lf 319523) (lf 7896134290838605381660) (lf 8560262136579375169606) (lf 319523)) (node (lf 999912930287337614) (lf 1008923977966075980) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 127556167467068) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359103) (lf 127550597431308) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2885787659) (lf 963883583041880142) (lf 9002956955159259398182) (lf 2885787659)) (node (lf 16443187381) (lf 1080981565829988392) (lf 16443187381) (lf 16443187381)) (node (lf 51133398278219) (lf 122604673400840) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 990910671653404760) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 8043591143241168617488) (lf 891813885987225656) (lf 10537312403)) (node (lf 1564855) (lf 927840487338524724) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 127558314950668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506473) (lf 8560117987306438590472) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663781805736280076) (lf 963856087935942684) (lf 108857020432452) (lf 85837127663781805736280076)) (node (lf 113813212455051) (lf 9298239979323086733370) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788191944845590604) (lf 122608834625578) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490135) (lf 101160438923276) (lf 3490135) (lf 3490135))) (node (node (lf 1035927981531652230) (lf 9298140883638609985564) (lf 9002983996548232970314) (lf 1035927981531652230)) (node (lf 50033618231379) (lf 113257751412814) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615604) (lf 118753631862852) (lf 134706416615604) (lf 134706416615604)) (node (lf 878301993364799516) (lf 801722102901522452) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 548869) (lf 878301994975412276) (lf 909808493555908628) (lf 548869)) (node (lf 1974447) (lf 98964099989544) (lf 8560280160873489334360) (lf 1974447)) (node (lf 51132995625029) (lf 123159932780628) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943320) (lf 1004421477447696454) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956875) (lf 1080983764853276707) (lf 1044943972181000234) (lf 9731956875)) (node (lf 31339772813353) (lf 1008908582789791790) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 945830694914506760) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 134155384815724) (lf 8658067521) (lf 8658067521))) (node (node (lf 12416376981) (lf 8855301925681393827856) (lf 945857082321141816) (lf 12416376981)) (node (lf 5704884293) (lf 9297996782744185028662) (lf 5704884293) (lf 5704884293)) (node (lf 1908965) (lf 1004413777510744084) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 8560181037701221892104) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614215221262) (lf 7084369465202851627036) (lf 972892974139195460) (lf 86441664369572614215221262)) (node (lf 59928820162629) (lf 105561170018368) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855513644349823500462) (lf 105015306715186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3285391) (lf 909835981346619404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 981891933633462330) (lf 972858889278717972) (lf 872488965)) (node (lf 100617462112403) (lf 1135009369000722472) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 1080981566367072342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315707) (lf 1099000918181838922) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512728588) (lf 7600761199080276983824) (lf 97861904072754) (lf 10035389081661512728588)) (node (lf 67624059232307) (lf 1008926174976098350) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218701) (lf 81370235961356) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178765) (lf 666607517010395144) (lf 3178765) (lf 3178765))) (node (node (lf 972865490509791368) (lf 963849490866536464) (lf 5369266236) (lf 972865490509791368)) (node (lf 5973352519) (lf 1080987068085960758) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 1099000914557960212) (lf 7584161895) (lf 7584161895)) (node (lf 3293509) (lf 9003056017858387312648) (lf 3293509) (lf 3293509))) (node (node (lf 4362346525) (lf 7896071240443822080028) (lf 7748542346939895201862) (lf 4362346525)) (node (lf 1695823) (lf 7896134317226884448332) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 12818350140) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 127550328799244) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 1135014321366990912) (lf 9003056024455457079316) (lf 11208351879)) (node (lf 33538930286613) (lf 113255335444520) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 105013293342740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975708) (lf 972892981051457618) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161207443) (lf 1134986279256391696) (lf 9002902918560800620594) (lf 14161207443)) (node (lf 68723839311901) (lf 8043645206227906461748) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 122608834625548) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 6789203534629336137736) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 123154966970384) (lf 127550328799292) (lf 12550627467)) (node (lf 12101532530699875680264) (lf 1008919578711539770) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 7449976939) (lf 105014501408806) (lf 7449976939) (lf 7449976939)) (node (lf 3539279) (lf 4563746828) (lf 3539279) (lf 3539279))) (node (node (lf 1876149) (lf 963856087936303132) (lf 1044943972449714246) (lf 1876149)) (node (lf 5436465229) (lf 1008926176989364300) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 14966161468) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473791) (lf 747678906567671828) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624369291) (lf 117653516222499) (lf 101159633616938) (lf 13624369291)) (node (lf 1499191) (lf 1080983764853276712) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 105012487602184) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 118754504335448) (lf 2105591) (lf 2105591))) (node (node (lf 12147990677) (lf 9297969740255699828752) (lf 1098979471933276216) (lf 12147990677)) (node (lf 70922862567481) (lf 98964100251700) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876163) (lf 134153237331980) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 891787497708158984) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 1134992876326158364) (lf 1044943972181000260) (lf 121506840682645)) (node (lf 8634058124478226456770) (lf 7896125303430559924288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 127556167467050) (lf 7584211047) (lf 7584211047)) (node (lf 3473755) (lf 4563894284) (lf 3473755) (lf 3473755))) (node (node (lf 57728185999369) (lf 1080949680529866780) (lf 9003056054142271029322) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 963883578008715342) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 127550328700991) (lf 8121147507) (lf 8121147507)) (node (lf 107212853379100) (lf 8560090972305744085012) (lf 107212853379100) (lf 107212853379100))))) (node (node (node (node (lf 1106053) (lf 123158390014004) (lf 990873288056537108) (lf 1106053)) (node (lf 1974417) (lf 918834384642424872) (lf 1098997064119713880) (lf 1974417)) (node (lf 46734814781461) (lf 15033368660) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 108858899685446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222795) (lf 131956429316208) (lf 127550328799274) (lf 11745222795)) (node (lf 66524279136297) (lf 1008911881324724270) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 990866691188293640) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 74771354189832) (lf 17249050865) (lf 17249050865))) (node (node (lf 14564139159) (lf 918813494458548240) (lf 101162318168120) (lf 14564139159)) (node (lf 47834057990151) (lf 864791192066850870) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 945837291984273428) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 945830694042075144) (lf 3277117) (lf 3277117))) (node (node (lf 1564833) (lf 1008906382558543900) (lf 1098993765584617540) (lf 1564833)) (node (lf 59928820162573) (lf 8855401031261475225664) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992464) (lf 122607895019576) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3457393) (lf 108858899480588) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 918839882200670272) (lf 1098959680724140052) (lf 4630618117)) (node (lf 837769598330101906) (lf 981890277923356712) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 65426781003799) (lf 123159933026394) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298289549712696230074) (lf 122610042732624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170760) (lf 1008892088101863440) (lf 97863783120946) (lf 87970662170760)) (node (lf 104466155454618) (lf 6863008549512073887796) (lf 104466155454618) (lf 104466155454618)) (node (lf 1135030266232520908) (lf 12818137100) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 9002677715489687502856) (lf 3326221) (lf 3326221))) (node (node (lf 972878685320413320) (lf 79172890951696) (lf 127550328700988) (lf 972878685320413320)) (node (lf 5973270537) (lf 7527136375461634375738) (lf 5973270537) (lf 5973270537)) (node (lf 66527500738601) (lf 860288695038050342) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457353) (lf 81367887151116) (lf 3457353) (lf 3457353))) (node (node (lf 12953329821) (lf 9298023790048298139676) (lf 972886377069412422) (lf 12953329821)) (node (lf 61028197556239) (lf 9298086866831360507980) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 122608834625596) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 115455969345548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 963882483530252364) (lf 1098969576328626214) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 117653516222504) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1777753) (lf 12818571324) (lf 1777753) (lf 1777753)) (node (lf 140754468896988) (lf 1004423677276291154) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 97863783284786) (lf 1220629)) (node (lf 11658900736126696718364) (lf 9298023803242437673012) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 141302345441441) (lf 115461539381260) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490077) (lf 8560090965708674318344) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1134986279257047056) (lf 1098993765584617532) (lf 1286173)) (node (lf 58829979639883) (lf 1135009369000935482) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 105015306240042) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 97861098684428) (lf 3277139) (lf 3277139))) (node (node (lf 56628540153895) (lf 85769960718364) (lf 1044946171204337738) (lf 56628540153895)) (node (lf 5436465169) (lf 123158993502284) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389300) (lf 122608834625604) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 918841536031588368) (lf 909808493555695636) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 42332338626565) (lf 131948912214051) (lf 5369200682) (lf 42332338626565)) (node (lf 93696104730989123407757334) (lf 138553498501160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 105012487749640) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 1099000919121363032) (lf 2056439) (lf 2056439))) (node (node (lf 5838659591) (lf 1008906381753237520) (lf 945857082321043512) (lf 5838659591)) (node (lf 11806492703664705601568) (lf 1008926175378751540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 3440943) (lf 74774038937608) (lf 3440943) (lf 3440943))) (node (node (lf 120956816408724) (lf 1008901984511967260) (lf 945866977925742660) (lf 120956816408724)) (node (lf 8634058124478159274122) (lf 918839885153534016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1004403883919212594) (lf 7449927759) (lf 7449927759)) (node (lf 3277149) (lf 118753161871372) (lf 3277149) (lf 3277149))) (node (node (lf 1333122668064743432) (lf 918829986595848232) (lf 1098993765584617552) (lf 1333122668064743432)) (node (lf 102158438020456222074355730) (lf 9298140911126400680014) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 7248535620) (lf 7986667575) (lf 7986667575)) (node (lf 1135014318951071772) (lf 828743699860488212) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1138823) (lf 107214598209590) (lf 891794095449096212) (lf 1138823)) (node (lf 32439284441139) (lf 100063611633704) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 138546787582036) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615675) (lf 111057050402890) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 138551552344184) (lf 1099005860212703274) (lf 13892968591)) (node (lf 66524816023593) (lf 963865983540953134) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 1044957718224109576) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17248952513) (lf 1044909887320064008) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416360585) (lf 8855355968876922372112) (lf 9002956965054864048184) (lf 12416360585)) (node (lf 963883583311200390) (lf 1008918478931460150) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 990873288258060308) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 74774039101448) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 7527109337371195686940) (lf 1098997064119550020) (lf 1564827)) (node (lf 59929625468941) (lf 8855419045659984740416) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345)) (node (lf 3178869) (lf 972888576092618764) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1220741) (lf 105558753960000) (lf 9002956945263654748180) (lf 1220741)) (node (lf 1089973376620322962) (lf 1135012667535654952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748167) (lf 1135026961187274842) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366077) (lf 127556167467088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422740499) (lf 819734300642836496) (lf 97861904138290) (lf 3422740499)) (node (lf 35738222026805) (lf 7527109350565335220276) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232406172) (lf 105015708942348) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3457297) (lf 828737101985300488) (lf 3457297) (lf 3457297))) (node (node (lf 3959644179) (lf 8855401004873196158992) (lf 972886377069330492) (lf 3959644179)) (node (lf 5436383241) (lf 864793391090106426) (lf 5436383241) (lf 5436383241)) (node (lf 8121032745) (lf 91265841004582) (lf 8121032745) (lf 8121032745)) (node (lf 3244363) (lf 945837291111350284) (lf 3244363) (lf 3244363))) (node (node (lf 1843361) (lf 8855355975473992138780) (lf 1098987168514834502) (lf 1843361)) (node (lf 113813078204559) (lf 1080976068271833164) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 115455096930364) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 118754504278028) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9731907719) (lf 1080976073842098252) (lf 1098969576328691750) (lf 9731907719)) (node (lf 12148170901) (lf 8053751848) (lf 12148170901) (lf 12148170901)) (node (lf 8120901717) (lf 118760074371160) (lf 8120901717) (lf 8120901717)) (node (lf 1007735) (lf 115455969452114) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645553156114) (lf 7527082309176361648144) (lf 8560262125584258891826) (lf 10182981059645553156114)) (node (lf 516151) (lf 918833288083767348) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 122610042732556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 828737102790721544) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569869) (lf 837755296490520604) (lf 1098999263142838332) (lf 51131384569869)) (node (lf 99740291179273090748661770) (lf 1008926175781404730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 14965768234) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 97863783038988) (lf 3424597) (lf 3424597))) (node (node (lf 100067236438150) (lf 8855401011470265925660) (lf 8117513259410799607882) (lf 100067236438150)) (node (lf 62127843418129) (lf 963883575726997582) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664461493) (lf 14965932100) (lf 139104664461493) (lf 139104664461493)) (node (lf 123158389719056) (lf 801722101559345172) (lf 123158389719056) (lf 123158389719056)))) (node (node (node (lf 9887797105876965343236) (lf 13087211604) (lf 5369266218) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 7527082325669036064814) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 122604673859592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 122610311331932) (lf 2023663) (lf 2023663))) (node (node (lf 1499287) (lf 7527109330774125920272) (lf 101162318069816) (lf 1499287)) (node (lf 1597507) (lf 123157382889524) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 860288693830090772) (lf 1876069) (lf 1876069)) (node (lf 3277107) (lf 945830694041976840) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 7527082315773431414812) (lf 111057922768964) (lf 270351)) (node (lf 44535388921869) (lf 1008919579114192960) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 891817741525762098) (lf 16175194343) (lf 16175194343)) (node (lf 3228003) (lf 111055641018380) (lf 3228003) (lf 3228003))) (node (node (lf 25841409253391) (lf 1135002771930857512) (lf 120953527566416) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1080977168320561230) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 134155384815684) (lf 16577781943) (lf 16577781943)) (node (lf 15033983016) (lf 8560117993903508357140) (lf 15033983016) (lf 15033983016)))))) (node (node (node (node (node (lf 90117) (lf 123158389964846) (lf 972858889278554132) (lf 90117)) (node (lf 1071961176664227982) (lf 963869282075574312) (lf 9002984000946279481426) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 1080981565829988436) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077785) (lf 945864779774967878) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 117660831383638) (lf 7248314410) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 819750795330633774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 105012487913480) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 1099005860212703327) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 7896071233846752313360) (lf 9002902921859335503928) (lf 14429642887)) (node (lf 1630403) (lf 7084387493895012302902) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 122605479165972) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 891787498379329544) (lf 3424567) (lf 3424567))) (node (node (lf 188431) (lf 810733702887145500) (lf 127550328799300) (lf 188431)) (node (lf 51132458688525) (lf 981890277923520576) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1044940128856637490) (lf 16040911055) (lf 16040911055)) (node (lf 3260781) (lf 127550328700940) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1597587) (lf 927848738104918074) (lf 909808493958610964) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 123157785034792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 1080987070233444438) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 1044957722653294666) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 6862891436130552741904) (lf 828760195219259442) (lf 10035172900632860393480)) (node (lf 105565532897460) (lf 1135002771931168814) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766861) (lf 1098953083654496264) (lf 139103053766861) (lf 139103053766861)) (node (lf 3285391) (lf 666607515668217864) (lf 3285391) (lf 3285391))) (node (node (lf 14564139169) (lf 1008919575892967440) (lf 9003056044246666379320) (lf 14564139169)) (node (lf 5973270597) (lf 1008923976489680950) (lf 5973270597) (lf 5973270597)) (node (lf 16577781927) (lf 81371108990996) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 8560280116893024223240) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 9297996768450533867548) (lf 1099005860212703300) (lf 1564815)) (node (lf 14765629642) (lf 9298239982621621616704) (lf 14765629642) (lf 14765629642)) (node (lf 7852679219) (lf 1044936275599810616) (lf 7852679219) (lf 7852679219)) (node (lf 3375481) (lf 115454224498700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10134560903) (lf 123158187761728) (lf 8560280123490093989908) (lf 10134560903)) (node (lf 33538661834773) (lf 1080976068271767592) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 105012488036360) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 134148203872319) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 123154966315024) (lf 1098976173398458418) (lf 12013707411)) (node (lf 68723570860061) (lf 7600923348458071916596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 6375899148) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1044909887320309768) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 981863891657768976) (lf 1098989367538040892) (lf 14698127515)) (node (lf 5973352457) (lf 8855355991966666555450) (lf 5973352457) (lf 5973352457)) (node (lf 15638249700) (lf 1004421475300212774) (lf 15638249700) (lf 15638249700)) (node (lf 3408207) (lf 91264834125836) (lf 3408207) (lf 3408207))) (node (node (lf 352291) (lf 1008919576698273820) (lf 972886378411655238) (lf 352291)) (node (lf 1071978770998050958) (lf 8855401037858544992332) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159669) (lf 127558314950716) (lf 66528306159669) (lf 66528306159669)) (node (lf 3383707) (lf 1099005860212703244) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033271307) (lf 981897981551394894) (lf 97860561813546) (lf 5033271307)) (node (lf 134702591025301) (lf 117655797940264) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626206978123) (lf 860268901815189512) (lf 67626206978123) (lf 67626206978123)) (node (lf 909407) (lf 1044953867785855064) (lf 909407) (lf 909407))) (node (node (lf 12147925139) (lf 1008905282241593360) (lf 101160438956088) (lf 12147925139)) (node (lf 1564847) (lf 9298086853637220974644) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 12818677772) (lf 1892581) (lf 1892581)) (node (lf 3522857) (lf 828737105475076104) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663780156267462668) (lf 123155771621404) (lf 945864778902454340) (lf 85837127663780156267462668)) (node (lf 129207314784459) (lf 1135009369001230394) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314358860) (lf 122609103093802) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359067) (lf 990893079265738764) (lf 3359067) (lf 3359067))) (node (node (lf 31338833174537) (lf 1080987066341130268) (lf 990902975944425546) (lf 31338833174537)) (node (lf 63227757764691) (lf 1135020364117213262) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 122610042732612) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 878307490923020316) (lf 7748434233061047418900) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 155655) (lf 918841538447507508) (lf 81369229721620) (lf 155655)) (node (lf 16174669969) (lf 1135006070465789992) (lf 990910672525819992) (lf 16174669969)) (node (lf 64327672045651) (lf 1080983764853276756) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 1004423676470984774) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956871) (lf 1080983764853276739) (lf 108858899480618) (lf 9731956871)) (node (lf 66524279136309) (lf 9297996778346138517550) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 1004418174752014344) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 801715503818178568) (lf 8658034801) (lf 8658034801))) (node (node (lf 14563860629) (lf 864770301345923088) (lf 972878680488017976) (lf 14563860629)) (node (lf 97926681115943859833552900) (lf 7527136373262611120182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007269) (lf 105013293219860) (lf 2007269) (lf 2007269)) (node (lf 3440955) (lf 891787500258377736) (lf 3440955) (lf 3440955))) (node (node (lf 1319067) (lf 7527091322972686172188) (lf 990907372917112900) (lf 1319067)) (node (lf 44535388872717) (lf 1135012667535818816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 122607492759602) (lf 1974385) (lf 1974385)) (node (lf 3375473) (lf 108857020432396) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 123158390063162) (lf 990873288056635412) (lf 1409359877)) (node (lf 133602945179827) (lf 918839882200645672) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 9298239994716249522262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250203) (lf 115455096930384) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512728584) (lf 702640712344371216) (lf 972875381952970802) (lf 10035389081661512728584)) (node (lf 94905178124558541550665754) (lf 1080987067549089838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 122605478772748) (lf 123709890863261) (lf 123709890863261)) (node (lf 3244301) (lf 7748299118475156291592) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320429716) (lf 981863889644453904) (lf 115454224400444) (lf 972878685320429716)) (node (lf 7047094343) (lf 123157517107254) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 105014500868134) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 1098953083654602760) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 1008911880116764700) (lf 909835983628353606) (lf 4362346513)) (node (lf 44535523139655) (lf 1008919579919499340) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 6375899196) (lf 16577896691) (lf 16577896691)) (node (lf 3473785) (lf 7248412684) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355835527) (lf 927853686511222860) (lf 828753596270444582) (lf 13355835527)) (node (lf 64325524332597) (lf 123159127375912) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 12818571306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468946164) (lf 972892974609006674) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013756563) (lf 6641611572038928285712) (lf 7969903264829696196658) (lf 12013756563)) (node (lf 68723570810909) (lf 1008911881727377460) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474265) (lf 12818448396) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391773) (lf 801715504489578504) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 1135030261064368144) (lf 7248412732) (lf 14698111115)) (node (lf 12101532535098593296392) (lf 9298086856935755857978) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7315742795) (lf 122606687453222) (lf 7315742795) (lf 7315742795)) (node (lf 3293521) (lf 5369053196) (lf 3293521) (lf 3293521))) (node (node (lf 15302295684) (lf 981870486714220572) (lf 9003056051943247773766) (lf 15302295684)) (node (lf 62127843434573) (lf 8855419052257054507084) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305913909) (lf 134155384815676) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506559) (lf 7748380189865518874644) (lf 3506559) (lf 3506559)))) (node (node (node (lf 111061010333835) (lf 117660831105108) (lf 101160438923306) (lf 111061010333835)) (node (lf 31339772796967) (lf 119854821228584) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 860285394489851912) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 122610042896472) (lf 2105583) (lf 2105583))) (node (node (lf 12147925125) (lf 7084369458605781860368) (lf 891813885987291192) (lf 12147925125)) (node (lf 11806208975238779568160) (lf 1135006070466052148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 134148203995148) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 74772159889416) (lf 3260715) (lf 3260715))) (node (node (lf 87971467575444) (lf 6862972507520915324956) (lf 108858899480644) (lf 87971467575444)) (node (lf 8043708269824413548682) (lf 8043699256020504772672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 127558314950698) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 111055640952844) (lf 3490139) (lf 3490139))) (node (node (lf 1333096278779019272) (lf 9298239962830412316700) (lf 1098989367538319434) (lf 1333096278779019272)) (node (lf 102157552558725185994768402) (lf 9298122896727891165262) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 127550328922180) (lf 8121147495) (lf 8121147495)) (node (lf 963877533110681628) (lf 801722104780570644) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 1138821) (lf 107214464286772) (lf 1044916484390289428) (lf 1138821)) (node (lf 16174817425) (lf 100061195714600) (lf 1044956067077619804) (lf 16174817425)) (node (lf 64327135158293) (lf 138553498501204) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 122608834936902) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706443) (lf 15033983096) (lf 134148203872298) (lf 13892706443)) (node (lf 35737953542185) (lf 918829987132964910) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 1004423672310235144) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050849) (lf 891787497707765768) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805747849) (lf 7896125277042280857616) (lf 8117513249515194957880) (lf 10805747849)) (node (lf 127008023109831) (lf 9298023804341949300790) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 972852292208951304) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 819740902141902876) (lf 990910671452045380) (lf 1826977)) (node (lf 59929625468997) (lf 963875881427320896) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242064) (lf 105015709040696) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3482023) (lf 1098987168514752524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 918841539252813888) (lf 7969939277134040809492) (lf 4630683653)) (node (lf 1089973376620331187) (lf 123158187737128) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 103367511432038939215151174) (lf 1135030266030424154) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 120959097602128) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 8855139796094808195088) (lf 1098976173398392882) (lf 1204243)) (node (lf 137451705688242) (lf 7084369478396991160372) (lf 137451705688242) (lf 137451705688242)) (node (lf 1008927827197264028) (lf 14965620748) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375377) (lf 747672308961034248) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 1134986279256752144) (lf 7248314428) (lf 1269787)) (node (lf 7047012361) (lf 864793388674187322) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 1004403883113906214) (lf 8121098345) (lf 8121098345)) (node (lf 3490121) (lf 81368424022028) (lf 3490121) (lf 3490121))) (node (node (lf 15100813469) (lf 918820091528314908) (lf 990900775847329862) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 963882476215369804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 122609103093820) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 1098993765584617484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 981896874993221667) (lf 91264834371622) (lf 7305658333200028598407)) (node (lf 12416622771) (lf 119852807913512) (lf 12416622771) (lf 12416622771)) (node (lf 5973401685) (lf 12818571332) (lf 5973401685) (lf 5973401685)) (node (lf 1056887) (lf 1044950575089516626) (lf 1056887) (lf 1056887))) (node (node (lf 46732801187861) (lf 6715425569931664982032) (lf 1098976173398556722) (lf 46732801187861)) (node (lf 1564735) (lf 918833285667848244) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 115455096930316) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 801715507710803976) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 783712100156768284) (lf 990910671452045372) (lf 33537050976269)) (node (lf 50033081278475) (lf 8043744288718243676218) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 122607492284458) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 909824986230177804) (lf 3293523) (lf 3293523))) (node (node (lf 56628003266567) (lf 1134992876326518812) (lf 111057922818122) (lf 56628003266567)) (node (lf 62127843434513) (lf 1135030265090900044) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 111057050353732) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 107212048072720) (lf 81369229508628) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 42333143965709) (lf 131948912214083) (lf 134148203708458) (lf 42333143965709)) (node (lf 101717107957927) (lf 131949449314344) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 122604673794056) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 1044956066809110620) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 819734305072136208) (lf 972878680487919672) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 8855419039062914973748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 105013292908564) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 1098953083654209544) (lf 3506479) (lf 3506479))) (node (node (lf 120957017759892) (lf 9297942725255005323292) (lf 972888576092618820) (lf 120957017759892)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 122607492366386) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 7248248844) (lf 3318163) (lf 3318163))) (node (node (lf 10994736874783047434250) (lf 95663149137960) (lf 1044953867785797712) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 1080987069696573518) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 14966161476) (lf 16577880279) (lf 16577880279)) (node (lf 107215269134376) (lf 7305739396888977145876) (lf 107215269134376) (lf 107215269134376))))) (node (node (node (node (lf 1204359) (lf 963877534855512118) (lf 7748524305053594992660) (lf 1204359)) (node (lf 63225878470707) (lf 1135007169977434152) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610181) (lf 1008926177660452950) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332411) (lf 1004418179181199434) (lf 8255332411) (lf 8255332411))) (node (node (lf 7600842263877932630150) (lf 702640709391581200) (lf 134148204101674) (lf 7600842263877932630150)) (node (lf 106115288719541) (lf 981880382318870574) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839352759550854397980) (lf 105012488142856) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248821441) (lf 74774038544392) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563844233) (lf 918813496874467344) (lf 8560262128882793775160) (lf 14563844233)) (node (lf 1035941177349128326) (lf 918834387595395126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 1004423673115541524) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 1098953083654373384) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 837755298235498524) (lf 1044956066809086020) (lf 1826971)) (node (lf 100344237589254090412032012) (lf 1080987068757049408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248952553) (lf 105015709139000) (lf 17248952553) (lf 17248952553)) (node (lf 3228021) (lf 990902974870536204) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1105927) (lf 107215269298240) (lf 8117540251321749930004) (lf 1105927)) (node (lf 1482805) (lf 927853678659469352) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 131956428701808) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329235005) (lf 127550328922192) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 864770297587630096) (lf 945853783786160178) (lf 3422773267)) (node (lf 35738222026781) (lf 837768492375031860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 122607894986764) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 74770817564680) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 963849493148254224) (lf 1044943972181000252) (lf 6107389979)) (node (lf 7047159877) (lf 9298023806540972556346) (lf 7047159877) (lf 7047159877)) (node (lf 108807751488355205487820840) (lf 122606687125542) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293515) (lf 972858889278226444) (lf 3293515) (lf 3293515))) (node (node (lf 12953329809) (lf 918820093944234012) (lf 7969939304621831503942) (lf 12953329809)) (node (lf 131405532717199) (lf 112158239785036) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 122609640030268) (lf 16309182643) (lf 16309182643)) (node (lf 3441021) (lf 1098997064119549964) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9731907717) (lf 112163273244748) (lf 7969903258232626429990) (lf 9731907717)) (node (lf 16443154611) (lf 138546787287080) (lf 16443154611) (lf 16443154611)) (node (lf 15101272279) (lf 120959097626716) (lf 15101272279) (lf 15101272279)) (node (lf 1007727) (lf 122609640243282) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645083369476) (lf 7600869285471334072336) (lf 9002983983354093436978) (lf 10182981059645083369476)) (node (lf 516143) (lf 9298077846437966217268) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 120952655151116) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211559) (lf 7305739390291907379208) (lf 3211559) (lf 3211559))) (node (node (lf 85835946946058649289785356) (lf 864776894657396764) (lf 1099005860212703292) (lf 85835946946058649289785356)) (node (lf 99740291233316286277107722) (lf 1080987068354396218) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408036) (lf 12818350122) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 101159633616908) (lf 3359063) (lf 3359063))) (node (node (lf 126456052433063) (lf 963856090218020892) (lf 945866979670638666) (lf 126456052433063)) (node (lf 7583965201) (lf 981897974504915022) (lf 7583965201) (lf 7583965201)) (node (lf 138554908754148) (lf 115461539381316) (lf 138554908754148) (lf 138554908754148)) (node (lf 1135014318145765392) (lf 801722102096216084) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 9887797112474236461066) (lf 138551552344148) (lf 115454224400426) (lf 9887797112474236461066)) (node (lf 135801968320663) (lf 810743596075876398) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 127556167499880) (lf 2023647) (lf 2023647))) (node (node (lf 1761431) (lf 1008908580776525840) (lf 1098979471933341752) (lf 1761431)) (node (lf 565315) (lf 1135030263480287284) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1004403881905946644) (lf 7315726437) (lf 7315726437)) (node (lf 3309875) (lf 972852292208853000) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 7600869292068403839004) (lf 1098989367538040900) (lf 778273)) (node (lf 51132458688581) (lf 8855365002464456196160) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 5369266188) (lf 3309923) (lf 3309923))) (node (node (lf 61026049810471) (lf 819754091852234792) (lf 127550597431376) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 9298239990318203011150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1004413780866187334) (lf 16577650871) (lf 16577650871)) (node (lf 918841538044854318) (lf 9002839851673342902292) (lf 918841538044854318) (lf 918841538044854318)))))) (node (node (node (node (node (lf 155653) (lf 1080971124630487086) (lf 1098959680723976212) (lf 155653)) (node (lf 1581231) (lf 123157382332456) (lf 9003002015344788996178) (lf 1581231)) (node (lf 64327403610195) (lf 117655797940308) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 1004418178912763974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 1135024766928781398) (lf 134148203773994) (lf 5301739535)) (node (lf 1515577) (lf 7084387489496965791790) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 122604673957896) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 1099005867393450088) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 8043645186436697161744) (lf 7969903268128231079992) (lf 14429905047)) (node (lf 1663171) (lf 7527109351664846848054) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 891794096455729172) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 7748524298456525225992) (lf 3473719) (lf 3473719))) (node (node (lf 778263) (lf 9297969746852769595420) (lf 7248412740) (lf 778263)) (node (lf 59928551710733) (lf 123158187900992) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1044932977064927282) (lf 16040911023) (lf 16040911023)) (node (lf 3309933) (lf 7248314380) (lf 3309933) (lf 3309933)))) (node (node (node (lf 873778601320824964) (lf 107214866645050) (lf 7969903248337021779988) (lf 873778601320824964)) (node (lf 92487031319405306755432466) (lf 1080966172666970152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 123159664590934) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 111057922941002) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 7084252365015470014480) (lf 9002839868166017318962) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 1008923975952810030) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 1099000913752653832) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293443) (lf 666607516205088776) (lf 3293443) (lf 3293443))) (node (node (lf 14564139145) (lf 8855364976076177129488) (lf 108856349327420) (lf 14564139145)) (node (lf 7047012421) (lf 8855401025763917086774) (lf 7047012421) (lf 7047012421)) (node (lf 15503777959) (lf 122605479493652) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 9003001974662858768392) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627507527822) (lf 7527136358968959959068) (lf 134148204101700) (lf 8191210140627507527822)) (node (lf 14765629642) (lf 1135012667536113728) (lf 14765629642) (lf 14765629642)) (node (lf 7986896947) (lf 105015709368376) (lf 7986896947) (lf 7986896947)) (node (lf 3408249) (lf 118753162035212) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11208302727) (lf 123158390112320) (lf 9003001981259928535060) (lf 11208302727)) (node (lf 64325524299827) (lf 112158239719464) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 12818571276) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 134153237332048) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161191059) (lf 1080943082922639376) (lf 891810588123512882) (lf 14161191059)) (node (lf 35738221977629) (lf 864790090139303988) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 14965833740) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 74774038790152) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 9298140877041540218896) (lf 118753162035260) (lf 12550627475)) (node (lf 7047094281) (lf 918836586618650682) (lf 7047094281) (lf 7047094281)) (node (lf 16108036326) (lf 1044940128051331110) (lf 16108036326) (lf 16108036326)) (node (lf 3440975) (lf 91266713174028) (lf 3440975) (lf 3440975))) (node (node (lf 417827) (lf 927827293198991388) (lf 9002983994349209714758) (lf 417827)) (node (lf 1071978770998018190) (lf 963882478497087564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 12818677820) (lf 68727597867109) (lf 68727597867109)) (node (lf 3408255) (lf 134148204101644) (lf 3408255) (lf 3408255)))) (node (node (node (lf 5033517067) (lf 123159128334414) (lf 97861098684458) (lf 5033517067)) (node (lf 16443154581) (lf 1135024762163740712) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608357357961242) (lf 1004384089891045384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 1044957723592818776) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 99516339626131) (lf 8855247882485865283600) (lf 1044936275599523896) (lf 99516339626131)) (node (lf 1581121) (lf 123157382594612) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7248535564) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 9002839845076273135624) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736230924) (lf 1080949679992406044) (lf 972886377069330500) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 7600977398250670227520) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 6375997482) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 1044936275599491084) (lf 3391835) (lf 3391835))) (node (node (lf 57728185999399) (lf 123155772276764) (lf 9003002010946742485066) (lf 57728185999399)) (node (lf 63228026216531) (lf 8043744299713359953998) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908639412) (lf 120952655151172) (lf 138554908639412) (lf 138554908639412)) (node (lf 918841536836894748) (lf 7969795161945964691476) (lf 918841536836894748) (lf 918841536836894748))))) (node (node (node (node (lf 155659) (lf 107214463991860) (lf 945837291111743508) (lf 155659)) (node (lf 1581201) (lf 837769590141796392) (lf 9003002018643323879512) (lf 1581201)) (node (lf 51132995624981) (lf 119854821228628) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 1044943972181205062) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 115454224498730) (lf 11745239183)) (node (lf 35737953558569) (lf 7527136368864564609070) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 972852292678778888) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 828737101985054728) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416376969) (lf 9298023783451228373008) (lf 990893079265935416) (lf 12416376969)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 81370236452884) (lf 1892455) (lf 1892455)) (node (lf 3178813) (lf 9002902895471056437256) (lf 3178813) (lf 3178813))) (node (node (lf 1319063) (lf 819740899725983772) (lf 1044950569250865220) (lf 1319063)) (node (lf 59929625501773) (lf 8043744292016778559552) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722695761) (lf 1099000916571226162) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408241) (lf 972886377069330444) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 1135014320964337722) (lf 1044916484390387732) (lf 4630585349)) (node (lf 102816485367955) (lf 105558753935400) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400518164) (lf 1135024762164019286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846250171) (lf 122609640030288) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389081661512712200) (lf 7895909104260166680592) (lf 990889780730888242) (lf 10035389081661512712200)) (node (lf 94905178124558541550600218) (lf 123156980236334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 105014500835340) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260685) (lf 8559955857719852957704) (lf 3260685) (lf 3260685))) (node (node (lf 972878684649324680) (lf 123154966675472) (lf 118753161936956) (lf 972878684649324680)) (node (lf 5436399625) (lf 1135030263614505014) (lf 5436399625) (lf 5436399625)) (node (lf 66527500754985) (lf 860285396503117862) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375433) (lf 81366679191564) (lf 3375433) (lf 3375433))) (node (node (lf 1319069) (lf 8855301932278463594524) (lf 9002920943954426413126) (lf 1319069)) (node (lf 61028331806795) (lf 8855365009061525962828) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846332147) (lf 14965833788) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 134148203872268) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208417415) (lf 112155823800355) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 64325255864341) (lf 113257751363624) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 105015306608690) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468946140) (lf 1004421478253002834) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161240211) (lf 783705505637187600) (lf 972875381953134642) (lf 14161240211)) (node (lf 11658900736126696767540) (lf 8855301945472603127860) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 123709890961569) (lf 6375997452) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440925) (lf 801715505026449416) (lf 3440925) (lf 3440925))) (node (node (lf 14698373275) (lf 1080943083460100112) (lf 134148203872316) (lf 14698373275)) (node (lf 1663051) (lf 123157785247802) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1098983323579875366) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 127550328487948) (lf 3162451) (lf 3162451))) (node (node (lf 1368103) (lf 123155771981852) (lf 1098987168515063878) (lf 1368103)) (node (lf 44535523155985) (lf 981896877006602316) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329169461) (lf 108864469516356) (lf 68727329169461) (lf 68727329169461)) (node (lf 13086916643) (lf 9002758786880050085908) (lf 13086916643) (lf 13086916643)))) (node (node (node (lf 15944059559947) (lf 119859854393428) (lf 101162317971498) (lf 15944059559947)) (node (lf 93696104730989123407855654) (lf 131956428636200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1004400582565707784) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 1098997069152944216) (lf 2105567) (lf 2105567))) (node (node (lf 810733704834072708) (lf 7527091316375616405520) (lf 909828284765208632) (lf 810733704834072708)) (node (lf 11806492703664705601592) (lf 1008923976355463220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 134155384815628) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 972852292208787464) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 7527055294175667142684) (lf 1098987168514752580) (lf 990879889489084564)) (node (lf 8634004080183119200394) (lf 1008918479602548800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 134155384815658) (lf 7584210991) (lf 7584210991)) (node (lf 3539291) (lf 5369200652) (lf 3539291) (lf 3539291))) (node (node (lf 1333122667058085896) (lf 1134992876326813724) (lf 1044950569250865232) (lf 1333122667058085896)) (node (lf 102158438002440724053245970) (lf 1008926177123582030) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 127558314950724) (lf 8121147479) (lf 8121147479)) (node (lf 981891931620196380) (lf 9002812830075578630164) (lf 981891931620196380) (lf 981891931620196380))))) (node (node (node (node (lf 1204357) (lf 1135014320561684532) (lf 81371108769812) (lf 1204357)) (node (lf 131954281660560) (lf 123157516566568) (lf 9003056064037875679324) (lf 131954281660560)) (node (lf 51133264076869) (lf 131949449314388) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 1098987168514957382) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 138553499082876) (lf 118754504278058) (lf 11745222791)) (node (lf 66524816023605) (lf 927837186387722286) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 1044940126038065160) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 74772159496200) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416458901) (lf 8043699229632225706000) (lf 8560235107285029503032) (lf 12416458901)) (node (lf 118211393151111) (lf 918834385179476022) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 972882532805312532) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 990866690986868744) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 9297978754052024352796) (lf 1044953867785797700) (lf 1269911)) (node (lf 51132458639373) (lf 9298122889031309770816) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323209296) (lf 101161445654584) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3506545) (lf 111056043720716) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000343173) (lf 927848738507571264) (lf 8117513229723985657876) (lf 10000343173)) (node (lf 1089971177462849682) (lf 1080969471201902632) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103367511432038939215151126) (lf 1080983765390327898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732019261) (lf 120952655151184) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3422724115) (lf 9297861653864642740240) (lf 891810587452407858) (lf 3422724115)) (node (lf 1126004372998078618) (lf 7527091336166825705524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 105015306240012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408145) (lf 747672310303211528) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 8043744265628499492880) (lf 134148203774012) (lf 3959660571)) (node (lf 5973352517) (lf 1008911882130030650) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642281) (lf 105014501015590) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 909808493555515404) (lf 3539273) (lf 3539273))) (node (node (lf 1319057) (lf 7896125283639350624284) (lf 1044943972181082182) (lf 1319057)) (node (lf 100949364644900102929432590) (lf 981896874993287244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 12818448444) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 990910671452045324) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 981896882039767116) (lf 945847186716393510) (lf 1122313)) (node (lf 101716973740181) (lf 15033073704) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 12818571344) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056879) (lf 1044950569250971730) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931262867980292) (lf 6862999522521609830416) (lf 7969939293626715226162) (lf 10182836931262867980292)) (node (lf 532543) (lf 1008918478797242420) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 122609640030220) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 9002812823478508863496) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 810733698323644444) (lf 1044953867785797692) (lf 51129237020685)) (node (lf 99740291233317385855918146) (lf 1008923976758116410) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 105015708942378) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 97861903990796) (lf 3342675) (lf 3342675))) (node (node (lf 88859811120682653817520134) (lf 8043744272225569259548) (lf 1098989367538090058) (lf 88859811120682653817520134)) (node (lf 7583965261) (lf 1080976068808933452) (lf 7583965261) (lf 7583965261)) (node (lf 112434676543674628493180980) (lf 122609103093828) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 963877532305375248) (lf 1044916484390076436) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 9887580933094851559428) (lf 131954482479188) (lf 108856349327402) (lf 9887580933094851559428)) (node (lf 101717107957911) (lf 1135039055815114792) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 105012487815176) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 1044957723861254236) (lf 2056415) (lf 2056415))) (node (node (lf 1237139) (lf 9297978747454954586128) (lf 990893079265837112) (lf 1237139)) (node (lf 17248559289) (lf 981883682867068980) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 860285395295158292) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 891787497708224520) (lf 3162419) (lf 3162419))) (node (node (lf 270363) (lf 6862999529118679597084) (lf 990902974870536260) (lf 270363)) (node (lf 44535388921925) (lf 927847081992372288) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 105015306387506) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 134148203708428) (lf 3514795) (lf 3514795))) (node (node (lf 10994736881380117200906) (lf 123156979630120) (lf 118754504278096) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 123159127720014) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 134153237332036) (lf 16577880247) (lf 16577880247)) (node (lf 112163272884264) (lf 828743700665794580) (lf 112163272884264) (lf 112163272884264))))) (node (node (node (node (lf 1597575) (lf 123158390030390) (lf 8560181044298291658772) (lf 1597575)) (node (lf 63225878437907) (lf 864793387331960872) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972254741) (lf 8855419057754612645974) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 1004421477716131914) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 828760191998033970) (lf 1187857)) (node (lf 12416639157) (lf 123156979941422) (lf 12416639157) (lf 12416639157)) (node (lf 123709890977997) (lf 74774039224328) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 1098953083653816328) (lf 3162371) (lf 3162371))) (node (node (lf 14564139157) (lf 9298077826646756917264) (lf 8560280143281303289912) (lf 14564139157)) (node (lf 1035945575395639430) (lf 1080963973643927606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1044940126843371540) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 8560235080896750436360) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 7896044218846057807900) (lf 120953527566404) (lf 1237135)) (node (lf 14765629642) (lf 123158188195904) (lf 14765629642) (lf 14765629642)) (node (lf 140753663541480) (lf 945860937456959544) (lf 140753663541480) (lf 140753663541480)) (node (lf 3277173) (lf 1044946171204288524) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617319431) (lf 963877535526600768) (lf 8560262109091584475156) (lf 2617319431)) (node (lf 33538930286643) (lf 112155823800360) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748119) (lf 1135039062526099568) (lf 119311441748119) (lf 119311441748119)) (node (lf 68726792364093) (lf 127558314950736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 918813493921382416) (lf 972875381953036338) (lf 5570453523)) (node (lf 68723839311931) (lf 1008908583192444980) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 12818284556) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 74771354435592) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 9298122862643030704144) (lf 1098987168514752572) (lf 10537361555)) (node (lf 5973254153) (lf 918836584202731578) (lf 5973254153) (lf 5973254153)) (node (lf 131957033582820) (lf 1004411579695415334) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375437) (lf 81371108376588) (lf 3375437) (lf 3375437))) (node (node (lf 15100813457) (lf 9298077833243826683932) (lf 8560235114981610897478) (lf 15100813457)) (node (lf 131405532684431) (lf 1135019264605585484) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 118760074313788) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506557) (lf 1044956066809085964) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79174032212100) (lf 1135019269370642508) (lf 1044926379995037734) (lf 79174032212100)) (node (lf 134702322573461) (lf 981902372551442472) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163414) (lf 127556167467103) (lf 15034163414) (lf 15034163414)) (node (lf 1007711) (lf 1098993765584724050) (lf 1007711) (lf 1007711))) (node (node (lf 83418980840616371454885892) (lf 810727103401459728) (lf 1044932977333436466) (lf 83418980840616371454885892)) (node (lf 1581247) (lf 1008919578308886580) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 127556167467020) (lf 876645) (lf 876645)) (node (lf 3424553) (lf 828737103596027912) (lf 3424553) (lf 3424553))) (node (node (lf 85837127537679366701088780) (lf 918820090991149084) (lf 134148204101692) (lf 85837127537679366701088780)) (node (lf 120410416455883) (lf 123157785542714) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429734148749317144652) (lf 14965833770) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408215) (lf 891813885987192844) (lf 3408215) (lf 3408215))) (node (node (lf 126455515504774) (lf 9298122869240100470812) (lf 8117540281008563880010) (lf 126455515504774)) (node (lf 12396716465226540220432) (lf 123159127425102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1135041812513980596) (lf 115455096930372) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 810733699330375708) (lf 7305712375291212873748) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 9887797112474035109892) (lf 981902379597906006) (lf 118753161936938) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 1008905284254859310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 891787499385962504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 127550597431391) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 9297996761853464100880) (lf 891813886658396216) (lf 12282159251)) (node (lf 581699) (lf 1080962874669400116) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 122605479100436) (lf 7852597349) (lf 7852597349)) (node (lf 3326259) (lf 1044909887320522760) (lf 3326259) (lf 3326259))) (node (node (lf 221207) (lf 810733700471226396) (lf 115454224498756) (lf 221207)) (node (lf 59928551710789) (lf 927847084408291392) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 97862910869554) (lf 16175194287) (lf 16175194287)) (node (lf 3309929) (lf 115454224400396) (lf 3309929) (lf 3309929))) (node (node (lf 11142328850567594819598) (lf 864790088797028392) (lf 1099005860212703312) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 1135020364117508174) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1112522164304265398) (lf 108864469598278) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 95663149137955) (lf 81368424349716) (lf 95663149137955) (lf 95663149137955)))))) (node (node (node (node (node (lf 286725) (lf 1135014320159031342) (lf 891794094777991188) (lf 286725)) (node (lf 1433745) (lf 1080962874132037672) (lf 9003056058540317540434) (lf 1433745)) (node (lf 48933972369429) (lf 1135024762163740756) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 972886377539240006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301985295) (lf 123159933640794) (lf 108857020432426) (lf 5301985295)) (node (lf 35737953558581) (lf 837765193840148526) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 945860934235734024) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 134148204101727) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659209) (lf 1008911879311458320) (lf 909828287046959160) (lf 10134659209)) (node (lf 1728707) (lf 1008908583326662710) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 7969885227341442498568) (lf 3359035) (lf 3359035))) (node (node (lf 778255) (lf 6863008536317934354460) (lf 134148203872324) (lf 778255)) (node (lf 51132727140421) (lf 1080969471202066496) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 1044957721042681906) (lf 16040714415) (lf 16040714415)) (node (lf 3342701) (lf 134148203773964) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1089541) (lf 963877535123947578) (lf 909808495837659156) (lf 1089541)) (node (lf 102816619602099) (lf 102262634922024) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 1135030265761988694) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 122609103372362) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389073414974177288) (lf 7526974222785304559632) (lf 97861098766386) (lf 10035389073414974177288)) (node (lf 33539064487979) (lf 9298122879135705120814) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 105013292728332) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 828750302433935496) (lf 927820696129224720) (lf 111055641018428) (lf 828750302433935496)) (node (lf 4765294601) (lf 1008926175512969270) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 1098959680724262932) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1044909887589253128) (lf 3260741) (lf 3260741))) (node (node (lf 2214830097) (lf 864776895999770652) (lf 909835981749305414) (lf 2214830097)) (node (lf 1802445) (lf 927853679062138956) (lf 1802445) (lf 1802445)) (node (lf 8255332403) (lf 1099000916973879352) (lf 8255332403) (lf 8255332403)) (node (lf 3424633) (lf 120952453726220) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355786375) (lf 1080971125838446656) (lf 1044916484659019796) (lf 13355786375)) (node (lf 64324987412501) (lf 1135019264605519912) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 122605479125012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719069) (lf 134148203995216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013723795) (lf 79172890591248) (lf 891810590002561074) (lf 12013723795)) (node (lf 68723839311925) (lf 7896071253637961613364) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 108858027065356) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 1098953083654062088) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1080987065535823888) (lf 120952453726268) (lf 14698111123)) (node (lf 7047159817) (lf 9298077849736501100602) (lf 7047159817) (lf 7047159817)) (node (lf 16108036324) (lf 1044957720237375526) (lf 16108036324) (lf 16108036324)) (node (lf 3490127) (lf 97859890659340) (lf 3490127) (lf 3490127))) (node (node (lf 1482885) (lf 9298086840443081441308) (lf 8560280150977884684358) (lf 1482885)) (node (lf 8781650092016033906830) (lf 9298122895628379537484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 7248535612) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441023) (lf 6567788569145960087572) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13624270987) (lf 1135020368882270286) (lf 101159096746026) (lf 13624270987)) (node (lf 1098979476296319124) (lf 123159932780584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 118760074477656) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 810727105817378832) (lf 101162318004280) (lf 10537312389)) (node (lf 35738222010401) (lf 1080962874132299828) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990885) (lf 14966161420) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 74771354583048) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 85769960357916) (lf 990900775847247940) (lf 121506572230805)) (node (lf 120410416439435) (lf 918839882737614912) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 118760074313770) (lf 7584211051) (lf 7584211051)) (node (lf 3440987) (lf 101162317971468) (lf 3440987) (lf 3440987))) (node (node (lf 57727112241161) (lf 1135030261869674524) (lf 1044946171472969802) (lf 57727112241161)) (node (lf 50033618214931) (lf 1008923978100293710) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 122610311200836) (lf 2023543) (lf 2023543)) (node (lf 927848736091652124) (lf 8117369114535909539860) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534721294388) (lf 972858889278619668) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 864791188308672552) (lf 9003056061838852423768) (lf 1974465)) (node (lf 64327135158341) (lf 131956428636244) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643491687329514818043960) (lf 1044957722384859206) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892722831) (lf 1135026965952036954) (lf 118753162035242) (lf 13892722831)) (node (lf 66524816023607) (lf 864786791604420654) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1004421473286946824) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 74770817318920) (lf 8657969217) (lf 8657969217))) (node (node (lf 14563860617) (lf 7600977371862391160848) (lf 1044936275599687736) (lf 14563860617)) (node (lf 5839118407) (lf 1008911881861595190) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 122605479264276) (lf 7047274567) (lf 7047274567)) (node (lf 3244349) (lf 909801898767892488) (lf 3244349) (lf 3244349))) (node (node (lf 1319055) (lf 7896026204447548293148) (lf 115455969345604) (lf 1319055)) (node (lf 51132727140365) (lf 1008923977160769600) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323242088) (lf 105015708975160) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3441009) (lf 1044943972181000204) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409392645) (lf 918839882200645667) (lf 81371108868116) (lf 1409392645)) (node (lf 133603213615283) (lf 963875879145439272) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 1080987070501879898) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 118753631862864) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 8043483056850111528976) (lf 1044932977064640562) (lf 9731956873)) (node (lf 138001260109979) (lf 1135030263077634094) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053652125) (lf 122606686879756) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293453) (lf 666607518889443336) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320429704) (lf 1080943082922999824) (lf 120952453627964) (lf 972878685320429704)) (node (lf 7047159879) (lf 1080963974181027894) (lf 7047159879) (lf 7047159879)) (node (lf 8121032805) (lf 1004400584578973734) (lf 8121032805) (lf 8121032805)) (node (lf 3424585) (lf 801722100888010764) (lf 3424585) (lf 3424585))) (node (node (lf 10805813393) (lf 864776898415689756) (lf 945864778902536262) (lf 10805813393)) (node (lf 61028197556295) (lf 927853681478058060) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 108864469516348) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 972892974139195404) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355901063) (lf 112163272949836) (lf 1044926379994873894) (lf 13355901063)) (node (lf 64325524299797) (lf 1135020364117164072) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 105015709261880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128732) (lf 990907373118521426) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161436819) (lf 1008901983706660880) (lf 1044932977064804402) (lf 14161436819)) (node (lf 11658900734477227950108) (lf 864790092555223092) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345474209) (lf 14965932044) (lf 141302345474209) (lf 141302345474209)) (node (lf 3473693) (lf 801715505831755784) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 9298239956233342550032) (lf 972892974139195452) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 1080966172667183162) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960523) (lf 1099000915765919782) (lf 7449960523) (lf 7449960523)) (node (lf 3227987) (lf 134148203560972) (lf 3227987) (lf 3227987))) (node (node (lf 30239724216359) (lf 1080949679992766492) (lf 972888576092667978) (lf 30239724216359)) (node (lf 7583965263) (lf 1080987069562355788) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 108858027065412) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 878307490117713936) (lf 81368424202260) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 15944059559941) (lf 15033983060) (lf 4563894314) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 15033368616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 860288693024784392) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 1098997064119607384) (lf 2105535) (lf 2105535))) (node (node (lf 5838659603) (lf 7600878292670588829712) (lf 101160439021624) (lf 5838659603)) (node (lf 96718788228421268288241696) (lf 8855401024664405458996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1044909887320457224) (lf 3359023) (lf 3359023))) (node (node (lf 120957017759898) (lf 783712102706954268) (lf 111056043720772) (lf 120957017759898)) (node (lf 8634058123378647646346) (lf 8855355995265201438784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 860288695843356722) (lf 7449960495) (lf 7449960495)) (node (lf 3244381) (lf 115454224334860) (lf 3244381) (lf 3244381))) (node (node (lf 10920940896786378440712) (lf 837765192095219752) (lf 115455969345616) (lf 10920940896786378440712)) (node (lf 102158438020455122562727954) (lf 981897976518230094) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 12818677828) (lf 8121147447) (lf 8121147447)) (node (lf 123158389817372) (lf 828743699323617300) (lf 123158389817372) (lf 123158389817372))))) (node (node (node (node (lf 1597573) (lf 918841538581725238) (lf 1098959680724041748) (lf 1597573)) (node (lf 1466419) (lf 1080963973643681832) (lf 1099005860212736104) (lf 1466419)) (node (lf 64327672078421) (lf 1135039055815114836) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 1099000917913403462) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 1135039060579942512) (lf 127550597431338) (lf 13892706439)) (node (lf 66524279119913) (lf 9298086850338686091310) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 1044909887320743944) (lf 68725718491165) (lf 68725718491165)) (node (lf 17248952545) (lf 972852292208394248) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563942549) (lf 1008918476381323280) (lf 945857084065988664) (lf 14563942549)) (node (lf 1035945575865442498) (lf 7896125297933001785398) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 1004421474092253204) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1044909887320621064) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 118754504278084) (lf 1269903)) (node (lf 59928551661581) (lf 1008926176184057920) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132188991568) (lf 122607895085112) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3539313) (lf 945866977925742604) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122437) (lf 105558753935395) (lf 8560235087493820203028) (lf 1122437)) (node (lf 1089973376486105234) (lf 105561169854504) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 122610311200848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 810727101253877776) (lf 909824986230325298) (lf 5570207763)) (node (lf 137451705688218) (lf 819754096281436212) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135028616763637916) (lf 122607492284428) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3440913) (lf 8560036922513145774088) (lf 3440913) (lf 3440913))) (node (node (lf 6107144219) (lf 1008923973939544080) (lf 108857020432444) (lf 6107144219)) (node (lf 7047094341) (lf 8855301948771138011194) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 105014501081126) (lf 7584161833) (lf 7584161833)) (node (lf 3162443) (lf 81369229328396) (lf 3162443) (lf 3162443))) (node (node (lf 1581217) (lf 1008918477186629660) (lf 108858899562566) (lf 1581217)) (node (lf 131405532717255) (lf 123158993207372) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 6375997500) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 1044953867785797644) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2751602697) (lf 123158994116684) (lf 91266713419814) (lf 2751602697)) (node (lf 134702591025331) (lf 131948912214056) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901719) (lf 115461539487826) (lf 8120901719) (lf 8120901719)) (node (lf 1056863) (lf 1044957723190165586) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046450943836164) (lf 7084360451406527102992) (lf 9002956961756329164850) (lf 10182981046450943836164)) (node (lf 516155) (lf 8855355988668131672116) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 118760074313740) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490079) (lf 828737102253850632) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 819740897712603164) (lf 1098997064119550012) (lf 51131384569877)) (node (lf 99739700883462732043010058) (lf 9298122885732774887482) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 137454927306954) (lf 12818284586) (lf 137454927306954) (lf 137454927306954)) (node (lf 3391829) (lf 1044932977064558604) (lf 3391829) (lf 3391829))) (node (node (lf 100617059360903) (lf 1008923974744850460) (lf 7969939306820854759498) (lf 100617059360903)) (node (lf 5436448785) (lf 1135019264605880396) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 6375997508) (lf 139104664576181) (lf 139104664576181)) (node (lf 981891930814890000) (lf 6789203541226405904404) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 81000833945388945089052676) (lf 8053751843) (lf 111055641018410) (lf 81000833945388945089052676)) (node (lf 135802102669491) (lf 138546787581992) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 74773166587912) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 120953527591004) (lf 2056383) (lf 2056383))) (node (node (lf 1237127) (lf 7084387473004291375120) (lf 1044936275599589432) (lf 1237127)) (node (lf 1153027620231119008) (lf 1080987067951743028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1089999768121016514) (lf 1004400583371014164) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227955) (lf 74772159954952) (lf 3227955) (lf 3227955))) (node (node (lf 270359) (lf 7084360458003596869660) (lf 1044946171204288580) (lf 270359)) (node (lf 59928820162635) (lf 7896134310629814681664) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 122607492431922) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 108856349327372) (lf 3162467) (lf 3162467))) (node (node (lf 1433647) (lf 95665565057064) (lf 1098997064119550032) (lf 1433647)) (node (lf 1089990970954113218) (lf 1135030265225117774) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 134148203995204) (lf 16577781975) (lf 16577781975)) (node (lf 5637472291) (lf 7748461254658811691028) (lf 5637472291) (lf 5637472291))))) (node (node (node (node (lf 1204363) (lf 1135014320695902262) (lf 891794097328144404) (lf 1204363)) (node (lf 92484965266054652776169490) (lf 918836583665713192) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610133) (lf 981902374564741206) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599027) (lf 1004423676739420234) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361898509) (lf 6641530507245635469328) (lf 7305739413381651562546) (lf 44531361898509)) (node (lf 12953526455) (lf 1080959575597416494) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 122604674187272) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 6567707497755597504520) (lf 3227907) (lf 3227907))) (node (node (lf 12416458889) (lf 927820693713305616) (lf 9003002001051137835064) (lf 12416458889)) (node (lf 8486466157489704943750) (lf 100063611879478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1044916484390510612) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 9002956938666584981512) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 8855274910680699322396) (lf 1098999263142838340) (lf 1564823)) (node (lf 14765629642) (lf 1135030264285593664) (lf 14765629642) (lf 14765629642)) (node (lf 1990771) (lf 1004421476508172344) (lf 1990771) (lf 1990771)) (node (lf 3309941) (lf 111057922768908) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4764803079) (lf 981891934036115520) (lf 972858890620960788) (lf 4764803079)) (node (lf 31339638579221) (lf 963882476215304232) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 138553498501240) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 7248535632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659219) (lf 79170474672144) (lf 1044932977064706098) (lf 10134659219)) (node (lf 33539064504349) (lf 837768494790950964) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 14965768204) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 891787497708011528) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 1008926172962832400) (lf 972888576092618812) (lf 10537361547)) (node (lf 7046995977) (lf 7896125300132025040954) (lf 7046995977) (lf 7046995977)) (node (lf 131957033582820) (lf 1004413778718703654) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457357) (lf 1098959680723648524) (lf 3457357) (lf 3457357))) (node (node (lf 15101075617) (lf 927827290783072284) (lf 9002956972751445442630) (lf 15101075617)) (node (lf 1071978770998051014) (lf 8043744298613848326220) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 120952655151164) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 120953527566348) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 113262784577614) (lf 91266713518118) (lf 1138699)) (node (lf 12416622741) (lf 123159664312360) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 12818677855) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 1099000918718709842) (lf 974959) (lf 974959))) (node (node (lf 10182981059645553156100) (lf 7896017190651223769104) (lf 101159633649720) (lf 10182981059645553156100)) (node (lf 1564859) (lf 8855364995867386429492) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 127550328922124) (lf 942187) (lf 942187)) (node (lf 3457321) (lf 7969822176946659196936) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663781805736280084) (lf 85767544438812) (lf 909835981346619460) (lf 85837127663781805736280084)) (node (lf 129206509478091) (lf 1135030263882940474) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314408012) (lf 108864469516330) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424599) (lf 909828284765110284) (lf 3424599) (lf 3424599))) (node (node (lf 126456052375686) (lf 1008926173768138780) (lf 972888577434910794) (lf 126456052375686)) (node (lf 1728595) (lf 1080977167783460942) (lf 1728595) (lf 1728595)) (node (lf 138554908754100) (lf 122609640030276) (lf 138554908754100) (lf 138554908754100)) (node (lf 878300893853155356) (lf 7453286327881157722132) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 9887797112474236461060) (lf 123159665205334) (lf 120952453627946) (lf 9887797112474236461060)) (node (lf 9076653869361651925142) (lf 810743598491795502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 127558314983528) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 7527136352371890192400) (lf 7969885253729721565240) (lf 14429642899)) (node (lf 614467) (lf 9298239976024551850036) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 105013293121556) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 74774039003144) (lf 3375413) (lf 3375413))) (node (node (lf 221199) (lf 1008905283046899740) (lf 118753162035268) (lf 221199)) (node (lf 42336231399437) (lf 9298086860234290741312) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 1004418177570586674) (lf 16040943823) (lf 16040943823)) (node (lf 3178861) (lf 118753161936908) (lf 3178861) (lf 3178861))) (node (node (lf 11745419407) (lf 918833285130780712) (lf 134148204101712) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 981902372551442516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 108858027147334) (lf 66528440393833) (lf 66528440393833)) (node (lf 95663149309998) (lf 891794094777925652) (lf 95663149309998) (lf 95663149309998)))))))
set_option maxRecDepth 524288 in
private def p31632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131423d447f898a11fa916c3052459135626184d489a7130c26944d98986136282ac30320a94c6e183931aa5ab142c96a525d898e4972937c2e124dd4ae629292b8a6ab141c29f84ed0bb91b763d486dca6a7121c57447618eea1d82381c7a90e054d460a98e9aa69f07640ed801109c6072a9a6c1ad269705040b54fcd8e521e7a7e4cfc91f994d26362879ea68f012404a81dca0ab0144292831ea067189430f8238812b025404880249f973f2c202841f083640327e5cfcb0826103c8074fcba066109c8c443fb860e0fea7e4cfc91f96109c82a4fc98826103c7e4534583520aec9a1c13502bd4d06209918aa31b109c209918ca67f052c04481a4a67b04d425f933b07c21d8c3b287c30f721b243ae815f02ee10d2369c7210da54cee09d861d07c2119299cc62505654cde26384c308b94cd628d8542a66715e42bb84f6a6630b8407c827c8f4f1ea43d3532da65a2e1a997ceef1d32054c756532d97220f845cc532b8a3614fa7d0c37d072e3e82203d0172332101c8c85329a08a467c208920487f716ec1fd5061827e05aa82cc6910c953f367e69061082241628a8cd291cbe10446fc4f6fa00a4544208913487f7033c1fd4f319ede3cc42088f68856b0b7c15a5327831606540935325832606840935323818a0ff2990d31926394c7e335864ca63b01140ef531b898a131c1fb53198a46147c3414223838a088a98bc1ad024d4c5618380c507f54c4e31282b4968b2dc44dd82bb16894c462a681c324f54a36348928ca61f1a5417b530d860e0fea985c0f905014c268b6917b0756461a983c51b03b5492e16e81b705ed1bbe92586eea60b020c0fe42b785be0ada981c2df0c4a0ada980c14102dd4bfe34285c90c8116162c2858109ed4bf60e1806103e94be697c86e521dd136e34b84daa5f74bec8ca833322c94bee19f832723811e3657e8af50f1a2c027cdcf9b25f63e041be8fbea5f73e6c97d837b1f094bee1c08f9b9f3e3e6c1c98f78a5f315340e1806125a207d492286a8a5ef1a1c32052f581f6112a979c38306fe4672978c03125d54bbe0c5819502514bb616f85ad0b620aca032c1c300ca07d2975c50306151b961cb85030a9a0bec0e18061006207d4372830a8e531dcc39452e98316065409752e78a161772362c7730d894b962cd85990d054b8e39586c78e261b1a970c4eb09da18c2919c52524654b7e069815e8787130c04783c2a5bb0b7434d81bf05ed4b6e34d84d8a5b31a54326478d8d0e185c2ac848b0c86164c3db87b90f194b5e34482eea5ab099496252d38716028448b52d180c249fa967c5010c721582966c6f50d7d4b2e18184c9098e0c7a961c69b25854b2620f80da8deb1ec437a52c784be4b1601c81caa587130c0df84daa58306d495fc08f01614af609891850a0a47fa098c5010a06461a096c12d031a04c295dc0cf07fd09be16c826ea5730144100c20103b94ade8bf83971f494ad60a1813f06d54ace3e186eea56306440d180b08d971ee436552af836e4ab607d812ea52317bc94852aba4961d02954c6210c3e13da953c5530b114a968e99185253645ba8e9d1d306fe0df47d551d3a3a60e5c7ca52a38a0e14fa950c17f01514a7e31184a70c994a7609b8466a5370e141be8f7aa53315b42ca52978ada073c0fe52538992026492952959dee3c641cb8e94a5274a4c8c283951f554a4e1c983991ef547e67d391f9072e4602948c2d9039e15b40fe818304e14a3e30e813b05554a362bb8682a517131416f862f0d0505ce2d585e082e305c40c58172a4f7138493d8560a513091c21380b501b94a1e0a28024a50b189434146498d221922941c6230c914a0631b83990ac149fe0148391014201e2936d26d21e549f6270927b8efe1ec43bb52798a96157293bc54d0ab949d60d6812aa4e71c943c0c7a10f0149ae31c85d48dcb49ac37252718efe1572351c6a30f3a1752937c5fb020a09fa936c50922160cdc88d47378e6e49ae3d88722a4d30064009805ca4cf044c932c1070349498e2828033084e0c2a930c5b90c5e08da92fc413016e037292ec5fb020a112a361c7890d85496e39b87b10d51496630887010f861e8a92bc62308f9158e26184da8abf01340ef44dd8ac613742af4115822a04240d252558c5a0aca05fc0c1017e0692929c587078519462648587078d193e32786670ca1494607c829d024d493e26483c2a47b48f4372524d8cca16543e0924b8f861e2a924c7b10e6d491e28581ca8e7f1e4c39f52458f621b92921c007000615340f9524181f606923a8c6a30ea11be635186f8a47f158439b923d8f621dfa3d9c6870b291b6e3d986da8e7714248d046a78d4e1cea91dc6db0f661b9a37bc6f70dd31e8437446b98f261ae2081c0ff0206009291cc10101fa009291bc0f701ea009291ac623028611f2919c05103bd48c6262835d07850bc616a82f0962309542f2c0c30469177e2f284e70bbd0a1e5888295050e0a4c50c4b11a4622c441448a36a4630a2c14b8a0ea45f16c411a522d827e050c1b750eda45a441c1cb90eca45b0e141bf90f8a24f0e5c893522b831e065c0b752298842102488c5227864a0cfc19d8f06a44b0d04898522390aa48861f08850a43f19bc3338141056948761e78baaa4370f5c1e48922a433012402681a49f6b3ed47dc839524153ed61cb83931f69) (ReplayFast.packedGroup 6 0x4b6c580869515f24b740df84d909522b6403980a90d664acc94b8ab7853e2ada96dc8e71412260c0d392daa6ef1a4c9bb541b869a494aa0cc0fb089d50462848542811b48ac046941114fd0ab609a82aca82f15b494b86ef0b25505609e813f00490ab616182aca82716bc98a4279834a09e410152ab8ad60d3c2c992ab07651d0e3b28742a82315b425084ad15ea2c049ff85590e821e2c2c9540f8a6e015c9b1540d82824c0aa05c6690ce21932a04c561280f1ac43c3540582e24b5432754038d26189432653c58d120af49e252f18d1e156430c82bd27d2120c24592f0a80317cc34153ff869e15d41d953fd8b6a1a0a9fdd22d078d4fe635386d68c5b18b415b52f1a5e205ba9fbc623093e19329fac135057605829d6c2c927594fce04180a8a7e319e410142ad8c320ab29f7c69709b14fb6184916ea483131c92053eb8d124fa6178864327cf1e7438b53bb81ce4eea9f2c75f086d4f8e22d92aca7c3050c9c953df8d2612a49bd53dd832e495a9edc17f27894f6695986b2a7af067409353d58c3a0d3c23353d3a4720a029e8c08707694f3e3178480a79b17c40798436a79703e413f53818ad64e029e4c085076a0ccc2ca53c781064f16178938501514f0e1b883a08da71b4c3df53c18276187415653bf82c24d8405453bd8276119a9ddc0e100491dce1a6835d0ee62bd29dcc18f033a04a29dbc51b276b01140ee52a1a54205829d9c57d0b394ec628d81dca75f4e1417853ad8d120bc29d5c483093a2bd457481370c2e11940af84130c814ea60a1847ea74f15ac1d953a580ae02aa9d1c41322f94e86292831ca73f065c058539d837213529cdc983159e28249c5871b0f2214dc94c820714fd4e669cc83db11cd4e664c18acf27161c7439983cf15c20f0c1a6835d15ea4e5e09b848f272b185c233539386ba11fa9c8c1b909b14e3e1ae9252a71b06cc25584d88b2f0534317847e8b23165c32a8590a71706a49c4c68f05e14e1e25084d8a70b1aec38e5377895a4dda9c1c03703954e0604283b2a6ff141c2a1537d8f2216523cbc71f0f2d4dee0de84d8a6f300dc9825377836613629bac04300b94dce10888e6a6e304dc30b936f87c2119296dc057040a083c53f8afd01061a1c29b83db25324b6c055536d892a2ba29b5c57503f94da628d931ca6cf14642a153658dc61e5a9b1c0ab25b616529b0c6b90d9d4d7e3a88726a6bb185c232535b833a04ba99fc1b90ac54cf60d98562a6771ca436b530b80724c1628481caa5e70e9c1d0835d09694bc60a18af48087010402181a4801f003c36b52eb83121dea96dc6bd0f2d4b5e2bd83c4a59315ec2ce47738c2e1dca94ec08501554a6e38382aaa527033c2dd8236a523004400d80eca51b19042808642a513122499e528185c24c2a8fcc2912521101e7e584068f9700ac96447c98a024a023e3d29323f11f16262933e8f8712f499d47b9870a4bca3dbc39725e11ec6310928c8f530b6c98242b385c60aca3d0c4c325b51e4e16a92d68eeb0bec9754773897a4a723b5c37725351c860199288843f071410f42f385aa0bca0fac1c303e907ce0e181f284e30b6413841d5838207520fec2db03f90d6617f835884db0b641364225838a0892110c1c504410bbe16a82ee85db0b5417642eb85aa0baa185c2fb06150fb618083ec87d30c041f443f186020fc21f5c30107d5119e25e8466876713041d946d58e421b5238fc7210e3d1b8e39086e28d7b1c8435e41898eea0622368c7750da11d1e3ba87468e671dd43b546bb8eea1aea389c7750e651ac638986b08dfb1c4c37e400f8ee6003a3a5c7730e951abe3b986ae8ea71dcc3a947918f261e42398c7930e611b7e3c986de8eb31ea43ac475f8f521d7a397c7a90e5d1e763dc87b68ecb1ee43b247578f721d5a384c7b90e111dde3e187768d4b1f0c35247638f861d8a3adc7c30eb51d063e187408e0f1f0c38347018f861c023c4c7890f391dc63c487708e231e24388476f8f421dba39cc7a10e711c3e3d0870e8d571e8435546d98f621b6234ec7b10d391d363d8874c8ccb1f2433247c18f8a19923bdc7cb0cc91de63e386648eef1f0433244e18ef2138236cc77709c11b5e3bd84e083131b5c0c446d58db20622352c6d50311003e352800e8d431a84007469f8d3e003a34ec69d001d4ce61d3836e85570b5c15542ad85ae0ab2232c4bd08c910ce25f8432886b12fc21a4437897e10da1dac4c1076948761ea921c86af0bfc1ab435b85fe0d6a1aac2ff06a90fbe18083eea6470b7c99c5257898a495a26dc4c309b54c3e16e930ea63f19cc98f52f5898e4bd2989c2df2625492e18393228aa30a8492540658aa2019295ac30525694aee2dd92baa4c70bec931528f85ae4a3a92ac2df24a948d6253923484070b8c10143c789920f1a23cc4c508f10dc6182837086d70c141b54369860a0da21e0c4c907810efe26483be878b13241e2428185c20a02141c2e105050fde18383f6a6b30b7c15942b185be0ac21ffc30707fd0fe618383f8863b0c0c18e444f898e113a226c4c70899112e263844a84fb0b8413e427f85c209fa18fc303063d0c6e181831a862f0c0c18b431986060c621b6c30506d90dbe182836e87fb0c1c1fe4447898e111a224c4c708910bde16e82f689af130c26b53578af648c2240c4c5090111f6262847c88f7)) (q (ReplayFast.packedGroup 6 0x34ac0a98997130e34c413082531a9a192c6968639054e268a4cbcd351a922ac433b82df0cde0b744cb82a71a5a096c6a6864b0c7226c24c3cd35156219dc16f866f130e0a344ac82a7057a34b4a378968930f34d4558867705be19bc1708987054e0af4696899528df096c3254b3b956219dc16f866f05c20b74132825f04b235346988d2d1a6a35243258d2b0c720a9c5848a29051a2ceaa35c06100f951a615394678a9a4bf26a2c439262934de28c831c956351ac16f82e128c634b469b9469156234d41538d2a9a6f518c6968d3728d635346a28cef28de00cc21394670b4651c611186fb0d8a036aa33d463048e34b26a2cd4d05be0b8416e93011a8a519c696546f85be0b8405980b5046234b2a36c5af249551aea3582e105ba02341518d31051e0a444fe4d459a9a0b8416e8039039614246a2808d05461814698546b85c20b74a318d2d28d23534a33c24128cd51a6a318d2d05c20b7496a8cef047e519e1518d30a8cb00dc923546385be0b84119823109ce518600a81caa8bf0b84171945d808a0762a2dc56d0b2551661638792a8af0b5c30c8776a8ab063c0cb816aa8a70c1c4198835107a20fc41d83e1069e12148ec53fd8b724ff2321c6190c85514603981a702c1513e34b937aa89b06e407d84d70cd21132a25c5ed08ae1822a24c1bd09b5511e0ca8480a88b03ec094544380ce0e82a20c14d0c5e11f2a1fc08901160092a1ec13f027a50ee02d805900492ba63498ae8a70b4e141795439826a18641555437895250da3d0c1bf0f4150de349864ca86b06f42b154338be203cc138470b8e061c2a114d239004a08a413f54318bde09c2a17c53314d950b62998a76a857041422754298bda1832a13c13d02d5478e7cd87b922ea0e5c8f140c9819a03240d25425a3be3ee41bf91969f6b3ed48c954178542049a9f2c2df028206929e2c141056d249e49383d107b62fe2493c94d079e249a9d5c58701320f1257cc0f315f11c263848716a73718749de539992920f445fa539382824c4a2a3c5b10bc115162a284e30a8d4a860d386bb0da24a820eac03d03a94dce30b864281fb03f413e536d84fa17d411b535384324a3a980c0c304614996082844c960303ec2264afd860e0c1423d4af98be209ba57ac35d15b11d169f2874495c3051c0d24ad98cce19ac23f8acf832e493a55fc13708c929fe0cb847e94131b14376413982720aaa473c1cd03dd1dce358872a811b1dcc504808d15f21e360d993ee811b2bf43c688e7011a2b843b981af14122be426a92bf023605c2046c3cf011928265048a7f26e528260468a0915b20f5457e4a7f94122b641eb808c94131dcc2558af8930700d402180249027455c801842722591dce046877314122be40de84d90d2e2bf455f898310262b3c57c808d14121dcc0de84d90d262c04164869715fa19ac9cc4a099412023453f8abf87aa2b6253fca7f1412499456c898310262b3c0d48b010d120b24241855927d2185430c8617157e2bd4943c14d056d49964c18813159e06a458082c9278a2be2504cafd04221dce3b98a0911ce1e3457e8691260148ae311939294131dcc04688e7141229fe2548af88ee7239c0468b011412239c53f8af90ee62bf434b93908ee7260c9b6808d07a62b8453f898310262b3c0d493ad0e3a1ccc3b983a294ff2be44c18813159e06a49d687170f3a1c7436887330d120b2404693ab14130f5c56c4813841a239c3c6820f15f91e361ed808c84f303e4095408d9026505c13c808d015e084457e820714fe15b41068acf102606bc5808af90986282456c922b0f1a0af455f82df028249940b5522b828612840b74a0995f209e41068acf26a6204a046caf904f2204c0d792bf15c202c49158081041a2b3c1088afd0d1e12ac0468ad890274e6c504898304f2083456782bb157e189416f881315f2130c0de86930ac65094057805b021e01640d28149250d509613c80b1032e0ada504c98304f208341038211159e29fc5048afd03521a3c9c4871b0f2214dc94c542189ca13c42f0539ba7362c029e2d3ad0d121c7438b87330da21e749d5539b930609e49cd82c9041a2b3a9cdc279041a08445678afd0d124e6a980c64d0c9e19cc30f859d25b7141c2f04ae98952136213cd2db282e09e255bc143255509e64738ab7159e4b6c580827915fa08245048a7f01064c0456c8af903661a5c26c85630906128457a8ae9278a2afc0a0816b00ae046c1848ef6a78b185c34481ab057a04ec9e282f127d21c741c2873308cd4c0613c8afd25b62be4978c1b309564fba955c1ad02dd09e655b8acf0d12239c0d592db15f2130c0d9935315b24bc42ac8abf05be0504980816b09422bd4a1082b1056e030c3398629046a09e4040809925562b829a9c1b3095605bc9808143157e2bd415e9353228d508e14f92dc956f4b6c55b8b01282f4ddc57c4ab7841e2bf41028a7f11ce020c16d8a0925b606c43438af925ba1a6c26c84ab15b21564a0b8ab6a83b0bc40b092ed8da21c7296dd41d16024b6c56788e71306508c56c80731eda0aec55f8af90d26189432592ed0a161782a11d41d1602507c57c54218b160852a0fc4a9074d507696d8acf1306239c0d393ad0e3a2be438b879d0da21ccc34482c91eda01cc56c93ab26da451a96dc8e71306069c107820515fa282453f82db0106) (ReplayFast.packedGroup 6 0x1b5c70d854b1cb51b5e188803b06b6395c1f146a7898e1324a0e43e386a637546fc83e30c0a04746cb4607898e1324288850f0a5334ec82a8dd087c737e4a778ddf081611841f1435b862200ec1a9835b1baa37e46f18603082e0f8c23094ef1bbd0f8e2628c0c86b700ec188835307c60d6c30286031b3e046464743e7898e13246a190551c110f8e1a98e7107ce38a41ad86071b4e14a41f184e7258d14a626184c51cbe118460443e78842105473843e5898e13246a790551c2d0d6e1ad8e291ce21054a7784c51cbe118460643e3898e1314a78435b8986108460843119c3e0e8ca778e5106a619fc33684c7098a39e41c28e370b3a16345e58bc307c22ee201dc3531cca39d46f3839f06fe00c41a984ff29da394403182ff098e1314264835b17662ed45d3884d06160f941f383510e461a7436c803b062238f21adc37f06a653b472880630cfe19b42638e7906b60f841f1859d17850f8e2c68e3686b7152c27f82ff098e13144298bbf06b60f8c92486a70efe1b5c294855c9ceb3994a768675073e39d473f83371c5939fe20494da9ceb0e0ca7684c3098a377c2308bc89ccb53b470d8e1f1baa395e204839509860e945db4e3d8a1a4b2c7054e238b62030c12e82369c1f51ac3b987749bdb18246a3c7a70ef1348626384c507f24c6c00d84ed2595326634f8739298118f602392ca86a737b426384c51c7a3a14a5e83530c7a395c1fc931b003613b496583211c1d18f673f8ded0c7a388c1be94f907ca53fc64c8d470e461dd40198e751a42046c7324d479cfe37b4281863d1c460df42a582ff098e132492483590756383c82a80471a8e4b2c0e0850d0db153fe19c8dec86a73a1431e8e23098613241a98bdc9d0b37b4a7f950d1a424b54742550d884e103ca878d20a97b13142618c088d471a8c3934e75aa1a0c8c7074dc386fe0c2a670c0b7049a036a31ec4c7098a18f472b84c919c20dc400f83f89ad752f43954ce18c7a395c278931a8c7b18f46704c138986304a31ec193033635ac0b78e7f1ad639d4a8994f9098a18f46e149e189ca072a31ec63d02b2274c1f089e0aa2735ac6c3c6750cda19326b5d5131a4239fc33a819b1b860adca8b8d6b00c2153426184c5096212d41b9815101d203846f6803100fa52043588d870f0e08dc96785b11d09545e33a866d25aa192aa8ac5b1046d544e73f95131bda540601780b706021044a8087b6aa27054c6e155118c6612d2a87d4ef1cad543626384c9067a0c640238c98aa17131c26294e8aa13131c26284c9062e0c64275801906e1541e1ca830aaa0b036c9a4d3490ba9178e2d885e2aa07064c0cd816ea9f319fc336859d29f238f2a80d2e301ad53fe21384111d0a53b472b54fda6fa0bcaa7dc6ab0d3d53e626184c709922f9c1e78c22a9ef1a3c176537da6fa1c6aa7ad3e70c81323e26184c7191e115c22c8c00991f399464783451c6153ce26384c50b3e168466a94f1818a0ffaa77c4c7098a53aaa76c5af263553ae06283f8a9d30c1c95d54e799924154657541d808e0c629edc49707b201cc0d3868705924f6ca0e52878c5e4a1a9f4c6890c2e4fa2a46c50329194e8602893a0a50b1a4494254e5816a168c12380db259b4b34112539f83164e7aa71c79f0ba9521603183832909538611286f728cd0fbe26f83ee8ea7146418d46fb8ea61beaa6fc6790b39535e93e94d6a9b70f7c24194daa4bf093c0a9925ea9bb188c23c54db88f211841c18bb4a9b313b40ef54d7872216342ae54d5814247faa69c391014201faa68c063070a01e2a67c12302220692a66c4b1028612e2a65c4b1097253260a18480a983018c2a594c0a4d7093c93581530f3e1b1492f54c784e6077aa62c6250c95530e28881d4a9830e141ac54bf84e608d2a5ec6c701b552ee07d8448a97319c433494b78bb2192aa15c5fb285548fe031854b070a48fc1ac54b582920ac22a3c25d0a8d52ce234924aa9631a34a57c2ef29461832352d3ad0d4a1c52a56c1a9283952ae05e85a907dd52a61be854b0ac1529e05a80d4a94b003411254a38e3e1eba3c1c7890f05528637a870ca93f1a34306949d8f5e1c7c179549b8d1a0bcaa4cc3930ee92c164c58b0b05762c12a38c0b5006651c2a4ac2c31665524e34e86be99a31e642e84ca7a8c6524c6719301292a26c46608ca70476334465e926b0f3e1ca493183891995524616f82e12921525e1299462a6030b7c170825926015256a4985051981524e16f82e119d252462d8825b0465523e27684e70a85523618592730ab9522e1618b02a4d7104c2d0926aa91310dc18683c4a90f0cdc68547c98a9a1f22a42c46106b5520e2a68d689b9b167410a4c7598ea0ccc6e65481a8d234d637686af28d5261e69a86810cde16744c3945f05c60b749588214a8ff16bc986547d854e356a6fec327067237f2a3dc325067e31eaa3cc28d163d51de23483f6a8eb1814046547389e2177203ac6a900e949fe17082dd054538ce03080789a9b153436c4d359a6a261a6a4ce3302aa342a3e5cb3b26921f2a59dc4fd048e168c59d4d3585c20b8c9834d31a5da057a696c4391a57011c18e4cef80c649fa656c2bb05922d4259dc603083e174a558c5af0bb526c616f82e11347033c2dd8238932f036c9a485d2930f2cec6778cad156219dc16f866f032206646a48d3502d6))) (q (q (ReplayFast.packedGroup 6 0xf3c4a34d2f8aa60dc2692c51d0635346e02581a49a2f486c48b83d11755344e689894707aa245a689c3db07ae2f3a687c3d116f134262108427208533666848d0f19ce0ccc66c4d0f9a12335477b832b1df934266878ce71a123362687ccd51de93426673834522c1336666c918299cf0ce46734cf199e20c9419091fc99e3472c19b91b899cf0cfc19391b499b30d14196916899ab335478b83251e05335619b83211e11333e0cd819919934ff411b4cbb8992023c0d24cb3860614949544caf897e3092655caad01062522642c56b010a1c7438d86bb0e8e1e449e480aa98cf15fc27b4c47893a0d7457a8b3b89b2062c0c7847f0ce6493a570c5b10bb5265e034847106dd1f160da87c52876131457041af835e4afa3e4c1b105ed180e91b81268c0306a49fa454f8b46088a1f2c52706ae18042a783e506ae33140688193033636b40b5815312bd153e1f294ed0c0619d40c9819b0a4e0d5c96a8ddf016e153c63c81e91b2e09843e4816b198a35dc15a8dad02a6090c6ae82a712e9214e97180dc87cb0c941f245298a1614a23e4c2570cea066c2d882730c7b0adc119460387ca0c9469d43ef88c20fbca4246018c02180c06884c7098a18f4429842722a21f246a74853898e131469d8ddf0f930fe498d8015003613b42738c85039518f60d084c70cf6131431e8d3b1bbe0c1c95d83f9263609fc00d94d88c7b03440d084c70cf6131421391511a9e0c1c95d931b264a09fc276931c8c0718041f294ed064a377a300c0d10326066c2088413016e34ec6fc850b0a9e1f2413085ff039613b42d88dad002207746bb8243198a05ac104808d02a6255429a89808bff142c2e9c2610bc1153e39b94651b5a35dc11d85a91aba33142318df28a1f192c25a43e58a1e0f9419f86008a5309840e5450f898e132429443e784e60a8a1f2c6a71c021a9c6d886a707ca149c2878007005e054c39b8c471c260e44a408d6087cb1a9c1f2860309c64e0c2a785ff0a4e0d5c30184e32706094c62380b50b4608ec6d8812507ce2cec3cc86f5044a0a9c6b0454f8476149c1ab80d107ca13f4142860504ce542c42983010b42104c2e987990c0e35842a78e128c07149c31e8603188e542c63388530bfe0d5c39b83e5049a18146e885a1016e13fc0198411132d21362088dc28c0718f469e8045034219ec10b860304fe077a301c63d1a7a4c744268c9f07ca091c3014c9f84c25192301c125053a0f9ca32808d0c060f92633c63d18cd323e13982350036531a623c4c70992311a642c29d03bd181e1ac860698cf34f402294c6988f35ec82a8d2e90a7131c2648d4120aa3812426c52706ad1f2606893248e6f142c12d93828daf03441ab4601898e132463f905518cd17fe26384c91b324154699450f898e1324a734357800e32ac1ab8ced06a6143c66485ff29de3354263811d19b2180c21785cf880a30121abc3570bfd143e2ff8ce706a6143c26484c720aa32bc27d94ef19aa0c04a7986010dae1e6439b85cf0c06047466c47378c7232fa36bc5110a9e32ca300c40f198917fe65d8ce706a617fc2c68cce8bff4b5467683530c0a19fc336859d29de335426384c5186a30a41f08c148a9f070c27d8d4c8a1f0d5c676403b8186096411b84e70395001e1a980070076340a1c1c48f1811001e1a9800707060d64a7786750336377c2d085a91bf235dc1f1c2b71c450e0ea7784fb06b235743038ddf0386153418094d71bb10d6e17d84210f9249cc3db43578a164b1a188c5cb182d001e1a980072a12384c1958e4080770d6c1928d0680130c2c3b9807c800f00ec1888353070613eca778009072e4b540038e1b0e6e0f8a003c03b06220e0c2a5806329de00241cb800706a613ec26184c506ae1cac39286b10f0201f42b081512a2100261a984fb1baa181c6ef82ff070a4b546fc85a10011118e15394e0801336b40048d5c87c70c0496a8e291b66358c2d080098c724c42003c0311baa00c41c183850a960024003835309f653bc3038ddf25aa37e42d0927b0c7236b21c1c383006237ca1c1c463193e0f8c713838300c60bfc28787230e561ac401c854f01da054403e837f1be5153e05980c30d3a07146c5450f870653bc01c92d5039613e41ab8df288c7046c7358e4106820d4a1f1c4c7099200fc01e8e1320aa352a1c1c2650cea19b426184c50c9603a425a4359867e0c9419b8e010d4e32121abc35306764cdc6f18e1d1ce239342078dc28623340c6928d0906a60dfc33f866d0986167468783a10b1a2f3a01dc35300760c446848d0306b20d5c683835b8d4e0cfc63243579a52346c681842109fa00c4a83872324920e0c031845106b60d5c1d58d0e86b70f8c21084fd0062541c39387890e460bfc62384c70976131423084631a260c1c95d8cf7038a168c1ad85ff0c021b642a783510ef61d8428783250865143e26184c709922f9a1f1c4c7099214442878cf120aa341a1adc5a30b9e18dc69243599a52346c681842106a6130c68b860318210c46188803b06a60d6ca7783e305f613fc01883950dae0d6470d8e290812168418587230e6e1b640e18d628e6f131c26485110a1e34fc82a8dfa86b30e54018835309fe018c39b833f06b11cde1ca80310812521439b830a86b30d4c27f94ef1cbe322c21086a706163814391924906b20eac71646d7a9de) (ReplayFast.packedGroup 6 0xd14abf558fab1e56467778ee7066e3baaac7d58f068a0cfc894558fa2620ce48a452a7876e4a9aac6d237025d55862dd9560a8131534030940900f14e1e339866b0c964e1c2eb8c66a6fb1a3c9be938aaa3b06d405895792a39562e09a94acab13049c09680fb08b9561e87e8337065643aaab6c68d2ada0bcaac2c0c907f119fe299859482cb1a0433f8164a06b40d42079010a1db43b45cd55838d1e0bcaac0cbcf0612303a7c7c3271f1d55fe19c90808b1f1a3c2c7557d8d1e163cabdc797271155e60c6819d016110ce2f68432aaef14cc2c755758c2e04dc247846496c719cc335864b270e175c2c249ed98760f3c5fa49a193da0af416489a093db27b415d8b62aae706e4335957188b6158a8f1c8a3121901ae0ca819d00d648da7cdc26f02fa0aaa3dccf9b23c61ee41cc839522f155be1608b30aadb528c307556b921a0b2c46b48a39146229416188f6aa9b1a34aa65569890a1f02451c2bd0592228aab3c3cd17e550a62e4868503560a54a2c94a32851559622d812aaac719cca95938726654d869b080a4aac3033c1fe555f9dca0c9c87d555da30e46e41938f1aaab754b42275527844e549c15a55598bde0a3c98e55578b92172c4995555aaaa0b1c164889eaaab22d416288e8aaa7062c26c555183525542687cd0f120d5546162931c81cb03940b554d78ce619e4a6b554f83524c72aa6c685173d552e19090feaa931a3417744f3860613caaa3c2bd1331551628e831eaa870dfc80a44f3860a13ccaa0c08f078154fe3468b9aa63b1a3498e51b1a3620cec1a38ee6a36344c419e8eee9e270b2c5d24eeda2aa44b419f8eec9a7b34f4789917f064e46c2a9ecf1322fe0cfc8f9553b8a0e5432852c51d062d427612190a4966f2e8c4d682c3166d3fbe8748fef048e4272a95c5d720b12e4e5c984572a5554e642b83c910c954de24b848f179154d616282c713d913ce27784f2aa67154c1b655318b624b9aa97c0110026026aa96c04b06354bee2f6830f25f610daa95c45317112e4e5c984591701546e91b951b004954462f69510aa53089c9899527832a09fa74bc33f1d2d5496182839eaa470c1ca20888eaa43497c307526b845e49aaa8fc1cf28653ade0e78eb6aa3b049c07180eb287d50de0d482c505dd33c66789436aa37038c093422b853a08aa3c9c1a905921e4ca519234a87301cca1c53ed87924fb22c4c4ed09e216223e0c4c11cae18743e054a1a9420b3aa8cd4570e291b4e24a86d289e713cc2c452df826a0afc96f55178282544e11382b4aa23515c30c82c32a1f1ed432047c18eca1f02a86c5150a79319e2c18c66a46b1a142e3860ca283450491a9132aa13172c06980731e7d194e130864a8c270c1c181844680f70a3c03d422b84564f2a09dc61d027611921dac3d1010a0ed2307c6130ca6183aa83c5ed0c2153fe22c8b84a9f3050c1fe54f3857a1864a78c5c70c8153be2e585c914b5539e1cc8f7e81ff113407f8446a9b74c3424054d997ae172c56d4e5ba3e645fc19291b08e87395c3a18e5aa9af12040ca844ea9a7021c1dac0f30769530e30b81370da71904369815ea95352a455094bd8b9a0232a5bc5c90b8e2802a54c5c90b8e29ea1dac30f0be20ed287ed10f21fa0c948774cf199e2468c195916ca753129c9d45493a1220cfc83c5485820a0a0a574c1bf15d151ee0798434a8e33ea43028faca89b3a547d4833f1ef51d1602383c0876b1d141da40ff81fe0ff2a1cc30909263e02a1bccf1230d505e1139312a7ff492c97a53f58f3a1e9223fc49f08fd4fce3818270a5f7060c1da5227a5f6489a9e4d3c91e3143b61e78b789ebf43b47b38f5b06fa3d7a301c4e90c054f8e0a6814507f94f860828280a7ab11a41b451c988b2171c3094adf91ca0f4456f4f279e4e468419391c8a79346149e3c327236d496692c9432a75b43bc76e832721f9421e83c9087064e3b020bac7650e2d059606483fc82c7058c0ba8164a70f19cc33594b6942f28d41478a16a6e3109c135933b8b4651c2992d29305054c8602881dca63b0bbc98dd4a30c210c462e48310a44f3c849138efaa6233c3479483251e014b2e027844106394aee8098d0920911cc639887aa80ff0ccc19f916a80f717bc308400380fe000c03d5297a676498a942c0470ea549ae0a082b4a4cb351c308525f8f4e1e3a7b5cf6b06fa3da291ac37f1ee548aea4980dca3d746948f5837f1f89486e023831aa087168c05a82249e0f0374006807c8a9f02d42a74c8587b63212426c03310993a16280926a805300a4a694e7f83564f1a673d45f264133566738cd4999f032c6674dc38062370a73cc2df250939d6017925e9ce300c4a834e6b8a0652a263ad47b18e939960db94169cb7021c9ff4e5782764f52728c1ab27e5393624493709c830b6c94b4e3d84be49fa716c1e72985389e22d944c9c470b0ca1c4e1f8c4a50da70ec1b3270d386e0d493ac9c27128c9154e0583724f8a6fdc4a527c11ede17d87b69bab023c96b45518d2a15426d9c4c5246907ce030854d03e5367e234836e9b3302fc0764d7b8bf649926b1c5150a2e1a0a6b0c5b104ae1782137c5ef04dd353e250878c9a9b050c23e4d4b836613526a1c93f07a22fb26a0c4ef09d214f269fc04f063134f669e8339065a459269ecf0706423bea699cd3307a20f6c5f94d339246)) (q (ReplayFast.packedGroup 6 0x39be28484e31bd60cac1a283411b9e31dc6f08e5d9a5610e46ee811b024a116c6808d95082618146084e158722330a6fbc1b51975349e08d8d00994712f425f840f0b42328c3ba4ceb82363442651d35f07d113e627c8e87072233aa1aac4c1097a152c1aa44f9ac5a349c6fb803306720cdc19a832119463a0c7378e150a3234ac21c8e5d08220fac3a88727061613e42a143eb897a12fc05b83eaac5b58b46fb5635818a0092b19c45b17c958c634b84d2ac5f1a5c964562dac5a328c19a811b1cdd58b619c8df6844716a4111562b895e193ab14c46d07fa0fe42f98b00ac4f171c2ef920eac4b18e4280855aac474e0c27193b4ac4300dc022805ca433127c3d0452580a214920f0d21903c1587e83a908106663af2b0ecf7f1f1a0c947db45258a4a0c6a44cc5f7089921e627584e50a8520569fe823288cb0f7c232480d901a21ec44c85cb10292036a5e88790b922032a5ec5c7297916ce2db85b30d05586e2f986830b6e113ab0ccbbd15a617245dd56178a36077ab0ac5ad0b561a0a9d2c1ab07a24e929b5cc27057a2d52043c08726d5135e0dc869324de116c92e84d7093e55822c9c56b07a6164ab06c1ab2c19584e92f867eac2306ac042868f0ad60f4c9b1560f833a0f1292dd4d124b65302b06d38501551bbe29a868b01064a643778e40ac17197c2ca56099b3632e41c58d92ac0f0b24a5647218a0a1c842d193489c1f0e5c70756058ada020ca075603862e4294affc5210d05557e6b1853ca9df53bcaff5103aabe440aaf5c4572bd5580607380e105c602540d2813f277557fe0468a590b9a29daafec533140d2b7e25583a691b72b7c1ed83cf11b5548629995210cfd4fc69f88282abf712ac6a55211a0823eec90892032a024662afcc04b063157de2b6867e96670b041638b32abeb06ac17855df8a6615b4aef944aabe706ac3478c8505e1481e2b681fd0dde19fa8f4d1e9242a1184903467f8d1619faaf8c48707c24812af5c56b0d1614cc2ca878f0f2a1d7caf555ef81f2049a279c4f3205957b60d5956cabd71d1c97d53af83564ebc05155e98b5e0fdaaf3c5330c21412682491a2abcb114c43c55e380ba010402383c4abbf497c2ca55d7862e56be18e804b249d5686023805caa3b29642998a56a87b0a64ad0531ba6360bca992c55506d14c8e15087c8a36319cc333859ca17704146bd925d26424c92692c1b7261d0f9600c836e81bf03e414140d987ca0d4a002c0df000a03624f5c5190a81256605b80b52175194e15e895889e7402c192901884bb256c51c82c31439080615e89ea837714dc2c841658cd619e4329951d037606d402c851502ca09741038211286a13cc9c38d25160250f487e95df0a2a396c4f690ed2baa3e7c8d8828f264656ba0b2c2110ca619e4a8e8059036a080494080af040e043c33586730c96175c326851503761a0427993871a4a1f140b2959d0952575c7bc95ad21f9578652c845314c550f60da80e9287a05aa87ed0fd2b0e43dc19091009d0b00bc742553184b654c2a9fc68b2a7d11fe311847eaa57187ca9553d18aea4f42115c5f5045549ae314926aa753188c9d453e18bf64f82990c5252641514e1829452a81f0f6ca075405895e501228ac6730cd61454952864a84bb19cc3358679279603e4095825d0c95577e82e95b9172556b6ad695e12bbe2dc2af0c28d05322c6aaefc291161557761d084b2a54b17642a14f9f93da0a648764f79a54a3de47cf4f679ece57741c483911eb557767b0839721dd3d9e88890f907163d9aaedc395070e3d82aecc1ef16871b7438c488d911a257250fcb6f16860aec4dc488d943e0aec5154881910222341f08874abaf154c1b44f9f9f3e0de41c591789f3f3e141ba8f9ea36b46d48b0832f230546d619d83232369539615394e4abab455419b912caba72fcc1919136aba3011c69255cf86460cec19a91b4ab9b101c7e5841d080640e290ed21d0ede2f3a5f9c321066e44ea3b7d21d07922fca392c0451e3d126624c876f0e49572e2468c08ab9301a423a814e931b26340e7896eab8f104c7be55c5950e2a3c15d896ea093481c2089048ab87565419a83431db15476108951cab831ac43c384dc94270a3c50955bf88b2115c60155bd88b2115c4e455bb837a4afaa8ec2070ca65472ad5d5ab2b730a3414c8b2aab6f0aec5a0451f8a3e076a2c7c58f2b0556d64c882bb160d56ce4e182bb169156c60a99480ab5f283415d8956aa3b13cca8e559fab3e28d2ad6ca4514560a3c508546f8a1254328d8c6730cd651ba329c6730cd6194a7bcc76b07220e247bc4eeda3623bb22c7c7970b1d56ae5ce8291161d56a65198a15051e29ba749ce93064a3a628e5c33f064e472a88cc5390a6e30520ddc1bb261d3fde7f88ffb081e3fda78fc51f03b9080628f82009df33be4213841122313be687d841321e13aae77c8ea51d56103c7584ef99df2109c2088f1e9df33c042098ef8ab4f16842ea55a5835217b414c931cab470534989426384c604a2ad0c5352ad9567e51282bb12c95676a0c845cab170aecac54a17942e29caacdca3312c60aec511505d94de115c52f504ba09607a40f1905ca097443c0f3904aab33443c82581e71db9565e15d9558ab2b43bc76e833f221d564e29c853717a955fe80983391d59524ea498ebd1d860cdc7605493a926) (q (ReplayFast.packedGroup 6 0xd9c64e80c5060a338427c84bb08720fd423a83f3176e319c6828421078a346462d8cdb031e023c9698983192138365db840f0842393a701c4f9018a0d8c6fb8de51b5618ec3278bd29bef337c0628d38993b0d8c06284bf193a2f046dcccdf1a7337941c48e7699bf0e1c7414c9d86c6031464e8e6f097e0f5466f937b18f9337e25f8697180532761b180c509f212fc64e8bc5097e06e426c869707aa30a264ec5c70372136434b86930c932f1c1ea8c2a86c7130425f836319be0d740628be917ce13e46758beb0b8e2f621b1ccdf06ba031427c84c10c9237dc6758be117fa0d8c210863b1b550d8e32484c119be0d746fb8be1193a0d8c0628ce109f212ec62d8db91c9e34e434b85449bef192466f835d09822fd26eace4f1b73103c6f24d39860a11cc1f98e5c993b192466f835d018a0f7427c84c1193a2f82324ccdf06ba03141ee84f90c92116c2608c9d17b9341621384251bc9192666f84c106ba116c06284f91a0a2fdc31186490a89349e34886829a0b0d7426085c717b933ae349928299bf040c22d84bd181212f427c8c310b8e30cc062864e99a7023c1e24c9d9ce610846f54103897e12f427c8c1f17fe12f425f8c1b0b8e507c61040c589f212f425f80c50206327460d84a917fe30842e38c1e993b130425f849d06ba2f9a3b8cbd917d2171c5f54103818a130425e84bf020631743b88bbf17ca0f541eb8c1d1baa24d262ec4c1097e2f045f383d507ae308c6ea89368ee311a408180c509f2130425f849f0ee231745ec83091b9e377419684131a4e31da62ec0c50206338462e84f9093e1dc464e8cc78af6543264ec4bf078a023c63e83d7191324f42e3893a98fb0f5c4944c5d87ba310e70683211bd51dc625f83e997662f1c2e38bc48207031425e84bf02062f041f48bbe82070314081845d07d311c423780c507ba12ec26684cb07d20ee41db8771259634ac0d28c4318a51dc625d85190a42317434143e989760c5cb01851918b9040e06284bd097e0f541eb8c1d042224d2062c0c502060f742a28dea8207031464e8771060a116c1ee8deb19c2130425e8bed1c2215ec53385430a32146c6e793ab078a34e41968aa9033a31dc0e7844f024a2c9cab0926e818b116c64e877102060314034837109f212f46048339084e103c1f4843918f90fa60cb83c50af60f7467083e88207327427c84bd099a040c19c8c09084e103c63ecceb1911311633c83b7089d040e67083dd193a130425e84cd17da063c21c83c50cd619cc2bd84f91812109c08143e9864254347064103832212ec08b955f1a3d031664e84c1097a031422d8bec818b040c21c80c503461a041e240c5993a040c21e8439060a13e425e84bb034a019c22d8c09084e12ec19083391a0a31f40628982820732743b884f9097a12ec081836907d2103c5da838b188a0c846888cc687d312ec62b8d110642380a081c3e9193a1dc418283dd19c213e426084bd0976337c2078e5518ae334c22d8bed1c220d84688844f020600d4abc8c89014224fa688c4410772069266fc4bd08b630221f4c4f90a0a32743b88d1106e6337c20783e90ea21c9c931830b006232a266fccdf19c20c849b38e029a2312f41b780671b723444669842707162ed26dcc505081e0fa43a887271b720e2c018830a9b7312ec62281a508820c846634cdf87ba13e472a8d1f081e0fa43a8872724c60e2c66f4c9d88b632726cac339192d310e19c8c42993b36541b384f919c20f743b88c9d08de11a46dc8427081e344472a83051c22315c25d92e51bee00d419c8c889b73327427c8db926be2eda6cac4f9193a36e46ca935f87122fc26dcc46909821274251835d17ba2fdc2078e590c7236e264ec4f90982327424e84a306ba37c45fb86391b5539766b184f6993b116c64e4df7860a384408189eb089d327664e847108d21dc41ee8ce109f237ac6ee84131a0237dcb168d949bef314c182811724820ee4708959c993b11c464e8df69c23145c2f984f69bef2edc2608bdd01f6314c1eb8df71259327623783dd19c212ec2658deb18a6358c2a147718ee20d8c1b28c9d09f2330c6cac4c11756127c5d38ce59762171c5d74c9d87ba39f46f88321067238449428c9c8ee31dc41ee88791cf92fc61c58ce48ee313e45f885530aaa13ac6ca877097e3130425e835f17da12a45ed8bef97de171c5f84d958b160f7467084f9097a12ec6ca84cb0a7a31746f58683071210ec5da840f1ca9365625e8bc919870e2470a477190f2154c2aa83dd09f212f425d8c5d0ee2132c2ce8683181610ec3bece55081e37aa3b8c553098212f46178bed0b3a1a441af84b08e970e246f543ddac7a0cdc70a83dc8a7710e42348d9f09e20fda1eec3371986590c3b884f92c7a0cdc2c684fd09820d1463b81251cba365430296450a761df43a5935f07b9591601b81e52b4234e41039320ac870cdc1958dce8ee30d0419b8de089371dc424d56418d2650d2b1fc57b078558f619b8df09cbb143472e563b8d26134ab1cc3172436323421c8c88ac6f0ee4a96562d9c2a37c29afc09d014231dc743c0372b413a0e1c68df099c3338427c4e6f897e2eca6d1c3551cf90fa625e84bf0b420fa2670c4e30a1239bc19c8337066a0c8464b8e631c1a34ac21c8e55097e168425e840f07d21d54363811b024a347c6d1803319c1) (ReplayFast.packedGroup 6 0x40c670844b0ce217cc0d7924f0b2f0d9427b41af832e0ee42404103818a338426084bd097e06bc0818c1b17da2f2c189859717de380c225808f0cd224fc1ed8d268b2f040c2cb4e03820612f406281af097e306c2608bed17960c4c4438ce1249e2fbc22586690be613dc1af8bc907aa349e6178c378a8616725f7c4bd097e03ec60d4bcb8892111c0ce86790789040e25e84bf0206307c25f84bd1a4e040c6108c3709f1040e69381af018a0f7467084f902062f2c5f783130efa14f462cc1b909b5040e08180c5035e112c0c685630d2e111c6938ce109f231641898df78a7a2512081c0c5098212f433486790ac6063c081924f17b5040e06281af0cd2158c0c684490606134c99e85f70be6349c670810309f1375697682ee979b2f341eb89428207316408184b69a4f03145f24c378b8e2ffa5f2c693267d2f2e0dc85630cd219ac349844d2c1e31624a2c0c507ba30da222c2c900e652b20d7c4bd128a13e406281af1a4e11145f2933e92832f2c4a083d512292f2e1eb83db1795111625d9435037a19ac337869309aa032462c84b707f20ff41e183c509e2111491681a4928b06bc69380c507ba338425d8945286a51240de866f01920ff4276853d186f398c19a8dea928b06bc06284f9097a25142698be58d2e1a4c61b4945835e031499f81af0952349c06283dd19c213e425e84bb0cd619bc267869718b2251406483c507b60fe41898c0b0a7a2f92693c0c509f212f40c785630d2e1a4c62c808f186f25141ed8c0b186a171c61b4c59898212f45f78bda928b24ac4a185c7128906be26084bd17da06bc62c808f077224fc1eb8d0187422f2262cc597097a031427c8d2717920f546178c5918120c249258de1083e340262cc4bd18b1349e26084bd17da165c92784bf183606bc1898307018a0f7467084f906be13dc6048be50a82316661884bd181212ec2e384591866316434885b297cb398c20d8dea8b2f12f42608bed018a0f74670857b1812543425e8e6308b230c20d7c4bd09822fb425f8c1b060e03140d783c50cf22c020d7c4bd09822fb425f8c1b018a33840ce808f1132113449f86790be60f5c1df84f706be2f22081c35f09ed031626084bd097e0314081859718362fb40d78439077e55042bd893f07b630ba0d7c0c50206130425e859717da12fc60d888717ca338427c84bb193a10fc18a8313035e493c0cb818f0346023c049893f07b630bc6fb8dd52552349a6fbc16b097a221c9dd41af8b2e040c25e80c5097e306c2608bed193a0c5422088870d0215ec61783db127e06d465d8df713be505401b81ae9bef12f4081859709822fb42bd8c2f07b624fc5f284f902a237540b28af10b9630c26eac4bd13be30cc25a84951ba932761df83c10cf231760ce844e8b2f165c08180c519c212fc6fb8e03060e383462e8c9d184d31762cb80c5020637dc7018e0d060e338472e8a7f0946327462e4e5d818a165c0818df71c0638342bd84bf0872308c1ea8bc109460e72706c4bf249e0efc0cb808f087224dc61383d71c262f02701cdf70b2e040c0628ce11c06316c1818e0d1921393e31184809c1b031433984812992165c0818df71c06316c1de8681088210fc181847b0ede393c1ea83db1cba128c706894a9cbb15ec339848317ca040c670865d030205ec25c89b71682344c63381650b7a2b5410b92df057e4a6c3644e4f818a19cc24081470296165c2bd81031bee380c62d8315060611ec5f284f9187a00942519581007237742098d009c0711ec25f8c270c46128c2408bc1032e0f54927857b184537de081845d018a37dc670859718b60c0c648810317ca165c27c85c7018a37dc62d86731c0612041de868108820f6c4a48e0d83160c0c3e292be9c0715ec61d4df799c203140818597060e117421c83f318ce0efa567c3bf2a8215ec49b83db184529fe1df83c10ce629fa23dc47908f619cc56745978982040c27c8be50b2e2fdc2e38bf48edf05349e745978982040c43284bf17ce2f9406283dd19c213e425d86230b2e128c5d58df70902066456c876f25ca21e47084df78982040c27c8ce107ba03145f285970946188c25f8be708760fcc68cc4c11756219425d876f06121a449998c530d05165e26093a908a219840bd859717ea172c56e855116f256cc98e8d058532292a675c4bd18112f9608184bd1812040c2608bdd19c203145f28ceb077e0c0c6484ceb8af603140818c0f07aa336e1d08bb6993b0fcc6334be582062cee25f8c008ee3130425f877088ff1a4c23f4ad99c420dd46f543f592520f64601410388b6031427c84c1097e040c2658ad9093a127c1f48b3b17b231f41fa83c296772f9427c85c716752f9626084bf17d20fd41eb83c312752cee27c84c1097e2fac1eb83f50786322256cc4bd097e307c56c8bbf09522ffc2e38c2095b312fc25e84c117ca0f541eb8c1d2c7e24d2081c45b097a12fc56c8103177e0f541eb8c1d289e24d256cc0c5193a2b6459d4c9d88b613e426084bf17b2130425f8be90b8e33ac5f54bef898212f45f7447f893e554c23f4c91877e493c21c8313032e189c2404c5ba9ae0efa3a5c92b07b6302a315c91107b62ee2313c6270c5613da1fac3dd19c212ec33986810af6557c3a58e7c86c715ec92740c5993a116c1b18df7018a13e47018e0d09820d8c5d584bd1792))))) (q (q (q (ReplayFast.packedGroup 6 0xe8e5e0835d07450d560c384bf06aa311c5e283d707aa24ec1088c289553188c24f8683032213624a1c5191a550d560c38315897a12fc60f4187818a12f425d8315031e068c0478355030e14ac26c8943179a0f6c2548c350af658540fec1fd0bb514ae25e8c30830f12f41aa8315011e14ac49f80c508b20f6c617857b030e07f6283859c830f068c25d80c5097a023c49f83db185e15ecb0a8099155216fc331866102f6061c32b85db0bc2167429386090f461ebc959871f0aa207f45cb81cd05e60a1414793e1164d14ae18a818f2ae111ee61b8d951bd50d5618a818f2ae20d52221c2f30777528c305435586aa0c541dd83bd07ba0efc1b283050bee068c25d80c52c2a03144a284f687bb19c422181ae877b023c0d1819d09761a0c1de83030626031431385070b3a344a1dec44f08e60efa1ddc315034612ec06283552c2a065c709852f01890d5618a83bb074219e418a819d077a1134047845b0af6344a18acbf916fa0d541ee8bfd060610e421f831508f6493c1ae836725162d042288bd11886313c0a181ad277649042958c48989f2f4c4db84b9092a0b0c6df4c43a5162d0425d817b0c4636cc34189b705ba0b846298b6d16320cdcacb447b87ba0d545be8bf917fa110421c8303018a19cc340857b076e532423d876f2a76310c4db84b91682344c3e281652b1e0afc56a4c43876e0e8261bc337068a31da5fec3c111120f125fcc35501f62fe41e083c5188a11a46dc4bf986aa0f7421f8bf9076e0fca5fccba7249d2fc60c6816a97d3330c56c4ba78976337c5a5868308de34e25bec45b07b92d2e629838918bd2b665f88df0959f4fd430449c7818a12ecb0a852f8a16176a1aac3dd06aa493c22d857b097a30bc1ea8d0086ab0c141aa83dd018a14bc21c83c518ce251628387708a5f0f7422d852e9283141c2ed488b8b060c4c1e24889818a15ec1db953b0ee3590c621452f87ba114406285bf097a05ec618852f05ba0b846298b97164e0cdc147956c8a5f03141aa84bd01f631141e2831307ba10fc18284bb0d06155427b85070b3a30bc1ea83db0a662f2449f8deb1caa0d840da83390822490464b8d1f018250ea1aac3dd06aa031429785af0b6212f425d845b01f63114b0a82e1130e31346248b2704d60474627452f818a16bc25d80fb188a5854295cc570822314a1aad24f0af6139ca8687390b3e12f43a78889111630d419b852f0a561dc46e989450a964fe41aa477189ce5434b1e8739818a16bc2d8859f15b21ce23a7c0c50b5e16c42cf83d50e721634b1e4739897a12fc7108d851caa02f41f8874f0e72368a1eec0c507ba19e43b885af25e91dc633c8613018a142c63343dd87ba031425d924f078a271418985cf128113e627c87709283271c18284bd09ee0d7c5679435186e2502567c4bd17920c2470a49c79be239a420e84031a46492c72c49c5ac2a16bc4e343dd87ba1df41e28313249e0d9418280c50976271427b8103138f16ac0cf844a938b0c142d784f68efb03142e7c5070b9e1dc66f083411bd5173e062850709f1165e6f88e690806105472c84691ced0f762c780c507ba16bc33c861318cd163e28580c489f30cdc19a8e6287e7251471283751be10f7633c8d27179506f63e983e9020619e463383f30895040e3138683249e17cc2cb40c58efa031499f877d018a4e7406281030efa06f4349869725860f7433184c102f6127425084f916ea2f8c5ef89bf174e15642e744f982061df4250849d090606f43498697018a4b0c27c84c10302195c67289c50b1e15641c88b7f138e52b415d92871695163e26084f90efa1a4c0de8697138a031496183dd0ee22dfc5fe8a4f0cc605ec14c858e8ee3130427c877d0d2606f4081849d19ca1a5c4e284a1018a4b0c1ee8770938b2fec2e38bf8928b0ddc1c48dd28ee3198c260817b0b8e15645be89c50b9f0b24abe41bd99c2031408181bd0cd2184c1f4877d0d2e37da1f4c4ed0626373a0dec77d0206031427c84c1097e0fa43b8866b0d2e1a4c5f48c2d1852311c5e283d90ab224ec0de83c309aa11a472c85cf1cd11dc6062933f0ef90fa63be8103018a13e426084bf07d21dc42e38acf09a6158c24f818f17d625149274acf89f21dc42e383e90efa040c06284c1097e1a5c3498beb188e2f1c567894507851dc626084bf17b2040c3be8c47018a12fc5d9933f0d2e0fd61ea8c0287d31df408180c509f212fc33584d3286a127424f83e90ee215ec1fa8acf8b8e32241ec8c2a828f051c0124945928a106c20b84051bca11a46ee49459bc2103c2108e4b08d239823bec0c517de1df428c89448efb13043be80c509f22b3c5fa84c117ba1164725840f1bc12b3e90d80c507be380cb1c83391bc11df608180c519c21df41838acf07e6319c6e783130c4e13dc1b285569b9f319c1df83c506ca067444c84f697df2fbc6f083211c0d2fbe19483351b9d2b3e08180c517de0d7456789450a3234ac6464acf897e2b3a5f7c4bf1c191df608184bf17de1df41ae8e0d97820f541eb8c23042224da646ce031bc20ce46464e0386860cd463b477d897e2fbc08183dd19c213e47018481032e493c2bd8c012a1a1df2701c103097e2fbc43f83dd19c213e43398627077e14643be8c0097df040c0628bcb17de19e4693c673076e511c2254bef81f603145e583130606) (ReplayFast.packedGroup 6 0xc56081831503020314295845b0d2607f63be85da8303040c06285bf0b6206040fe86930d360d54228845b0cd2198425e817b0cae12fc6108b8d183e0ef4a5784bf097a0f745c64355820607f434d8693030203142d886690b7e197425e817b0cae12fc1aa8c21171a307c9ce8483077a0e8c1eec285051e4f2c59043bd897a12fc16482bd13aa487c5a943a38c824f9caa44355820603142d7866925e907f60c080c50b5e040c33484bd097e306c97a8181097a040c062866102f60d54348869903fa2e5a1aac4bd186203142d784e709da30bc29e853308f637ac72a811b1812104468f41fd986630c42288c090bbe08ac5938aa5051e277c91a926b0f5e2d6438f82bd2a9106060fe81811b7107f60fe81030cce19ac06285af035e0d740c094411a9a11f40ca81970cde2edc5a083550d22313a1aac4f509ce13b429e8d130f8a11ea0fec1030cce19ac06285af035e0d740c08d4d08fa062c349869b09aa177c2288db908b6198425f8bb3178e2f144da8b69154a08ac58b41818206031432386670cd616bc0d7835d0cba05ec32b84bf03fa06045e084b915da309c60085bf06a9060608184cb03010d5634c85df171e49ac9b5893a835f0efc0d7924e830307f408180c50c8e120c33581810cae12fc34b869b188e12841aa83bf078a023c1d183bd17222f0c4ec844512710ef606285bf0cba05ec32b84bf077a26d45b482c905e24f9c97b43bd897e0f642ac859712510e8e49e8c2b07b22f1a1aac103018a133c0fe85af09da19bc3358667097606bc9278471034a013c18e41fd820603142d7866b0cce19a425d81bd035e493c238835d25ea061e323866f0996061c25c41bd98ba0f120c3c1ad1a21040e0628187020606f40fe84e70b5a16bc1aa8c9d19d606bc927857b181e543439c853714a90d560818187097a302406281fd0b5e06f4081818706aa03ec62243558b5616c425d96152516312c6268b4d054e31420fec1bd020607f41d1835507ba319c648836506ba13dc2fb83bd11150f760818187018a07f428392c9181e0f741ae83d5176d0f761f98cda86ab1df40de81fd074612ec1aa43a3860e0c141818c5a86ab319c1f48dcf0c4e13dc1b2924f03460f7434141fd8206061c67541bd8206061c59d41038206061c25e84bf17fe311c5d983f50206061c25f81bd042224a20dec4bf030e040c25e8bff188e2ecc04e8c7c8207116c2b1818f111606440de8187018a12ec1eb83db03fa311c4278bb909f215ec283810283fb4e440de83d7013a061c06284bd09761d2c5da857b095227140fe41bd830e031425e84bb08b6158ca1a818d031e064449585cf0379061e1d1939106aa15ec1d183f1030e12f425f849f095230741ea8bbe86ab0fc41d18355030e12f425f847f050a24dc24f92dd0c932e3414c8a5c88ff1dc41f880c5097611fc16e96150aa2178223fc3f10746061c06284bd097612fc3248b8d107a127c23f8aa906ca13642d584f7031e14841e246498cc20d5432b80c50b7e0e8c324860d0f5e1c7c0bd82f28c93114499f43f18746061c06284bd097612fc3b885db0b5a16ac1f88c211c3a2774324868325160b745ab8b9505763142324c4bf07e2061c1d184bd1842311c2bd864887e303141aa87710bb616ac2d683a3030e12fc49a8e1d07e21204248874f0af60f544ec474f9c3a198425d8657097e1a0c94582dd05c206444ce89a9131e158ca79828f08a21eec3d3923487e303143b885db0b5616bc2d6859f15c2177c11d84bd097612fc3a7868318ae313405e83f10eaa1bf411282c318a11d3e1d1933f074615ec3b880c506aa176c2ef81870cc212fc228874f0456297c5528889164b0a8496e4aa5851e1e4a52fc3d5164922261ea8b908e9f0e8c49a8c470af6061c25f8bc30d0203143b885db0b5a12ecaaf88890e9d24d606283550ee2176c57083a3030e16fc330865d097a12ec32b84bf154a0dcc9c68481092a06e42b18451169658542bd8c1d14be0f6c5c6820d12692d2e33084bd097e0b741708987189a2e34590826b0f252a9625e8187097e2efc06287710bb616ac2d684bb154a15ec5a58682954b12f425f8c1d15b22efa3b8c187018a141c271847b1a561dc252fc2c925ee1eec3d385330c1124de9c883a2890312f425f89d5188e26d21d1c187097a12fc60d84811b720e8a240c187097e24dc61384bd1836031424085072592308c4e38ad91781271e1ae83a08903120c1aa80c5126e177c0c384bf184e12f460d85bf0cba176c2d685af138e2f041ae938f094a12043b78aa513ae065c5aa93570586308c97b87bb0f6a08ac38192b3164647e452f49c7897e061c49b8c271696271c2bd8c2315b3156456c4937897a12fc0c38c1b1852128c5e08f79097e061c25e8c1b018a30a42518bc1126e141c9648aed87aa308a49bc4bd097e061c60d80c5185211c42518bc1094e275c3118ba7186a151c15a8b55126e2bb415f8dab0712371a49bc4bd097e306c1b2862310fe24dc0624ba7897a12fc0c38c1b06ca031461484a31782129c4eb862310fe034c57689378bae4e1c27b84bd097e306c25d8b4b174e358c290859d078a308c04783d9126d30d66918391195130a625e84bf1836188c326435586aa061c657493b92762ff63df8bf98e3e0bc25e6ce59082237c25bed41302d924ee32084830922)) (q (ReplayFast.packedGroup 6 0x8eca77452f84560a7429782668cc319c49ac465d88aa184232bc5ed08ae579a324c2bb271518fe09a82c302c1074e05c81d31ccd189e2108e7083a7074c736862729223602313ccd700620e5c6b381d31cda189c6de815325aa3452313d4811b79180e36180d483a7335c0e9840f1c9236f431c89b11b02140c1cb8d6706b248f4a3441d39ace180c0e98e488c2700cc6b5460d89e20ff2301ccd71362360437282a71b79074e3018d810b4602f40e987b719ad074e2a6850305f6261c0e08723248a1b6466b806103e6074c018869c8c07153428182fb130e070498089b1194e3454724803100c21edc05b85a10e461a7492286d903a607ca2e7c4c7280116b69fe823883ff07fc0ee4179806a58d2056c54b06ee1582053c0a702f202b22d5c68b0e321c6c3d387912c1618422d3c689026e123ca5645a58c4a4b620d9c2c10365165e0e780830ada1ea49ec80aa8b1f11ac1fb452b9df23fda27cc5831a551346a5b8a0a88f711ec7e28f8707123eb2267d619297a536225dd56128551206419802488ff14d40f7447d8d121a345eb438d871e0e347c24223817a088a23dc47b07160e5c8ff447ba34a0e448c34445888a0e2c1cb91fa888b46841c89182888719e43928280888344c4894832b22490fd62e38b1287e30e241f442e98a0613fc282921685cf564c522853314850b4e201841b1f65094695b839107123dfa10fc4eb09ca14fa0fdc25122c907e66bd932127c102eea0a816a81730fd46ba83f118a6261c16f82d305c20b742208d9304d633042218da91bde356c581823d28d20b9c17481fb03f21bac37c821f044202ec05c85a70b4a4baa220c3f51aea38f467f80b5088208ec1308df50b460fd46ba84431bde356ca708cc0888338f467f83f51aea0b7c0c88199088636a40b58cc10486054c4ba43f188820fc4a4b8d7487e311046d48e3d19fe0b7c0c8819905c6110c1f88cc0888311041fa8d75088751f46d443f5994e37bc1fa8da88883364c16f82e105c60b745408a85051a27ba21fc02f02a601f21fac2df05c2268ca4893011bb637d47428cfe87e70b0c59843f182d6054c4b5425585be0b8412a823087d31f1c1c583871f7d0f7601a8d9902ce499a1dec0f905c21a0c9408283053a0abc66743b98aea534a1acc54d0ac10d56a03946a84df09bc6f343158386018434e426f899238dc1ac832106720d4c7059285192509468e2840f237507f60fe8fed081e3f8a0fec4270822435a0d9c28b043218642e481b30dfe09420d9c7010e0e3e6a0d7d321013214920b6c143036612840b64185890e1f0a0a5c489157d040e3b2875c818b13040a58103097a061406284bf2c65052e062818508b603140a5849d02061e8425f84c116ee2f64a0f8adf17d6270416484951b7d061e28c831682f71a4c9c8414b818a061422d84bf0982040c5f48ba8828f052c0a340c582f6163c9b384bf0982040c5f3817b030a110421c858f10ca12f45f680c508f6486c27681870cde09bc699921d0bb61f1425193dc830f040c0bd84c108f6486c27695d117ba12fc5f38185087e10e42c784bd17da031425d85db0c46346425186830332495a0bdc1030982163c062818717ea176c2f0855116f234140bd8657293a0fd20c3c4c1097e2f9c2d785ab283106160818c8d09f24a145f74181835a04a2081c1870efa061c0818669035e184c0fe8185030219ac1f4831506aa13dc1b2924f011e344a1aac103030209bc0624315820606140c080c515ea191c2ed431393c60f6c458426f8d22176a0d7c1fd097e06140c389c717820fcc6008cc30b2d061e0fe81850302040c3358667018a198425f8451030e2bd41ae8dfb0c8e177c1df924f035e176c0c7819d012610e46a284e31802275c6128c27261a34b400a86031cca0a143c98b8e830f031408181fd030219ac25f8187178209bc21c83c5011e0c4c2ed86911a250c4e25f81fd030e2f041378439128a0312137c1fd030e031408186690cce19ac0c08185097e2f045db88570cde06bc0de836501f60ee418984f70a0e11ec09087c52482344c0a1814d0d22313c5a04187818a040c0fe8185097612fc13786910bbe0fcc6dc846908e212e40c380e9180230d46618bcc84df031408181fd030a12ec25f8db90c8e53341f98469030e308c56c8c26830f19ac3348187037907f608181fd099636e40c2810303fa132c26886930d2e060433380c508b6176c2838c47097e2f145e18bb304de12040a18b7d1a9909be25f8bc7092a14cc7394185820609bc34d8185062a060425e84bf0c920a141aa426f897a0c540c28443172e0a645334185877a0c5408184bd07e2061461986950d222e5c1ee8c2e830b0c541fa87af0e3e1e8c38083bd0206199c25e817b030a110c5cb826f2a91110e08184bd0d3230bc1ed820d127d0fc618a83f50f561e441de8103018a16fc331865d097a05ec0c2865707e255dc61743f18d221a6461983f1172d0fd606285bf0cc2195c30683410c150fc633387a30f4a1ebc380879d0e3e18fc137d45905920af457889df16b2487ca8b821704de2c9a1dec315097e040c34b84bd07e2307434d8b8d07ba03141de85071cfa14d452e43f188b607f21eec0c50b7e19840bd86570b1a110a1dec1030d2606042ed80c483fb040c349818103fa03121aac66908b603ec0dc93ff0255) (ReplayFast.packedGroup 6 0x2df443787cf10b635046178533184e103c8c14b7d897a2d5440e877b0e66052c1b98b7d2a49310e1f0947a90330c0c1828307193a0e7443f84830f8520162f685ef10311996402885711221f3c16b885b110e12f430e881d16aa1f6433283d90f2219fa402cb2110ca215c1038c430ad615d44024c438f9e221c61bc2d710b62074ab4886e986b0c1c8be842723e130c620783212061216e42287e310b530be43283cf112130ae34595de966f0c0c18385ed166d2f7618283070eee515c30b8bdc85a70c0c18385ed0bde0b4a614c6692501206e2f7881a8427084c4194c27903a2fbc37b8b550a6637b231fc8490c7d207618183070bda17bc40e4c2385864d0a59bc5ef166d1b4e18183070bda17bc369401d8dee0072610c2130fb1307e144951e8b4f0b242d340bd8b5202f260ec1ad02d6306e0ca812a927315941df4883837213a400b869b05ee0a840e546f78dee220c4228939109d220e37b84552bc91bde22886f7110621aa604c34122d12fbe16a82db0042200a5f5c30f27a12f764438bcd8ede20aa5aac56b0ada2194578880296a702140418b5492730c0c1838b53179a24e41c28beb1ef92d4e181830717ba2d4c1bf8fb1085e3e425f6c45117c92fae2178f7692730c0c182830712712f361cb837d17992f761818307231e10bc8b54bcd86060c141838f89085e3e5a441c45911052e361bf914296fb1fbc257885696c31fbc408882b035a03a49a54b5386060c1418391db085e46aa49cd171085e457a43ecd312be9203e413876f10f920260d4813702bd1c2630b86890c811bde1818307297515063848e228753066c34142d3901250ac40742258042200200ec307003a4624182917309d2005c0e5823b044a096c89690bd0b5202f483e4225803a466400e830522e60c0c8b282d3232e2fac5f68b7d247d007618283a9227e0c141d48b61044a478464f9105060e475c1698031003a13a4277801703964b5411d825b204a2e3486580b702a6037435f86f5044609a413581df20b5089618283a905a600c45a98505044a24e418542258a0a0ea45a98307060a475c16984e90e561c9c36387891cea409496391050496569c31c91de817b02f4032c2a7044a1bdc03243a986060c141d08bcd06060ea427484ef0a86396a1d4c2d306fe2fbc1d484e909de0c0c5ee83d12a721504a2487d097df0dfc018925b109621241ed885897db465c31c912c97d71414280919685a70c1c7bf8faf05a64b5479d8411060a24e41d0884e85a72fac7db8f7f060e0b4c1828f9906063e346a08fa510920eac42f4beb8606149cb0e4be9a2720c948aa4be79cb62f76190833723812f368e1832123e92f1e42388350952488a5e1c163034e4d825dfc76f096d2e9e107883296ef50945bb9173070a3dfa570c46115c12e36182830723ae10448124b7786fa2dda5bec3ab22fd2dde1cb8f9896c30c0c69e4b5989d213bc2a14b578ada15ac5aac7fb15e2212a5a9c305060e45cc20791d6969b41042089202969719c43254b3b864e3e2a59bc81f28562212593c4a30c852c8618183052a812c5e18283071c9d2c0e22895cc95fb42342088fd2912712ac1cf4833860a20ca41ac0fb106921261818305156500861038020908f127c3214845860a0e82419c3a11ef220ca41fc68b010a0f4c2b5853526c520ee0db829f261d20d6181830708b6112240ec81d285621fa3f9d42b102d1f8e1828f788fc3062c17b47cf91261a2c448474983624c3a010c20500411b4e3f0942b0fd5190e182830729b918fe1e688648b2701cc31f402184120082256c0d30b9a1b4a010c0210fe512062508ad880432bc441a88470ad61f3c0428afd004221243438481108a12b4a0781a715be1f8a256c84710921a1c1e983051066156477f8f0f0b260dfc3ca86bb014d120602b87ce88f30b0c3214021804211e441f402195fa1f3c02b845f108e2bc441a83d3010a0c0c4228021274e1d2435e80ab034e1f8c2568adf1c4e514a010c023003a008400b834f090212a41838ef71e223c54204883a95fb007400b805c88f30c14183862308f2127c4224af18b0e0c0c1828099078d2bb69009193081e4832570c39d10a92b660a18afc957f1244242888e956715ec1df46518132194240cc819285621aa554c6171c9a1a142e387632a1d2a962db83f6950b06b49f24a8194de116452a44738d0611cc39247318e620d2a52fcff921ee104488a4a5d88b6136a4f7c28113b314842fd8d2a93af0a7c9f049d5a2fe47dc2139028938f116c96149c59cf60e5c66e49c1857a190a4d8c06906e1267e23484b484032cdc100899f05922d82100c2bb040126a62729472819f1d94067925c933b16bc1fe4813902626747fe841b2009267620e841f22690246171809100d206924c7c695298925d680b841720210b4e1698faf081e3eea4b5c3911e8111162228fc1088a3ea422283891f0524ee26f8224927324ec49c48b991760a3c45c494594660a3c50a493b86ea0dfc7d24939a39e0e2c7cc4937854e52940fa4935a52649ba444c57b2a8920f61488ab28efb0f64a2d477181f2157a3b2c5fb29091d7623495608eab34d4a33470b836e57ba10cc2c104324d4c3858af88e9f098412d926e8e9714249634739872e0e4485c47258b660ff229ec4ed09ce14f237fc46f26491b0e23483fc8cc7))) (q (q (ReplayFast.packedGroup 6 0x217c5788849100221d42b685332499082e3e781fb060a13a427783030416469c192854323a1082e3e781fb10b621ec3428307060a052c412876f10da185c4378225097a1df43f1884f0f9a13d427485db05f20c0c1a887d50b8a17043b591af08c246cc25587e90e8615ac2b88575076221d436c863f1002082c39180210fa60c2c6e182c9005a2f0a3a1c225060e0c140a588250ede21b430b84bd10b61a143be86f70ef61d843a392fb0e851f5637b830323720ebc1928dec8f9f07ec437830322c21dae1878743906a21aa31fc5c50b824a5a112c2d505b608920fdc7e303f6211442741fb89ea13a42ed863f0ed61d0c19084110dee0c0c18381fb2042046c19c8f0c8e8718fc181876b09ea13a42ed87428ed718fc27a84e90bb61bdc1818307081e109c190833903f6406c08d8f048e870c1c19091be8c7f1f8c0a58305060e18fc3a187e70e8618fc3f1885b0ed6171c42e84ab11291dae3a1863f09ea13a42ed87e306060c14183930923221dac1f087cf1096327442847cf89ea13a42ed8307232218fc3a1830506064c243b583e1095621941818305060e327443f476b8fc6215425588868e8718fc3a184f509d2176c3f18305060e2b643b5919f15c246423b5c7e310b60c142e387ce8c7f1d0c27a84e90bb6216c1818305060e1dac3ea87d70fb2171c3f895230912462c8b383e1075618fc44247d9860e467c8c884610fda1254a9147d789ea13a42ed814b10b620b441485c7090e467a3eac4f509d2176c0a5885b06060c14183876f14fe20b441185c726111dae3f1814b060a0c1c3b58bbf10411dae3a184f509d2176c42d8303060e1dac8c891630b8e0eac4338b2110921f6c1ed88968ed7052c18283070ed62f3425a476b89ea13a42ed876b060a0c0c984849d106a1f541f08863164221243ec87d68fab0c14181930910c22c8442487d50fb30f6c440476b8296216c18283070b8e20b43b7888f096a0f843b5474389ea13a42ed814b10b60c1418387d922e245ec2e3840b101a104c416874320121dbc44783e1110a03a441a84b48fcf12943b788208fb30c0c18283070fb2103c19091a88fb313d427485db06060c1419091ac8e870c14183917523b2103c8f24615860a4752240c62520b1084e8f58fa122f60e147c3418585321fe20a5c7e310b61854342861909ea13a40a585db05ae1bdc18183070fb2084c24087e7109e21542e384bd0e8650ac42885ed2be20f840c292030ece1ccc26587a716fa1dec30488590aca149c2ce47438fce213c30a87d90426216c37b848110aa205c2f787c10e851f9e3ec864304251f961938ef28427185442d82130fd2171c27a84e90296176c1818b5919e11f6642288568f83310c08181848c2b084c0a587f10c2a1f6442e4643860a224a30ac14b06060c1c3e0942b110a12fc10987f10c2a216c59b887b05ae0c143f287ef111e1f0c44a87330c86225c34587e70ef624e443347ef8296084c3f8848111291f962418ad9157d1f060a582130fe22254240888f10b60b5c43d8615103e1f0443387e510ba0d3c18293ec8fcf0b5c3458b548fcb052c10987f10fb32b7c44a47c1897a2cdc37b8303060a0c1c5788849100e225c3e0868b0ef61d846218c9d11091f3e1cf885c8c2b0c1418386150c3a532444747c18aea15b44338849112d1dae41a888484272114109463f993a219a109c14b042618643f1885c8427052c31f82128c8720d444283031092219c1e48309061e458231fc63f092e124c43d463f90ba125442742138296216c18183070fc6217442786850586171c32087b50f7e4acc38f8e1b004220cc3fd820d041e1f4442c87f516a62d5c72087f30296216c42e884f10a21a142e384bf2a21052e42d86f70296211c109863f0c860844106883303520aec14c881d1122199629a931c8c87052c42387f88c7f052c1838db3108e1fba1e6c4131869084e0a583071b66211c3f7814b164e211c42b814b108e216c109868d174e1f3a109c14b0c86120c58b8133108e0f3441981a90576084c068887d0fb1084e15d82130296211c3ec830700e63cc21e6c2130296005c1838db3108e216c27a802309d215442f080ed0fb21544a8488108427052c423886e829718fc34993910c7e4ddc40c866510b6120c0a582130fc621643f28ba703520aec1e68743906a21421e6c68d0f862fe43b642138296120c31f88190cca187425e82d710b621d4427877d1092217c72b8733041220042ba87430ef60f3434682130fa5052e241863f1032199442d8303060a1a2c0a5877d0ed615942b583bf10bd1df642d8303060e20123b5c84f0c3a12f416b8303060a1dec3bb87c10e661e2c42f93bd15e2550440087d30ed61df20a5c85b0d16120c31f881926ee199430e84bd05ae0c0c182830702961f943698bc70ef61f0439987e70f8632743f54bc786060c142b2856b077e1f9a0a5c63f0cca216c1828f791032187425e82d702962df63458303060e2d5c3bd85ed0bde1fcc428414b8e662f1c0a54b558ad61f0240cc3051031199631f83050cca2066254839c8ccb0c147bc88548c7f221c422866510ae18fc42d868d1092219461b85750412200a31fc85710de121401088331006212443287430c7e3082332c8910cca221c3e782d710b612f430e881d10de2d543bd8733103212f43e7885b10de) (ReplayFast.packedGroup 6 0x4b5431e823f047a33f231ec23b0c7a14240e58015110e19d40cd82b72a2a4b546b9824919ed221e11d863d110e0934125930b19f9221e31e823b261634a41248dca8c7b0d5c12682490c7a03646e5463d86ae09241268dcb06ae08fc124823b039a0a146b9867b03420a0433a819b0b6218f21f7d2490e9a0fba442c0b50c25220e4418033005a3192441cd03005631e218fc4c70992146418f48818e961b5a43fcc73064e36c243dc58b0a891c8612387208ec714cc29b89668c27184c93144e9853251e21c1c3830906361a1c1c76309d20e0c60944e989861314274887b090e279a43dc4c5098613a44ef43838ec6130c4e684c3098a0e0a43ac45718011d8e24195028e7b2f245e98487176d1a962d085a31bbe542c6bb446785be130c34986250ead0ece1408283053a08da14dc137069e0e6c39e87410ec60ecc32d8466831b0a6c352952704fe199c0c647758b46140431c854d0baa1e6492286f5126d1a8e2828421072618dc35187748bc7141c2f147e9863a33622c9c733272d13e60d384970b250f0e2c587e8809f013c68d408f811e56ec1e184f9078121be03992a090db05343179512856b0534317944107f60ad2435c1ad264e05aa433c0970049075e0eb93f084f30a7413c44ad8c3212b2005d32124a61492000c0010016036a029c51b0a32014c01248658c46192a369c0e10da5218ea3095148eaf1474aff41038c1e10ac3ab87a48047040c0114017802e2d8a0bcc01702f1218600b8e10828f005c0a340bb802e02ea42fc0172829217600b960090b7005c9e94859802e5632035c01700d5215e00b956290ab005ca8d4851802e319a3e2c0170f89213e00b943a9097005ca1f4229802e08a2424c0172775161600b8584908f005c4c14845802e4d1a41ac017266520ce00b92a8905b005c91c482b802e48da012c017004913de00b84f6905314cca2548278a6a16aa3f9c7f307410ea60cc83a88f6b06ac17947478d121ed220bc2c90e8d101620b8404904b1a244e046578d16195a411c0852749163e2db858e8c4f1414313470b853e1c2a12ac0c304a920860628d0c903f03146eb481d818a38ea40dc0c51c6920660628ccc902f031471f4811818a3862407c0c51c5520360628e46901703146ff4807818a38ba402c0c518a9025600b80949007123ca614801852a55423fdc68929e51fe634291c88feb124cae540e5827a039203dc68d00f51fce1d384a506e11fc686087391ea11fbe047924e8fdb06e452e47eb8d264fda3f4c1f704291f9e0628d648fc703146be47e18e360bca3efc0c51b6d1f6e1bf803128d51f660d493ea8faf1a24b03418d831a0bda256c13509591f5629a85948fa71a442ce47d1810a5832105c1ab0d1e082a3e7c1ab2b051f3614c853506051f0624487c28f7712741b847b5857a57d2081c1030f851df62f887c08ed712749c8415b81b6056a3a3c48f0e111d0e15085de8def1a34b0646d3802e06d4073943f01611a9633886690fc20ad2321c5872a6519062b583028c7f4e844ec92808c2b15f422144079f96101c5818b4c89eb1a24a7a82ec89df34f427a84ef066a0c8c781457183ce3f2227ac4ef1dea0ca477b44ef86620d0c19e9160880b106c202918a8803105c20a8401232113a6244849518650f3664f8128875f3db48a3815520010c1e0d481a7120d0c1618282c7058a274a182caeb059225f2181c68f29f90be617c8ee7066644c217cc327064a3bba169d39f02d50896293958684173214ac141fb866643aa0c2cedb064a3b820a5c327067e4402011c5f11885008619f9088803b0b5409b86a4802f0be441a80170fc613a42778303060e2064428801d0042212c1879163235e0cdc2a191bc8043005c40c87e3003a0c0c18288492a8221643e8885b060e14cc1ed8d4123d900763f1884f24420f3200bc017060e0c140a5882d0ede223c105801d110a0f8411281fb06060c3c8d7401d802e20d444a4017860a005c241820b090e0e741e64017803a13d427485db03f6082c42d85c70042390c30a8225030a0ebc34284c1106a008c30b8641002e1ed43bb85ed1035008e112814b061e0c14183880e802f008441a84f509d2176c0fd820b10b6171c7218615044a06141d7868509821f8c32087b50f7e1c7c3bb85ed002e2144142829f053a2b7c41982d3286e1b4a00bc835041607ec27a84e90bb61f8c0a5885b0046005c2f385ed2796209c428822715be0b4c07686d301a640c20c2c30323710086105885b0b8e1a1411284c102961bdc182830710562fbc40e876f110e185c32087bb0f6a1e9c5ee92350aea200c0c28020803b00742b8814b0c7e20cc16382c916c118fe183885b103a2fbc34282250982082c37b830305ca06dc01088030aea2f743d19235050a0bdc334959c8ae315c444188328ae320d4164820b10b6171c11281fb09ea13a42ed8303060e15c48c391b923e21044618830f01d21faa2b8c7e3058e0b2440586430fbd0f363f1814b060a0c1c410876f10a90ec61f08351886a05f49ae4225844a0be642287e310ad089610581fb09ea13a42ed86f7060608944248d4119b233c472d811b079a13ca112c20b03f613d427485db0296216c182830710ce208c2e3876f23e2218c1f0883510c1082e0fd814b10b60c14183877d104a21ec3b7868510da12f430b82250416)) (q (ReplayFast.packedGroup 6 0x315e02681d898ab17d41a94c4f989e3a4c19f8f8e98a7001c18c4c51853a4f2a627cf771f060ccc7484c4d88462052625c815084e4ca214dc48d0535173e2e785f709ed31267c98f87064e3a72610c4eb1841311620884271f65310e2d98c3781924c3261acf331e7e103c79c4c31aa86409a617cf331e7a0df479a499f8972267c1d04419883a107c20c919e984f1d5c18d45f58bf217d427b45558aaa0d4a610c4f10bf9304e213842523393006aab88dc97f3130c5884b5396a62fdc77483211dcd2fde196833922492fce87c833922212fbe0c7819d1106049a5eeced721be0c9c8704bcd9d1a3d6c1938f5c978f438c76b833921bd2f0e75c906b067241a25dfc1ad02d52e9e7b083371eb52df6ae99131065e4492220c44117e64524192913696c74d2406e407f9e4e01fc77f83251e150086b0f8b6300423afa5b1c325064e3b0a5aac10b022e069217cc2f916aa44925b0d4711ec12d667db8e971efd2d5e48d89110b8e24725aad13b067e3ba25a9d1371dd60c9c8944b4d8cda13da59bc11f021a0692593c10f02420692591c85f03491d160208744964320ac93a4b17805e1b143578f0695e301a4033850e912717bc4494ae1853a2afa56cc4c304692afe94085170a85270e1e789c2950b1664a864a7f8aaa0dc223bc47707510ef644785430a2e0ef252ed5d905e5292e5fb83d1129527ee2a582ff0a02168493e92789383188c0a743ef816e055401783ef0d7e03724c1c149028a009249cc8c307a2292a44bc06906dd22568da8e5a9127073c14892589123063c9eb488f85c203e40d24887a50e5582441c0e301d60252440cef30142453243fccd32bc5218e53683cf1186334c525418d844e0632131c263025d09fe24a827e90bb06e407d9564909b0254101404d809a01240d24847832e4ad4916857f07890fee9f083fa8a9f091c2a74815902a211c81c84212019211e204840b202d205681a9044820b02142b5940e819f17ec08290bb019e009442581490349013e14389fb011a0a3c4fe4007800e013a3abc0070ead1f6e00388148123001c0484473800e11ca392c0070e491ec60038a848daf001ca6745ad800e16b21dec00707790f7600383dc8d4f001cac246a5800e586a341c007199119ee003955e8ceb001c42e45b3800e16ca336c0072c2918f6003960283c3001c0f04547800e4dd2289c0071b31143e00392668993001c6b144c7800e4b92262c0071cf1130e00393fc894f001c9f240c9800e0322217c007108d010e003804287c7001c3d84383800e4c621abc00719cd04560038114817f001c05f4353800e1a0a0d2c00703490c7e0a184a7255509fe34294f084df06a415d8dd526890366003804f0635001e003826f01b2131c2648321066a507499b8e0884df4cdc718826f04fe0d4c19d800684ff036426492851c0109be1918006847b0a645c741a18422345a003cdd9198a37cc1c88d5d1be615340038df903421dfc9678dac834335746f9854d000e37e428081c3198a03643538dd1063e1a9492286d903e6143428981f7276a34ea0c9c5130db1001e66294ed1bbe03640d084c3098e19ec26493371bc6064c6818007250a141c6e8842f0a8e046413f8d771b2e4da469d826b1645064e99b80d101b206840c98c9f0255036699b80d90342064c097419b8532268206cc26f07c60e0c1ab8353110208f40c9819b04c203640b58cc51b5a143c63c426f910209ba1f1c38306ae0d4c44083e318c218f42628c808c7b00cc11e866d016e104431e872b0d8e03740a98c728cdb322c690832518fd131613784c5099214a42ff801309e20dc2287c1e702a625521f1c383067e0d4a137c193033605ac137438387c6064c440819b02d60984137c38304de19d433684c3098a143a1f1c509110219d40cd81cb0022005415b83e30c0f4ec4104932a87c7064c0cd816b070609bc33a866d0986131428781a10cf65454141888e879b13b42f0431f85f60bf46e8423d879a0f8c11e94ed2a16363211ec3e3047a0f3418f8d8d1afe35cc64f8c6d047a22041e68cf7005635dc2088cb702a6354c7078d8a863f0f8c11e8881047619d40cd84c50992181c15b86d726f214240e588830022004c00a831f046e545470b84f11a52397c6768d6d194a37e417e803f06e202dc0a983151c521aa43ed46d78cea066c15b860707c621341ab802f02a6218c1a986d7194a0cfc6fc4863847a220464f8d6d1bf245447078e88909b19d40cd82b707c633b436bc23b0a16218a31ec4ff1099181e1f18dcb0a1608ec33a819b056e218a1f1c3e306ae093c65f84c5098e08f4440863d29d20f8c1ab824f1b76104c2d0830106a613f43038d5903861b5c36c87231b5a1edc6e446d78a9a372231ec3cd1ae6093c67b43e3847614240e58011063e4de41f1824f10fe36b21f1c23b0a1208f40e58011063e4de44408c651a060c9c683423d847a08ec1f18da71b22093c67d930b06ad0f8e0d0819307c64cdc09543e3847a0f346b8867503360f8a1e6c23d0c7a091412186d7079a4b5467d46d79a52221c36b43cda66e0d5c0d081930e960f32447c5e109da0a8c10792a28c7b08f411d863d048e36446e5838304de142c06884c30326066c26284c90396004c0b585ff096613c49e148878e96369a31eccfd0c7a1b5c67e463d847a1d2c6c8423d910e) (q (ReplayFast.packedGroup 6 0x25c9d84d99899213da69fd3e1062e34fc29082808b0f161c6cc4da9aa7a36a479083371df536a61a283392329369e76f911b067e43ca6d1c37d23b9366604c82029b2f0d4c3ab85fc9b2b00640a7804c9b27065c1014d2d818e08e22afcd2d20a9111e92e9233088e1124291855e9a43031c11b47c790a20efa100c25d04021f1c29a89ae95f755bc5b94abd957a0af457d4ba585720b1c5a34b39871644ca4d7c9af16720b0c5d24305860a34845624d91816a02dc86a4419a90e347220ac415083132b61d383a108de29fa625cb4716e60aec4de4b2da85e29ba4cdccad133652545c54b0798960c72557d5d5066a4892160cb3505822e7a544ca89057a2cb453881cf155d2a265118b07039e2a223e3c25d040214d44d043f18f8e0e361f8838c9b1b0f64ab34cad995a266a1c6c38d233a0e447c04d8b8b3a4b24a994d8791fe0f4c5b249cd90ae16723fac7f5139935ce0a38cfe9a3311fc29a86df0f56319a1bac38b06e926be4d089ae98974b843ab4bf1997e0e821afc35f09ed20560ca8bf08aff0f04669857f132d03f617080c701f9155e33c8556818f031c68c438f98962054212838e9ab71a4c2ef4c319ab635ca617cc2f18620e141cb900888ef15541b442878c8a188c53f83a4846711dc68140cb8196031c14382329b0b023429c95fc9ab315541b74d09a57634246ac45558aa615526c0c4b5074d35fe23483f89afb47541bf8fac9aef0c8480e4d6ba30635ac8e847efa83a34ac2c187ee9aeb32e41cb8da49ab714e46ad8ba09ae7356c51a4d09a5763424211921498ab0b8462a4d71a28e3e9c0a9902a9adb089cad14d6b86fe3ea26b3d30d080d221621388848bf317e49da4bcfa32a40f4213920e9757245c5d583d3179d35968148fa502a6451258bc153162d1eee3dd83a6881310249014d63945a296c164895e9387270c4f1499b9336274c15e89a693d306440b547638ec627a429c89649abb21441e24d5b8a6e14cc51b4d59a34610948cd4d53937214d44dd4d4da5c20e0a6a0cbbb147a14d45dc4bd797ae2dc416489ba9a7b2d1450f8535111922161238884876703e41d94775848a1dd2256c2c1095900760d4801c8ceb06b433a4d3b87b657da414c68b105134e61e795ea8e43109c3904c658062383a01dc039007508be314822e8bc71a2c632425784ae178a69ac3d327012f9e2dc8be6870707341c1487d834e21f23ecc2c90fb1007625e801c955312245544d31819a58a2696d2532641317e5468a2b039e2c2a4bacb7116e6171c5b3425184a2465c7dc838b23e9105620a8c5e883334b420c89749a5f06b48308b209a5b464c8cc8425201d32de896907d2332465c3ba90bc870f0e1c65b47bb8f760e82274c4e9161a0a445c44d27853a4a0262fc41b18bd348e8a69129084e40023f0c6df0fc1324e64983a09a370db47bc95ac8df7348c69382c7059225fa111d4ab0df6088a626cc4d1a360a546768a449a3728ac14b8b70989b27fc6768ac08f071e0c2ad440d9e2626ba1c7c40d189a46421c3cd1b070e0e3a694c01903b9349e56582cb1355348e4f38b9f058a2bea690cb8b0596269a2ddc5bb27c64a4a1d1c6850745347e2fa82809a374444877839322190e3e1c78f5a942729645098a2c9a33032c0d2422f845e4d6268ad4d1280e49e243ac875182126264d782911311344676c83971dc51a96071812a8ca703ec580867d0d49097612e86529a1b2874506828f144d32de65b90f484bb097416482bb1451194e4b4865312b508b611682b084df1a341374d078d0a17243054d05940a29c416589628cbb17b432e4c4ba652312c9a088149a07032439245cf8b9e0d4a646c6910c4a41643268257191a4c4a680c6910c9933fe034836a99fb01340ee4bdd97ba18e48814cfb83520bca67bc66d25b533b61498299011933aea0e90fc85db17b434682ed29461972673d14b1eda0e5c8944ce599ca3bbc0f1904e99cb07a40f28eb299c3109c209912a99bf1a341764cdb81d6038c01240cf85c2033a66bc38907223da2667c0c907f9213e0a2884e999b451489b8323225133264478069109d260e16f8982998b0a64aa746fd8dfa1e1a4f7d32113dd0e0e4c383829987172430b84f499831d5c62d4cbf8b3a4b24697498393062c9a604c16f02e200d442f43ef881a0fba5f3c2af019608e2416c2e1105a00940d280cb0505225e0a3889686eb0dd47ce4bc9844e314244acbc9176e12244db4329912a0ca45f3916506564652194d5cf0652302244cc335067638e2352c6a5113213da65bd5db221a0e2c7b1428785be0692027c287009d32be4b38957051e256a654c66f0d02167264ed595193a0d1419c90f6994b19a4a6f4c9d9db20cdc7704c9789c613b42ed4c9386e211c41d34c91a36e461419291fa991b05342594c8b8f46182a05fc82b004a02fc095483d9ed60e14893404f809e023414c883c9437286c51c828f14ed322628b85fc990b17d49e54c81a30e4e8c8054c7f9d560ce4755832d22da31f6803841322c531e62fa82828c27109c3094c778322067c0934c7389924a8a636c7a70ecd319e345861098cb1a1461e4c619da6431c19390c098bf1064822485581d621521bdc37b23bd2fce5f98ee28aaf19c42ab4c5d8c0a42022abc5570be916ce2d9930c86c30d849274935926a497262dc0070639) (ReplayFast.packedGroup 6 0x408a6a6cd4d049e091c8554d4d9fca09148014bcd87ee101a5c6c01303952c4e4b38073118d2c265c69134932b2c2458982bb13291fd65e687f499cb17d406f409787820efc04b8f1e97572eac7f0824f21a52eae121824520610f2e1e58baa995f4a1ca5a836e868f14cc2c8925f18cd0d066d4834112460cec1a38ef692470d048c1833d1e2d09d613a8277055e0ea40d2440daa6a1032433cf01068a468a1e5cd8d12460f2c4a340938126219a644cac1134a0afc5984c25a3fa461c19f8f1a81bf037c151445388b2114c6124c778172074c19e833b192931564e0844a8b5b163c2d68cc108db11b4353412982d204a25c6cb8d1ee90d061a1833506823bf20b4c16902ce0692622c90112660b2445544f5857a13d261acb5d173a0aec4f24bf3a30647b420791fc97bb48cc95c8c5486f345dc1bc8f8296bf16e49e242af834a0abc6904aa58c462a925a8c9cf07b622aa599cd4d03b92bb64268214932750b453a4403880612542498a46880725a4248895c88031004201440996662e2c15c8b508803100420484211325102620084092331225610182148b6f16dc160c2c1058e0ae45af47978f2e560a3fac7f511292af65de8b67057a2cf22e7c0fb089619a42e745b7957a2b2a202d2872ac216da201caed080a467c20192048b6f4d6415885b727c52f5e29a9298979b2254242849313bd2f1e11782b10b0a364a2e7c6710cf2173a5e1c0cd2b912d1e03980a68f2f1e5c2c84a8baac24a1c9494a2982a61d8a509ca8b1452073c58449c18ce219e433e85ce913302e444c81d28197032c11a49bda75648cc2c3499388164622443c887134526261bf839723cd19861138661179124565b695b7136d09060ed83830c4a07344c381db03b2315c1c180190036270211fd049231a40dc207901280bf4c448e5916d0666468a029c05300be083c703823f0481134633184d1011920ae61a8c452b8e3e1a372c0e101ce059c04a8b5480bf014c02f820f0dc907ee0fd8cae89d313a450946e58d22327466c92c91bb234fc02745ad832e068c66043f5932e0d8a11fcdb9009d07ee4c48299051a264a02fc053047e017c0fd84b907e229020fdc20f0482017c02981fb194a4a04ad4405f80a60904672820f23623294940804f00be37fa120c053193908fe7028697122908f67ce837d1f05078e5e884571781036606c824d04823f6206cd005047e42ca05ec8330c9501ae00381a501b2024c012405f856e4d6412c932680a708f4702805f0a12150c55f948f0a32014c982930b25b6083c00a886b009e3d9c3728ded1be22f1a029c23d0a12150c28c8517291e21e455f805f0b364cfc9c881b91c0a166411d820f038e01ac068810b01d24b5412c80e3262a014c05e8f791ece11ec5a9826f093e078c6ea426f84ba266c4d0829905220fd205ec20f0b1656b46f284c7017a18cc5e68bf317862f1c26e877f248a51a484f90a1065a3b2205ec483096e11bc05e9103178e2f744ba8bd7137a09bc5a3406b8b3231dc0938db719121bfc03541e386de024c1e2405f8b3608f49c881b91c0a166424e88790742017c982930b002631dc6db837080bf08f428485430a322afc702859b2722127499f948f07ee507c4a08879041e4bc41b981b90b32071c02f810b04b2038c0298631099202e45a98dfd1bee266a029d4b50562065c029405f841e162c63b812704ce03d441585ad00be0a9437281e31bf231fc50946e59bda1b926dbd327112236da644cc772bde322211ec59b0b320844107823d0a12380c43c8543157e117428b85192b3a382468b93ad2b5a3de49ea83f09c13146428b888b077e068c448847301c64c2a703c0e910d5380e284823d074e0e8443c948f0a86117428b85192b3a52cc36184691122007c44583709c0356acad44dff9342066c148898929162c4a6fdc0e9261537e695e90872792153493b923d03e932a6415931697df2fbc10141e383c613a2613d3e108b92d6618e8c5b0032053a48ad1b1259232a431e8cd891db2d644768e9906763a42476c33d068e3e0a0fdc69707424b246528ca9184e155400c87ba830b22ac495848f1265052e0fd814b03091df648e891111f223b4489877d122937de6fb840f1e220c847824df79bc63c6a6fac38b23de10448174df3816a53826f8c9b305762d9a6f7c3211d4d1b965f98bcd17864be43728ed883c714ac75581e31f9137b6986852a8f8f493c3e38097063937ae72286391b69379e6388ca10c72326a6f2c0b91b360ce46374de386423c326f0d5552ad622926efc8bb11360b2446440bda20e428c8369117017a439a688cd111d1907ee87b81fb1db137762a6948c9bb7019c1b74c27a36233649648c269bb31a444e64dd7898619b41334dd5a0b221949924dd3848a093c7eb4da784124c8211ecc591b4e08f46e18da8847b083c104823c9b4f370cae18da69ba31ea40f180aa9b9f08240ee47718ee204ba6e5c9b316ce0aec59e4c899912131a6e4ceeb07123b9a6e3c05110b5370e2778dad8a32504211eca811b5a07e45c9823d0532114c60849afab5e061a11ec23d184926864d089ae9b2b006c6ca4d3f8a4a34fa6dfc697276536f61a38ef49b7706dc34c82f69b7332949404db79b620f126d9c18f26b522e645c88c69b63146462d4dad89d21164adc8b9c846708cc0d24dab878a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7eca45899481fb116c9ef899b00b601640578983023608442a2820d056e06d44e18c971a564ed41128b2f01fa33241d049c3871e35c42658b329337016c02c80af1306043c1088545041a0adc71e899b21ca2156274863f088621fc42a829917c20f3c60a485596ea0f3c5c345db8236151442a8e2113da30c41008b2f19da08ac69181c90bb521562a28e3d13364522236c00b27be116c04480af00b60164108820d10aa03144c6846d192e260c69593df13852e9e2a2844088db116c0578b27023608442a281b5174e08fc2368d08974f02bc108845b0236043c02d80590a8a06d44c187c50d4e0e3c2658b0706560cdc63e8cf0931b296451689f312be294452b8d6314b6260c34581a90ada17b49c495191441215600593df08b60224057811b00b60164108820d10aa263464b89831a56270a4f6d02d230610448f649c384221514106825d088126369ef80af041a348c4c1825c90ab38f451689f312be295c6b18e1480170224087820d056e11740058c271c02084415b820d0112046c087845d0016309c05889c3131a11742a290fd10aa10e452f498d8a8a38f47fc8f65209a26340a990e49387151470b81fb165e3ea4448d02d02a64522058c2b7021e11740058c27015e046c1068211011602c47008a550a8a297c42ac763174e0cdc7f8815321bd162687689c313da06a472140b180b601644c18b27021e084404e84391786333c43195410b11022e70085451b2d02260da92c101620adc448808b011208442a2820d036a215470c8c9c9c87391cab64e19809e34fc66c4d97909e443a66fcbbb05322d9a629cdc119ba054c68e4b5b84d628324f8ca45148628fc69c8a3a87730ee44f84b2f986214e429b828d165d2d260b28d96856f083410382b704c214a42ff850b079a004427885b103ba2fa215bc2b708b608442a28111024a06d4596cc5319b10ade15b82110a8a047409281b51c322cb442784451c912cb60da8125056e38641068211050a114466f42b7841a390c08e8125036a08441b992c10162022465682b7165a392487689c305762d6c1e78b489c931514427902d23f647f484891830c723902596c12504221514ac7484f909e2cb266fc54519be4522723c539285d39161008d091335390e092939e9c8315347174cdf909e337a71fd1a51e560c9c8e64e3da2325472291c211283e365439d80c79ef20b9a005c0af28be01643e2800b03be48cc2768523199e113a005d45f036a49bc25d80c71992002a710cff521de10448844ccf836a1f1466744bb897649ba6cbc5d70c8a191c6cb43a98c8e19141d44a11835250f21dcca3b14220ee451f4e1d80d20db20f0c1cd130e57bc99381e0879b138c1e640038006388470e4e3b848e456a71bc2e91c6e468c28091a09c6f13ec27e91a49c6338c480a4e35864e4062718c24f234938be280856124e6498a715c3411a6e13ba714ce291da20cdc7664e29868a0ce485f48979a561fbc275889686f70e4c1bd4e258a8a0b9cad689de9c33084470c4e23849a51d24efd0f7224644547fc80b70c2526268fe909123f6433c3ba91488e7711c467f423d8e7608f44c4838522ed20f69d082030b0e42923b9c83d2281000e4ef8e1d1c4600c43db87730005388e4ef8e1d072e3882001ce330006054c7ea4e219e9a3f0c3ba8f569c3b425c7e09047242e437401794e498a74e7c9588c529c334afc90e439987323e0c7e083931f790e661cc91a1072a484a1ccc399072e466a39dc73b13123f0270bc84f221d337e5378a3314da337c2d5c5330b55213e29c8537187505260a4884e9c2b15b49be4c21827e48b46108d589c2744d485382471ff92e9612387f095f72e9457d4cd78b36155259cccd7167136de1c48e9a9ad711d41b54b3996723dca56ccfab205e054c8a549e7a10601847c249df93be44c21cecbc30739277e8d190bf21021dd48d048899b6e2b62141c4b1299a532c21c94da820319e43b282830202222247eceeb02a63a522b8ceab0ae208fa1bac3751ad5122e47e89b713ce122c4ef4e1183564e140514379a5de2efa1bac37506f1383e0338d5c87df454c8a78f71227e0fbc80143d397c224c41e98c14882b114420a46e585c61b92706c1a7277d33260da8cc89c1718ccb134d718a5608fc0f28fc882b305646b84e098cd60bda2f2c0c30bc9380e91490fa8bcb17945af82309bff1a4c24f928295b72b6c56082bd1571270633489c09bfb4ed494040d981b23fba475c299052223aa6c3c0390a2530ce063823091fb54dc61948a3a3c6228c47e82bb11691036206808c9103361c5b7458391023dd21e0d24f0782160c18e4ce5832e225c1e04097a4a64c8404b43af925e0f3c48f415982b20eba5f4cce505452df65be8be9225937e600a8d77a97e13b4a63492582a63ea221ec3371aed0f261ea83c907ae2492119c43d087608ca6f8d28706dd37b604983c49bcb2bdc1ed88e29b6f0b7c1184361804a024c1b04cbb8a3a34aa62ac69307fa3152629ccbb18a53656349937a990736540ee4c7b8172320c190833918f5320e05c8dfd19051f9689a87e522793096612886790ce0cdc19c8f289603402c816833f1d5121864308b0098672f4c2468c329b53220c9dc415982ae056479b4d9380224c126a6cd4d22ae410412190da97572eac800914d048e42a26c6cf3706fe) (ReplayFast.packedGroup 6 0x2502388d469054e0b3e3758711059d20166ac801f0e491fd6689910e8fdf374c84e8ffa8f8b368c905474780a60852369c3a90fa51a9617391f28ca319a45a543a987521512326c19913d117e632386450cf5176e32386450cda3662229c68d0c150ea6a0285db0d220ea43268dd51ef10ea622984830751114e326864e87534ddc1088691253e176c1048d17075229042cc8dfb2302194477b928526f249a42fc952b0136114a328c057122d193628380bd0bb637ec348929f041e08442fc80531ac2098443c8be88bf34ddc9429379067a49a401b8c9f254a267459085172b390ea605e821126ee176c1048d171bf61a4494f85f9250a4de4934952b10ae06b404d836b02d605c48e98453254a145c1d444538d224ddc82c8453176d02f610486910a364ec4008864d0a1202f2326d2a5260917e6029948f0bf2098496d45f98bb61a4494f887906d2523c9bb8dfb0c9e416407a8f79176e515422985190a1220ca229c6770ce203fcace81ad08a503fe07f8bcc8bb737eca2a85090af64d9c1e245cf8a4a014a2c4c3cd0a162d322bfc83d0ca1155e327864d079a142c41945419fbe0df47ed452381262d5228ecd3f2855144ea35940706b105860bf809f02c109d613a80ca8917139c2718c8e88db000c743446b826e4dba229c46b1a050d463d687610e660d42221c5ab0f9d0d3e1a78d348833168c05a8b6287f71c7c3a3439fa6ca07ba1c9ca6d0d1629ba1c0d05312d6415a0fac54d03e90dfe2a08e1a86eb3ed41ba94e7232d0dd61ca83931f710d9e229887486c30fec443435f848e410a1a3c4af02e10cf600a801b00b9026e020809a85a70cf41918f0882bb069c039815c856f14dc62042799de644d419f915a844b15b4a9042079c523b3c867833f217108067d8918f06fe476a0eac38122e506d632c923482cb147495341498ab20d1a05fc1531f09016e91d81d480b33a2c39c8ed28007059496a800302ca084405f81190236074c2a28225056e02e2001c0bf00b6016400181b502ca041c07081491811059605f805b00b2000c0da80ba8293212c0b440f58cd619cc32540bf80061b4c00181b505a502be1098773049e30ba005c213185e109c5d2400384221514001800b1131023e07a86a48007000c10885448007081c1af800b015e0ca4001808f041a0524083850f13de002c1af83750006016c02c81b5042202fc3e28069249e1fbc0b29573096a0e7c3dc848b040105261af80af0006083402d8059001606d4108812b04f2065407a80fb1976507462d87ef09da30dc05f836106ce052464b964116921fd41f88201ab5a0b9c88e414984f208ec2038e2509d23d9a067c27d0bf24f2a047c35f015e0d7c001800b036a016c289812b01f606541948c5b09c64e0a001c21106be043408c805b00b2002c0da80cf054202bc0d281470292327c1298003011e204cb2089a1040211645e740038016084404e8e3d1312000c5574375a436138ca0e921b09d613b466785ce811f08444098407011e2f0caee40cf841a06d4103835f021a016c02c800b065202bc99081a505462764067882d283a01a41e0435f80160d0215bc41b06763a020cdc6250d26192a07ece271a6252ea063c757063902c671e876301a63612047c64f1c89022e29e92da80170adc045800b042202e42a2808f1b425824173408f85c20b7411283092b59022625983f08017081c005845b056e083404580b10112046c087805b00b208442a281b5015e06944c187c50d4e023c67f819b01fa215420c80c7096e270c9bd8c970cd237f2063c2b7021e110c108808b0236116c02c805b011e33fc07e820d0a8a3654063852307520dd462685d90aad023e44b808f10fe154c672419b88b60adc106808b0112046c1088cff01fa1064236819b06be325c25b93b518524dea236c5451c7a0dd466f44198a8a2cbc1ba95ac81fb151467540b181160adc058820d08b603f4087805b00b208442a281b5015e069444b84190afe43f4ad68a1707aa11b22bfc2b7011602c420c845b01fa016402d810f036a02bc0d288970422110c3e284b719a635cc3dc89f088db08442a295ad142e286c2ac8c908833116c07e805900b6043c0da80af034a225c10885451b2a15fc39d852306ea27c2063c2110a8a031c11f435f8422151429189ec8337151411f8c8105ce35f42138d8c81fb08442a281b52af22cb2058c0b10111022e10380fd01164ac408d82e105ba0adc108854507420e9c0cd93df06be2cbc62981fa86bf0b7c16e8da10402363a112c54505c20b7471e84e91b41066e0cd89870cee0b7c34081a30cde0b8416e845108ba089425a923121da3e7c5448d8e844b192c2df94650a16175c112888b06bd08967cf85888337151417082dd1b362cbc71c408b836a081c07e92b10236016c02c8805034619bc16e82b704221514045819b08b64f7c26c898d093a02e420c83370822109c72995e91d01066e10882b7040e03f4958811b01161a0404e845d14aa218c21c80b9033633e42088d9c83370b8416e8e008117151416f82e105ba11446cd8d0b1996022c71c84e903f6285c6868d4902aa116c299849d14c628640118a6a81fb083415b81b504221514044805900b6043c08d80af0016116c9ef846d13061f1435385db133603f411f8a5f192e34ac9da8ba71342066c14895312662)) (q (ReplayFast.packedGroup 6 0x14322eac26104be21fc1d584e1167a18e411d80ad0ac2106c5e78337205103fe43f8fcb207611a407f45618a0217547e687b689c3097c130887f075608ec59e82531e5e3cdc1c48b451e590eae12f8f3304c2097c43f8b3d04a608ec8058391169102b6130825f10fe2cf431c850104a6137c2d18f2f0e7215843c28729015a1edc7ed40ad84c2097c43f82530b463f6c26f826104be21fc2808b3d0c72094c2d18f2f0e7215843c287290b423f8c2cf80790c4e106c7f38fe528ee10e47ee8125075501e6130825f10fe2cf431c850104a630bc05684df0b4615847978fdf1fb61e14031923f00621abc03c83d11fc10eae1938e9e815b097c617826110fe2cf431c8501047602b42ea879f0f361ca43c085610a963cd43db9008815b097c617826110fe2cf4129823b015a3f7c5a28fd0815b02b417d825f04c221fc59e86390a02152c735878107560494270850d96020ce44f743ab9cd61e14357887f083614044ea8f3b247e00c41e894d0815b097c130887f167a18e42808f332012402c91f80ad07561e1480386af19de11b475244e184a6097c2848543266a143427081c1038a3f1a5a4cfdb1f9e2d1631c85010a9a0d643bf8937a48a1bd42d189368f0714043c185d4967b097c59e80371ffa01740238b3f9ffe0c848004b3d84be2cf47fe419385fa064a59ec25f1d462ce619c90008de34fcc3784b338f162cbe959870123f11f5634587d4965b2f9425b4b0580ce024c1b64afb816a168ca824065849e02d42d180648aff094c949425584aa2fe2235c48908d50abe04c857e81fb116c07e422d8cee0aba043c679010d07fe02481fe828b0514116485180d235aa3e3c8510f8d2b6e1cb8df48b73495465742af8b720aba4d7c519135d2ae657d8ada955f12a43274a899a7e35ea50fcd470c1528661b78e0f06d127c64198a3914160b144b4431b88961124290831a93df3ab419b8ea486ef152c1bb94c124b649241ed927093db2e1c1ed890093d3117409544db89b627669618214938700bc21f8153001a035a43fd01710fe40c24d0ccd7043d21fe19c8eb1202e40c401b887f064240824cdd0bf23460d7c809499591c60f4456e483da742161cafc883c93130cfc788440b8816380c88f440b8816444c20790f4881748a420590f092f325ac158461b930e073408d811d00a5178e0018214843b553410785e28273186c10e813892d70b7c0c581970282361a004c0310011245601980dd25c60c2a10ccbbd176a2cf458a8219176523e621788588bcb05042f282b0911b463c8d284132029222687191490c0a4532440c5050ba902fe05f901484eb130c13a482d828e0ff203ac061005e02d40a9831500e91f0e2a6927d24ed1bcea5c85f489af2ce467344338c721c42215c50926550fce284937911150b5e4ff8003116e0f5c5028a0106124ddc50585df230e52f450040a580060ff41fb924b067a5112043c66904ee222203dc3f3189625ac4bc807b05ae0aec5a2800308560a7458285ef014a2d942608087143e34f4440868b0ad6493430e8b6b0fd62db2043c97900f60aec00188ff014a2d944b5842b053a22340d38209000623fc5468c5f010e1bcc35d805707a24a72052c97900f60aec4b5842b053a0fcc62584330d22215ca958dd90412029462f8915130e4e4443c882c886725e403d82bb168a000c47f81a712d610ac446829d143e10cc4de8a8c88671a2c001960511fd10ae4bc807b0576000c47f81a7168a10ac50f868b111a10ccb028a8c886710cc4bc807b057610ac69e8003111a287c1f98c4b011e194407a88ff034e2d144b584d726561d7c02b8ee1265e56b412c8c508ebf000cb1044d7800623fc2c38bef16ca015441f4433839225aa215c209011e02964bc807b05762d141f98c4b20b224546e5845903721a444328b6b0cee193c241865112d637645f2845b16d2008c5828d270a36320a047c97900f62d141f98c4b0b7e372c04789150576000c47f81a709ae1fac5c98b6916d617b41f084890f861d9c3b4875f0eb21ae42198435085610a40c18153064e0c84052408f92f201ec15d8b45160a0fcc625896b1b96175c2ec888d2b5a24540dc87eb16d6116429c848900462da422d80fb011e446c43c8c5480f72d14598800311f201ec4c48a1e80f725e459881a912d60fcc6258b4500f62c1414e89950a4e245426b8dcb167e11642f6888d13331a3414c931a932b0fcc6258dd912d501ee4468b31051e25e40d4868d05e61c643d385391b96116403d497992f2263600188a692f326940d5896b07e6312c4bc8dd90a4e22345a2868d0532260c1794979911a26944bc8299137525e64d28a1f0d1e1f3c38d8791168a34f44bc83db0b2925e64bc84591b9526262c5888d1a7a0a643e789838e321b7402b81f092f3197c347858b111a34f414c861129461f3a4b5cc8912d6266415c897892d70aec1628ab891330f6c78b43f387e6551c4d243f385920fca0c7c18f033a04aa44bcc5906cd222e2a28887a66a014a43fc0032b4121d62cc8dec80bb000c02e4863816603b242acd9327611aae86186ab1daa0ce486946e98a1227aa355d0d321860c8423690c880fb018437486ab0f02519c03e82c306b1212e0348b26906720cc16582c913f920ce4aa82c712b51d96151942b25261d9234cc6690d32037a416c5070bb6) (ReplayFast.packedGroup 6 0x22043cf872924c60e2476044d78b4602d475e82a729c23a4225cc0011d8a09840008f2b00f23bfc21380591de208ec06e8e9a88670a9c19a441587123c6a1bac02f02a61062129c1531d390166000807904a6098411d841506ea3b2c35580591d990dd61ba825308660ce41968dad216910ce129837521720c9c6d690c4882b0dd412980011b5a318202cc4270c723a2c02c856086eb094c1ba90c106ea094c13086ab000242fc76690b90b1a429c832854d2c4a1e1435792d11ea10f0e07a87d286eb094c0008375219e0ce47684375867e38a4767435f9afe007c29d4335a9420d7a154c54b00c64b3ca03843e81133e1c0a98088823f3eb4a40909280530dcc0008261023e00a41548e9d04c200047958ef300f2094c355802f29023b1a154c029066a09848d2913500f200ac12986ab023e0dcc7c38089a9024212014c00100520224ac7402986ea01e41e182a9066a047c01483451ef500a601584fd0c720dcc28990790b1a570401443c386ea0aa419a8089000201e41298ee71dee3b3431c858d07861dfc37a835f054e524a1e1c37309b90dd619a80011dfe0aa41a2918485530cd404491a1066a02240008efd0112207419a811f06e601e4129826104be08ec1428375083e44c48c18f83217e168c31c8de90a0200a435486ad0d621bd43c487871336153c2e892cf09ba0aa42f7868b0c2215246a3437580f200ac2808335023e0224129823b217e106431c9130866b01e419a811f06e6498c39586c7084e08ec002433584c202240008c24823f047c12f80790002022419a8337067e23f219ad32f067224948a4430b816a1f2a08fc261023e3e1c08f82531ea2047c7b4825f017e047c7b4837304760c2a08fc089000201e40a9958e821b0a9c84c40899b5a142400082530112151443c948f0a860434a0f8697074e31ec24e84c9056218c2086c3a7021a097c130825300f2000428480890a8a2efc14e82a10a86145cace845106e6047c251899e823f523c1088527047612d41fe931301662d4c08f81531892184c19a411f935622c44f28963023e56d21adc999027a17b438e8bff0b26301a19acf691f0a3d44185cb451e9106c66708f6e823f06ac2f78998821b000427740e5836205aa044c08900d20e82044c1970a12022427684f119260f142bd853e8113065c2848d5d192613ac2a1400185420002021d16b20ea10cc7bb4001806e01e4130825f024a047c0448001080e010c06dc0032b4234c42a340018112047c086812500020a7401b807904a6098412f823b050a039406d41eb9ef6054c89440db800600dc02a95a12c42036c00181eb117e28b418582090b0e295c1058a488617000c10a8c5914a907ae1858b1f171224c40f586e10d76208c5f08c110b0e136a0f5c1eb03e2073c71e820915410c2e29c81f10dc21b7c399871b0f5604f458685ef170a2abc24e8b8b17061a14aba861107be11245c9413d8352526a072c37302a22b7c5df80bb008e34c42248367196e48446c8861281b727444d3895f115614e434681ab0f3502261d38000804b04f423a860d2459000618582530b72049401b807904c2097c00080430542047c012806700d22cda021c0b9083a074a012c813080e02240128047008634c40b88bc28113101c072807b01b611a4596808881b710541ba4001824a1f840008f691ee20cd47b640018fc20004092807904a608ec1ad80b501b644cc26b861281b701e4129812500021f841ad80b50476036c83783970c25036e03c80b509ae14040018079005e08ec15080db0d7e1b04922878103e60f0c93b435b805e429c85890630e721edc632835b0a9a3904a4687230e56054485686330b16491435884b903e638cc0fb809d13b11f86000807904a608ec42985010c721f843ba893b005e054c39c851292773d4472083891ea91f8631c893b1e921f847a3493b8c72140401781530832419439c85618ac2137c7174853824a00dc429909521060c8c02e80472115214e000807904a608ec4298f851eb200cca72485382a6018406e90c10a0a00241c590d081bb054c01780b50b460a9c96680dc8003094c092807904c208ec35581c5016a0004429909b1f8a0a9c017815301ba1afc92286f512764bf2429c0b5138642147a780330f6e054c42949c393863e1c7dd83351f59270e05a802f02a651a450480dc80033dd489a915d20e600bc3db806105f61c8c395869d0d8e00023f0c50500662bea032c0651ea2430485b9065005e0e140a985010c72144a032c5a300ca420c83b8f490a0218e41c28b1729c501963ba806522f11e6e3f081f08e8b2d0c0f8430b80060724092803700f2094c130825f04761e6c62c8f7900ba568419e87451a2e4af41948ccd10f2523c4308d67061642e48c39185168a41e2185c03306161cac36386b101b6270c05a8f548f37049401b850dab42151419444e1ab422df207fc25d00ae228a03cc25f01fe01e4056c0ad20290fa6580957f16020d144f740ff824a03fc03c825f207e411c19d901481ff097c03c8dad203e03fc81f832320290eae1b98f7907d211bc50c40ff84be01e480a825f00f20494056ceaf067240ba03cc26104be21fc11d8b3d0c7201e405683ab09c200c43518561083614342848543291e145c28c80ff024a17562ea83391c6917566f78ea88a1b097c1d585d5024a))) (q (q (ReplayFast.packedGroup 6 0x1f446640878a72266203ecc5908a22b7c4b78a99154217b44f981a70a72266403cc20f151d01de0bf8083013e01dc60b8209154501de03c80770906123c9f784d918162bd45ef4079939e08244b740778fae2e1c1048a8e807b356c26c402d85fe018c64c400180ee02e417d8987038201e404380011b8239ec64a8503005a00f4a488cdd138a35a46c18061290201f40a881530d3e3474059803904ca03b2000c08700f201dc05c82e105ba5244044800105450226044833f18dd022619f8c6918e2023c635408780f201dc05c819103324b54a488c9f02d602746ba89c50112021c1cb8dc51b12023e153808e813b02746b48cdd1b8239ec68e8d83006256c204ec191033205ac27f80890062021c04e83371b6902764c382df05ba027467a8d891ade054c0f285130c66097204ec2a7011e3694ad88cf8811f261c16f82e103ca2d6a044c98705be0b8465e8cb5196232e413582a703ca2832043c98705c2355c6a88cf31aaa09ac0a981e512ad01e603c8ca70cde19dc325898705be0b841718cbd196a338c6748cb10c720a9c509407980ee02e4174866f0cee192c4c382df05c20b7404380791cf637140448da503ca013c12e80e90c990226000927e80f300dc1cb80791ad2520c7408dc1259e18e43bf8e41248a3474a3493011b0501e603c8003064a56846af4079872e00c419b8079013a37aca0440798a9a261c288839705f6070416f82e105c60b7410a858b0aba1f0c3bf859f064a491419e95a100f1021e05c807705d219bc33b864b05f6261c0e092b1010e0e5c0448c9518d232846f385110a9a390493d8c6318ee31d42cf85a11a8a321a044c39700620b7c16e833f1ad23a046e086390a26054407f40879cf60cfc64d4079847236bca348d7880ef000c4c381cd00ee0b74171821500a6021c19e926903461a0423683c50322066430d816b26f2142405c867705be0b8433e948f10f2150c11c8267192e3404044959d0952346c03c408981720b8416e899d0d86128c7bc95ad00f1021e03b8987039a067c33781910cfa0b8c16e80030ac60854029846d089a0d9c0e9407985be0b746c78d75011d01de17082dd00520a8a03ac6450c8e0e0a02cc43928fd010e3478cfa807f1c3c360400d805214a400a9514800b00a400280590e9600340b8803f233a44cc8d2864f1c6218ec4c2403f80520014841874b001a05c48998f8501724de477f807900b24c1401380110a12181c0449057218200f405a82430fba0c5435f80d4801b001401491331f0a02e49bc8eff00f24c1400a80110a12003401f8075218208441218607041e420c5f49185054e495405088d4801b0014014874b226638c48d28f8500f201649828027002a00449bc908313ce003486080dd297a010a006d083038644cc7188eff1aee415c01e8a8b231e223418080b7245500261078544800b00a403b9463260a004400a8d77011214240438dad00f2016401393790a8a21e4a4784c7075638fc282842724c61cac36380d7000a003412780091ee501de014930500221424303854510f201da044c029260a00540438509007e545412b8003263e169498184c5032e225203cc02926f21d2c05640758a1200a403a40598e96016401493791d5e01e46d6901e80f30c9c80a4077841e2fa202ccdad0e96016456c8bf7067202fa02cc02926f2016203ac5f926a901669a88ef0807f021c2d882570c8e19141a9883518e500a601f80290002094c8c2832d1b5a45aa021c433210500fe00085090052094c19383390a8614648db4029800221ec014402b85b217bc932402980ea105402c823b0052153449b8088805308ec03c805904a601d428084150c7200ac014842715f500a605c823b00f20164129802b082a01d401f85010052098483f8f491d0a0aa4199907b20ee11a402184b3096e132c07a86511009010e23480010052097c40a9455004a069426683a9096100fe31c8501084a055c20c400180b201d420a807904a6098411d8e370002010c19a803f01ba420a01fc001047601e4014805904a6105403a82611c6e0cd48d0830b232e010c0a9802b016a071412f8c13111a279c01f916b023e10e48bc82ff230a157c7bc80a120ae01dc01e94fa807f08ec71b8043066a279c0a9802b016a071417e803f0c061a8219ac04302a602d42138915067e1112021cfc1067e3e12000c2611c6e016403a8415000201e411d804311da0cce31c815306ea1c44390841f20f9010e20a80750c72094c02c800100f208ec021833302a61c44390908086673e0c19c944c8087105403a863904c238dc02c8253005201e411d8043067e3d24153854d126e0cd43bf96250b1a07aa021c63902a63a141ba87110e42109483d907f008641dc154c3850551010e08f83330085047e21c835e81131dfcb12407584c2022403a9217234a0cdc8ff407580f2105413080891f8a094c02c8dad234a473417d803f2136535403a4089882a01e4129802b00b2098423d808904c211ec20a807904a600ac02c84b902a60ce408f44b984c2094c19c8fac882b10540008dad16a51056000958e84a700041298ee704c23bcc03c823b00b202d430984b904a600046e44253897201e402c800104c2135c78084150002098403c80590972135c7808ec704a600cca408e9c84a7094c26bc23b0b4618e426b84270eea) (ReplayFast.packedGroup 6 0x2a4c1eb843321c500765478a9f06e64bc4623896f1536169c247801c88ef2a7c3e98a9f26ee11cc5478003119a06ac550955915061a3454f87fd0ffe1fac54d89f310f257d414c89990de61c5487190e72ada17a42f584c50e0e0f5c28087c327822a1a239d5c5098a12046ec85172549085e5508465153e083c547857b0d2e29ec1c48217058e0b14551937712dd0e2629c89f2842f000c46681ab154229ec14a95490e2a1c1c38c87a7263a556430785e70cb217b454194a903462a649378aa30c4a188c10b937707122a1a232c465151e2c9400188cd08ca2a3c4f9858b0a8a2a8429983db14f60a5c8878003119a27cc02b8f17024a4b0a232c003119a0f6c550844308670a644f9421984322b4a218cae706223052016c08b0d2200b21c4d28f055604d44e5420b951e2a7c54a820b1199036e0928f6701b611140f2838907160e5c82f43899e8a0e247a14399832e1cec4cb84f11ab90e0627283730732265c11e40db8702079422240018002036a217c0011a59109600088f8883b00044d0441980022bc220bc00110951056000858887db00042ed40c78002031a13ac00104e904a6000812887c7000461943dd800233f21e9c001184108ce0008232875f00042d64169800205a21d6c00116b101ae000806a875700046eb438580022c1a1c1c0010b650dde0008d2086eb00046d8435f800235621adc0010aa90d4e0008476866b000466043338002316a18ac00116a90c2e0008b268603000462b404d80020132003c001000d0bfe000875685fb00043ed42fb800211ca174c0010e490b8e00086d685c300041ee42df80021a9a16ec0010d050b6e000867a85b30004336426b800218f2130c0010a8d097e000924084af00042874253800213220e9c001098d071600084c28193000406441a580020f8a08ac0010229068e0008352834300040d2419f8002310a0ccc6970ed506466598bdc831300043488623099106166058c17170e169c4e74157a91e250208fc19d2ab503fe46183db14d903c669395ac81df090c122887e81bb03bc06e8bbe81df000407080e702ce148a06ed455245a0d8a06bc11d068103160d0921c817f0004089842e8177069c0d480b9800623fa05bc5d70bb213da056c001035a2c8a051c52508563362050c3db079e243a04fc1b924a1027620d841d10fd023e0d680ba8113093c1cb86390ac101f6014848b039501de014826680df00a49c1406d8af64eac6d540639ffa2ce4751846d167d00b60008cf6803b386c38b879d0e3a1ccc36887150d1206a416a84bd27d2185c40493972aea105c946802f05fe018c93c85a1016e34543bf92490e9a53041f68085003a10c407887770d3a15d43fe400f8006507c044869718b2114422d808f001e2e2c60c8933180e06ac2f683d117c64b2404e8a5a801f022410480a1011e06e404493ef093a316422d84510d2e000c007892b17fe2e0c60681a70bda0f445ed92c9013a294a007c089011e027c05081b927de120c62c845b08a21a5c2c5941f15be000c0628373001e16749648565005a069c037806d07a22f82037c3d116e901b634286170592386c9f5871d0e2a1c5c39987770f3a4e5caba85ed0bd6105c43489fa805b24c449488bf120231142f685391989003e050808f0112316422d8451283e2b7c0018527001e24c449488bf12023114ad2400f811e185c04f80a1037202249f7848318b2116c0078aa110ee2e2460283d10106386c2d3801d0fb21c74037802c801f02840d38527011e06e404493ef093a316422d8451283e003c2f68b8114a20f4414c8bd900da0d6a007c3d10a4e028404781b901124fbc2418c5908b611442c5941f15be031403e8077015a20dc41c8b81145a015c0078b75272e01b61a680b2801f1a140d38617026e1d9c3b4876d0e661e9c35c86d50ef6182405180ef01e215bc2b985c10b8a01bc036800e816715ec4d78ab2815b069c30b82c91c36169c4cc801d27d61c740378a510fee00b607780f10e6600b49cb40a1811e022462c845b08a21a5c0018adf13a222ac4d389c907a206ac2f689bf2592257c04ec5271331023e1078089811e0814044408f95be000c5a8808f283e02741ed8c16813b02740508e1b170d02861ed808e813b023c0448373013a0f6c0478c0b188e0f445ef409d8e2e1e7438e87330e2a000c06281370c2e123c9ca9575069a494c1e9868507b621c45c38bdf05aa0b2420b83ad26e61ddc2f589fa811f000c04e892b283e24cc4988685125e2b7c4558089075e14cc929834d272e1d9c3b687a70e3e023c4e38929164a3004a25408f800624cc04788aa813b000c62383ae811f000c04e40898006022449783cf011d027e16a82db151d0226a0f8adf00060f6c1e88b51153e2f7c60b8c1505b6020c62386851816022460a89c7182e302c2478617018a027c3de8b2515ce0b2c97f409f9806302c09b81a7031203cca118b1c8113123c30b8137034e0f444f680890592169c9f4871d0e2e01bc399879d272a4a341bb408fa83e2b7c00188ab123e24cc6238185125604dc30b808f1252116c4e380fb267e0224334871d08961ccc232408f800624bc466856d05b6507c49989310d0a2b7c45580c50bda1de43bb87a70e2a023a04ece1b1201023e001892f126624c432b828525ba022670d89ec80fb000c62c845b0412)) (q (ReplayFast.packedGroup 6 0x7343d38657136a275c4c586ef12b90d4e14292dd136d0cc64d289b708b63164198833585322572198c9b90006229c1ed844308b226ca197c18b183505e600180fb255a4bd4095804724d205e218dc0191b8d0c5e6d3805285d315047f542dba30e45b41968f0085a74d5c25a42bda722117211ec1b9111d0696108937f24d20cf40ab85790a2e14640c48121098a2674ace8007006e053c13041a3800622da032c2bd025a08f403281112815019615e812d047a215c3488211034a068c0ea862324d2146419e803700ca0a1e43a8a7e80cb0af409688570d22068c108833d006e08f431182e900ba01046978507034a0fb426981d50a32194c1b39269098a154411d8065078e0a1c03d83ee847b084419e823c857b215c07480eb01c609943288691042213140d1862300a6044c934814f084908f6133865120b2349c81942198a1616c412d85e0842f004400c801b08490166084867480570164015420b80b2287a0f0c0590eed03f607c80ac80cb03f403241d58a0e0b6427b416d836e51120aac0072521016602c882125aa05b202cc819103e00c425e8817072e016440d842302aa526202cc81f03c2207402c833b100d016640b81e1103a082c405816d03aa203c40c881f072e16bc25f805908720334a3b858f07422f0426584cd0669082e192881e83c305b40ea880f1032207c40b83970a0600c42838ab10c661f7c0a985130fcd075640c881f08220fac3a887270f6e205a0cec2530a85060601a805c82db206440688170302206c31b816d103d060640688170302203c28084c10fbe18e491f88110eba207c3f18397048a2d143f34181903e00c41cb8ca282ab1c9c0aa849a82db12f43138395084212620b5c067082d044643c948f1282141c96d851507d903f61bd81d5232d01963e29192809b1bc43d4402d88122b1455d82bd15d5001e026816d15be001c9bb81e100ca060456f802d033a0784222937700ca177c0928007009a116c07e8f79108e0c2c7b3847b1bb61814a5e8e2309e20c2461c8c2d07ee0f8480640fd83c211140888e3c80cb0784016819d08b6000c19e83f900ca2b7c003804d035a05ac4238f7880cb01340d6934b00ca00b40ce812515be0444003937705ce03f4ad6852f04161cdc11f420b957a110207eca5f01f907860888544833b04442a2800719b106062ef84cf19e104460269455042e1a5c0ce859d041e36fc2bc8adf1a9e001c0c08ca506a6001c026802d26ee2b7c0d681e102221ec410541e183c2014a10bc697033a16741078adf1a9e00b40038181194a0d4c22d8125021e18547bc95ad19d5084e55c90e884173de4014820a833b01340d6934b1a9e1a5c43c948f26ee18c40cac253282106062bd8ab325920f1443c8dda814b161c2f14007805a06b422d80a50302132c9bb84a1000e0e14026934c814b00b40c0845b2742128456f81ad26ee132c0528587009a000c0cb8141070a011c0ca899707a60edc272870b077a37320cac04d032a06b401681810996116c9bb84a102820e140238127050a2b7c9d080a50b0e065c1d783631ef2178c385874326461514173823f04310296052831704d605049704181809a05c207ec45b000618ac0c0404d805a116c228937715be06b400180e90236047407385df009a059c0a0813f02864b7407e93a109b20fc433484cf1572216c2c1877c81fb00b408e804d25ba05040b38adf023603a49bb83f10415013656f802d01ce038408e811b01d2116c9bb81ad062a024c07e84a109964b74052819d009a212403393c51ef2082e2ef84cf15721f92026c5df003201341b580531ef2133c612850905b50676016811d01fa0384073831501262b7c9bb80e902364b7425093250bbe3de42678c4d220503f6001802d01c2039c18a80950f421e3410a40afa5ba0852032c69b264500b60168037035a00b40ce811900064e749a5828509424ddc56f805d04c25684000804101fa01bc0148c9f26f213942738407245a0ddc032820f053e38f411e821880cb4de4001806515721382032d379185e2ddc1098773015e0e0419d8064833b00b40d6820b033a010409580e700b9082e016939d042e082c60e42178022006407b81691641082e0738107015906065d98b6717762ee44888457088504a60c09226805b352c250802d025106060c0833b05a506060c08331065e3bf20c0cdbd22d104a60d6812902ce13bc1ba83408253060406ec0f71c5502960038318805b06b401680fb035a060409480e101ce059c025809300d60c6c276924a80f34bd4334933e805b03ec224844d0be6029200eca9d005a116c54c801d152a2a8403c8003119a2a84016845108b62a642f68a8f13e6021e0d5808680f334e41078a9e805b2a8400e80032586316454784330415007600e8451153a31640018215003a11449618a9c803b2a745508465153e1a5c2bd801d00f2083c06e821715464ddc2408473005a167210bc0dd151e1a34142869700062334164896f25e24cf454983d713e6015cb06811101021ec206eca8f150e571415e9377154501e62328a9f00f200741428465153e2a8400188cd03561a34aa487190f4e0a1462c845b153217b41c48610803b2a841c482171542119454f820f151e15ec34b84771546007416482bd12de2a1c3c692f1267a050431680dc803b2a3c00188cd003a) (q (ReplayFast.packedGroup 6 0x39c07481cb09ce139498580e1000e06b402c811b021604740568169012a0bdc333804b094a2c141418cd880970164056810b02d2001c258804b28862122025c007015a039c07481cb09ce492c0d68059023a025417b8669021605a4025959c815b016408d80e701d2072c27292d52616001c0d6816f027e050c99c87b9074a1cf4267919f242a0cfc7924095823a046c07380e90396138c0d6800302ce1b941ee874680b3039c07481cb09ce4b54065930b01c206b402c80f7015a4c5404a82e1080200b42044095823200ec04a80cf009e0402056c0f700b2046407380e90396139c06580e1035a24d40278101020e039c12b80ad019a011c224410182324b540cb842500ce3d7ca2184cf042503de02c8119082d016602c841701d201640d6820f01ce072c271930b01c2042407b885f00d604a207bc0e9261603dc025812881ef006408480e701d2072c27384e525aa4c2c08a81690286033420093390f720e942678d4123d22ed202cc0cb0076038407380e90202025407b81090546075c02c40f781ce03a40e584e3261606b409792ad01ee0c74094410181ce03a40e584e3035a000c10a81010ee2014a080c003042a03a4065803b26160a8c094932102021a642ce40cb81d2000c0658141261608548d893c482830504074829f0bc9050616e80cb8282038407380e9035a02549e282b1111e18a406542dd8282038407380e9035a072c4bc84e30bca0b741ee9280898f4db494044c5819a5672261c24516890af627382bc83831a2c5eb41938382064a260c3bf0fdd0c6e008831a8387070c3e144bf85321992221c451112d0fb61ed84428467141c1f64161834e0582067c0f9019d067e119819e895b089c13e439b86ba025a1a7cde51b0a47f2178c3f90a550af627885b119090abe34882bc853734ac9d08052832306442c340a7811a236456b8a79156a0f6c3774085814e29dc53780850006001c10788c712ce29cc0d38687164a02341658a590cc6034c2568803144e4a1c53540a794de021414d8b25014d0a6e0428a6f26ee259c10688c7034e2ba4522820f14e60f64589820513ee020c05486b50d96296424987eb02ba04dc53540a7811a29bc9bb896701a62962042c4c3146e0a6c539868f14de13049bb896703520214178871d055e29140538483097d0abe537941f0981029e0428a6f09824ddc4b38a5909260c24897408594de13049bb8967146e0aec5139403098229bc9bb8967146e0aec5138e1f148a0b1404681a909860a6c5398483093e29645358309026e000c4638b13055e057406880850d6e1ae43ac871b0f9e0a140cd885d0b7e298caf083e1085102165378e510152029c4fb808500aa293404f89bc855f130c53784c126ee259c51b82bb144e387c522848314b2127c53580031626231c184829b14e61b2436786cb0e821ae439f8717069e3944053839b0f9e29344fb8055069a0a1470282ae89830a6c5378007098112fe43784be89870a6c53983db097d0a6e14d8967000e29ba14dc209053629dc2618a45042205445898a3705921a2446389f707ae39fa261c15109850a6e0a8829b0986291214dc151146e08444638a6f162613142638a4d010a132424f8a5914d60c2414d44c9946e131c5268211118e13140a88b1314de08244fb8e510d661d045f593d114c60c3471344c78422231c2628151162629bc34b962f041227dc72886b50d964e442418601144e044424044c584220f5c46344c394de259c52c8199283e31645358a7708b6298c726876d0e3e386c1078a36898329dc4b38a6f000629cc51b82c9118e386caf993db0e3a29345228733188e29ac9cb941b042912fe00188c6897b4e4c10c848081e303c4626415982e2056225cd37706cd12865b783db11fd126e0d481ab113d126601b95e28923000c496448b8afa15e42bd8d292a6511dea218069034105660ac8330814302845d683d1123111ce6898ab31a2d11963448bfd0e11077627684e703ba31e2226d3210a3e0f121cacde5072910ce0018d328847083c151422d845a074a210c1a50a89105e6dd8003082e14340db812f255e0372197c417000604b41978260882f00dc01c812c8813000c01b84e082f303ec0bc844c80eb01d464b43ef98ba42121f5c30713550f4e87e921b19390f1e2ef94bd10fd0b7633486710cf24f1416e410d821a456a1dfc24b049221fa18bd0f3062e442a0c0d29103010c5e18b8edf08da552a18bc0551dbe43cc19383bf062e43fa1dfd26d064e0cfc87f89eb22350ef634686110f5e1c7c3da42db85b655721cacd850a8a47ca1c4c3db17a90e162f68086819b0334a7c438184622d7c11a437b94e2124452a428d917223ac1464377998e0efa1b1c02926090a36463890b051a23ca1aacf3720160e5c817435387423de4198433586aa49da190cff51fe20c8419c8ea0864311b41908ff284e3073c3d4865f04e10b6e16d83391bc50cc619a89bb06a6257419889b50bda0844453808706ed0d4e19889b508ae26ea19ac331136a26ec1b189bb12ba354c4dc8335066226d42f68c670f5e1c7c1bd835313490dee19a87cf13190d8e22a89b2866b0dec4dc833506c626921bdc377066b0cd44dd433186621fb44db433193760d4c1984377841e26921b1c9bb0b160d4e1a989b900060814453896d07b6020c69d92070f1e) (ReplayFast.packedGroup 6 0x4a2406892510a8a18fc220410180fe021451a80ed144a000c4628a570fd629d424a87fb07f61efa07bc08500fe28d4346815101da567c51280c914c217b452b8455000623140d382ef0f261c7453a87330fd61f0453440ed8192298404285ed14ae115400188c5034e03b450385cb14da01fc51a82c5052a52c2076ca6d01da29d40648a61010a17b452b845500fe28d43c982c9142e2aa45e48a690ce20534a8940ed94da154451a80c914c202142f68a5708aa000c46281a70cc2285ca4f85bf03350326536807f146a116c0dc80fb010a03b41428295142e217450380e5045617ec0fc925d063603ac44180c881db000c46281a714da01fc51a80ed14ea295c24a85c705920e8c32c8459296103b60568a6c80ff01fc5928a0680ff08ec04292dd14ae172c069807f0bbe21fc074c11d258501fe52b8003118a2ba452187eb00fe29a409b815d0d9a1d6418484590859039e51e82991775039622d8d7a81c308249da40db99b200dc02e804100060ca409082610ebe049487e926901b6038410a88952756160433c8c9325020392070c00319b20ca4090803704c21d7c09290fd24d2036c652928101c215ec2bb8c9301cb0364ad640e181b63364194812521fa1d7c65292810b3a1a5c70040db81c243f4072800319b20ca4648811b01b611046dd80e7024200dc692826125ba03a47d4844502a654048f6802106a60cc423a8d8081d30c947c580211451039e8c181eb00421d8a072c20f050a000c1948cd925ba34cc01b81211c12578a070c329024a336206dc4f3087a13cc803832b202503661f8873b1ef10356990806c819f012c0c040c98342032441640c38186012c07640cd805201f40088df881973a446db9294816b186427a40ad88b62f92053c4c101b1024e14c85350f9a0bcc32f83ba80ff01fc049937714aa01fc04993770906121455b8a66812701fc003837a80ff0dcc03f840312be125c52d407f8126124c52a84830d264dec049848d0926294c90c84830126124c2468a53014e22fc5168a5700e60f5c0428e3d2c76116c2288a5107da17b4274828f052a28046b68a21026a0aec324937d0e3a1c5432d807f0e0e088c15540a7ac76116c157409392c6120c0bd408fa5d236cc11e40719c3605d49cb403f9436255c1648a0e804b012c435400b800e002c5658029000e2e740258bbf183a20540058acb262e00942108143035a509c4ce8b851466117429c8a5f0e9e3802012c007170a012c40a945500162b2c5198bbf028606b49a580772ac2009460e9317006e023c0228c271ae210bc5f3853d0b360652012c007001600a4565400b80962efc0a181ad284e05c40018007120e054411d8093170a029c31984af16da01c4005899d043250844cb803f05d21fc439c84110401002e0258bbf035a4d2c0038b85014e05c42578b6d015a0ea411d9427077e03bc00584070a560494012823104e615c4519402583fa1fc2005c23b004a16ec00540ad82e212bc11d8063015a02d42098427049a384c895857f21bd02d658480251edd02b62579421132e1dca053c04b177e050c0b88483035a4d2c00382c1172e2cd40258b85173e173411d861d173a177c97f87bd0e6604ec1ef8f6e8127012c5df81ad000e2e140a194272696024c5cf82c10b9a3cc44ce8f7481272e1411d813f0286509c0b884af16da024c01285bb133a002a049c171095e08ec4158219012650841b740939e6230bc1218f590fe20df47a9407f8ec21aec21a818302ee02a201fcc2f0ee602d412180d5007e0b4202cc4a707c500860258007035a000c01082f7082e21ac334833d00b203940a1809304ce267403f40938096000c0d6802110d60bdc334875f25024d2c20b8007134601fe01b95a12b390166025802110d6105c08781ad05ee19a410280592c460a0202cc1ad00420bdc3358003009621ac107800700fe024c02c84990865024e001804b004221ac03f820528ba105c10785450e92001c0a88a0501b6177c6c28de5011a15145b08889221e40b48fd90cf069e00bca40888507dd01fe19e838080b351945d54021804204941078545053e0a8403f86950aae012c0d6934b28aa0f8ca32805880ff0084092820f0a8a0a7c150804b02e2177c02581ad269651541f180598096001c00180591bca36141ca834f205a107c57240598096001c0d680031a9a2eac1b38037086656840008bca80430a7c02581ad269608140b88093095e0164003845d0542177ca2a83e301ca083c2a28151014e3614572823f019a10e42cf8c4f00423fa43558427217d00862ef802110fe485c84c810d1be5008604685c705f201fc3888020814f177c0538095812a21fc03182451fd1029e2ef8e3d014e1aac26885cb0b9a0ada053c0ef00c6091c13c4095812a42bc12786aa812b090c71d4093835a0a840259455053e4d2c1f180e5041e151400380031a26024c5d59421245a3de4173902d2292090c86740938006361416b8445014d01661bc804b81ce03a40e584e709ca138c96a8003019600ec98580e1000e012c18f962b0c9e1944925816700b2047408a92f5012607fc58280df041e0f2c7bc84b90d49016696a80e90096193c0b380e70396139c001831f2496194407a962b09c6032c01d80e1000e06b43a493cb012a013c97a8217084a0c5c0ef81e315da3d7c20c80528097))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4096918309f60cd41b98f791b161a442ee89a92a6207720b8d18520f215348948f7b0b1658943bf924528d2519c85c82a5007615fc8058e8522f905be1258249230e4b548054089884e02220b4c1b504fd059e19e826124d2053a0b2c9d5013a461c20f900a82c7384c07786ab049e3f6a0adc64302c904b62838a85022204e496a812d031e11b41e2813902224b54096846d0192000c283854524d221e42a1859b18b221841298cad06da3de40f1815a82c317bc0aec4532946526a088c11102721d2c0149465277205742838003265651bc44a415d8052083c045415b818a35941984159835606a4459414d862a038c0a74139884204de283948f0bfe222a09ac56d0d161652088c5070b32166c16c85d28037006c284933480e34ec406a8019195901961f8838f01cd006e00d8599291e1a44032850710f24dfc0ce80710466062428c8625143204440d2805282234dfc28c82112c6211cc1f88ccd02b236ec025807a80e3166443c8233074d019600d85990d2221943258651090201c4a0f962b00ca11741088053074249a419e8cad029e0bec0de830b0a3258da038c8790ca21a44325886500360844038845100a649a419e811b06de36ec9408f792066029c03b89ff156a23640468ac1010f17bc043407180ca006e09b84810ca21a44325886500e20444108948f0272006c0a6833d041e4bd41d98135206601da0a6c0711b8504e62cc8879291e046492584ef0a324bd4aeb83e51c55006e108813907fe006c19e8e2a8273101c221825101cd01c60928137022221e4a47869102722194328848100e22d4c107811d02863de403d8007098a2efa038c13709021a444328139022204942cc811d024601c436984b280e314649bb810100e234da0a1c9971bb60b8a09cc64f026f04442cc8879291e1a44119850703aa062428c8a190b3221e40ea85190a0e0ddc9c880c5026e3de4277811902b104de08e8f7902b104d694980de8223166410883a70742128c09a8499283e0e9c0888dad09de1174107848100521d9209ac87906e226c400c806724d21d4c17184ee80cb0fcc284933500c902d60e68586815358140b8407180360eb200ecc15016a01c409a8c170862177c102816f139e01c457382cb016a06dc03f8297003a0a7c874401d803a05bc4e7807115ce0b2c054807f163a06cc0e78b4f029a0c04828413581521fac60740a9816a01c4573807f000624bc0b789cf034e302c09b8135182a0a5c0b480e71a4a01cc2468205053e007458e8083039e17bc0ad80a91c1a1adc35a87030d9609b4121815c826b302c0b78135096a05bc4e78c17091e01c457382cb0862177c8ac413580e210c42ef85451c7a059c8fe40b580e22b9c03f8003125e05bc4e781a7170e0b1414982eb0e3a1aec09a882317be050c60b868902ea303c09c80e7188e02d20a1cb8702c2302c607849f02850586001892f02de273c0d38b8700e22b9c162807f05260bac38e86d1026e303c0a184a9090651440734139834e0bac38e86bb0da201cc5a381611c2104d6001892f00ae01fa05ac431027101c605a81631806305403f8291026a305c0c0816f139e2e1c70d87190e06000c49787152866074457c87170f3a1c1c38e86d102ea0b24342887300e24a1c5a7861909f20ab4412821b251a070a038c07f016a30541488163180604d460b818102de273c5c38e1b0e321c0ca1981d10e3a1ccc0018175059224bc0d38871181606149cb957500e2119403989fa82c7303c60a807f016a04d460b868502de273c001892f0372116c5928b8702ea0b2470d87190e3a1c5438186d12566058c03980e7001e05f443e80d1005221720bec29102fe05f409986f704e2097c02a8da90039058ea56816302fe03449d78055288902d605a8181964a303a05acb1d182a04d460b868502de273c5c38175016a562c0c2886d169d02d609a8c1702ea05bc4e78b8700fe305414c8b1d0d0a000c49781a700e602d43308b4e816b386c38b879d0e2a1c1c38e86d1059218641bf80b5055a308c23c928d0a9e1bf493b417582de273c5c38e1b0e3a1aec03f8003125e125c2478c0f01ce302c623882317bd04d62a88b8702ea2c7414e813482eb30542f78c0f00fe000c4978bed010d056e001892f02b6303a0b8c2050039056ea0f815a82df001c607416995d2303a0b3c003125e003c0adc3d701cd050e001892f2c763054228845b180617b4043807e827f012c0b8413988ca302a09ac07f000615444978b87035604fc10a8c1529361c7438a86d10e0e050c3308b4f0aa22e1c001892f035604d44e79377181d04d60fb823b0c6621c4439813505764394873852d0a62419c2a6855b0efe1e1492286d90d8a490c0f9813902b5050e10f86f30856349a09ac133026a505c5a7414180964c5a09fc07f0532305209dc21527623c7c3e9407180e255d423093e8813b02744ea412980ae226208ac633078d04262ac82cf03e9039e001891102122d9c51e80e703562eec086d49b0a72260a084ca3d041a083c10289111772007402b83db00420cc40d396050b2e1a1c58a883b177904060dc845b288903de0cb93fa80930764024844c81db02ccb1740c98096307203fc07f12ca001c536407f94da03b451280c914c202142f68a5708aa05440dc807f146a567c07b8285052a285c503810114d2) (ReplayFast.packedGroup 6 0xcf40258ae50a560e8403e86c3291e05920bac04b00ee0d1c2ef40f7842249a40258037164103260258bbf019200dc42f40c980962efc06b81310af6011c07b887900dd01de3af8211067a012c0d680c9269607240378ae10272523c11c807682d702fc098c0c50009035e0b580d7000a08440ba948f067a316408d845b02720c8498681311df2039a0bad62f02d61a5c2ce857907a505ae34b821102d649a40cc8bf102d6084462c845b067a250c43c92690f7600dc43a416b81ae083c62c95ad08b618fc06d8209276e064a06bc21118b2035c1b980050d2e3de41c6816b06da1bfc6c584e5033902fe0ba8211041e0014687893927320a6443c948f02c6084493487f3250a0cf40be811b017e52ec69893e3073905f6942817d0a1227020bec0fb089e01f413341758422083c0028d0f12724e6414c8ca502c605f40ba816482fb046c089817882eb08ec1b983a707421d7429c89de82cb3294108820f067a00149e58267009e048409880a7132904c60cc800f10ba0bc2090c21101af15ec24c409d8a8a036a03ec3a70eba0e82013c00300f90016002802700df084403e4027800a009c018c20900a64c8406d4027804e00148fd802f0062049419d91f48063009c00291fb005e0cfc78c4027800a00bc0be80330b160e5c01392d5193e524c03092770f0a1abc1f4843f2b1d009e00280270232035a013c033005e0e5c01880050b1604846ee809d024a0602002c50900de222c037812d0b1600cc002802f072e0d8c01381310e96048403092771bba1e1469186af1b5a10fc2ea41219fa6424c044907080df082403793790236316412c859b0b321424236812d10f206d48a2825102e901be2cd93b726f214240378037025a08441338165032604840ce8be704c105962cd850900de4de42cc83ab025a099c9db846d006e08440c78d5d025a05940ce9269039632b47bc80e6839708440ce9269067a2afc143862f04710716001833c8313508420a4033800600cca26807d9d0e036a019cf7b006600a43a583630222001479b8013002a3eb4213807d1eda3d2c3ba86390a9a3d54717823504620dcc7bc84f11be101f601981111f5a1d2c79b807d049e3db203ec2691ef600cc3a58f3702223eb41b18013000a00a403e8f5504ee062426f85a11f4602342e08e2f06e60fc47bc841d1b3d06267bd80330e963cdc0888fad084e00147b68f4b0c72153443d878280fb109c99d40338066146c0c4807d2769062674a8f7b006601f49908b3a80fb0624019c03300f9064e2848abe80673d840e58f371e8614240e28e95006e11b47b680330b423e8c7bd8f611e8607441b08f5480673e2c001824d1ef6109c282803306463e940908fab04c218e435188811f4e1e643cf81930e52152c9318f9506e60e620e8c24d26e107160e28f7a83973dec0e58e9503a20c9c2158da71f1507460e58f7b00a63a5419386e91f15072e7bd846d02363e2c1918fa4838b36b459d41c38c3209fa0dec4ad075906d632983668367335401741b191e20f6c59441a58006098200fc01f00262132051c75f0145058e1b3845d062d03be0d28407024a3aac10880ef140a015c47140ef841e101c0b180ef054609dc6d6959c81df101c092857101dd058e0b18194834b065410783e702c6082404681a510aa08fa0d2c53901df083c20381251d560a141088b03010a03bc45b8a0513fa116c50185ed077a0cfc1a2802e81df02141078407024604942e580ef0d56065461283630b36166400a81c504ea08dca2a848113e103be0778f6e82c703bc0fe8162832b06c40314189841210aa0c2c66908760e0a0c0cc25084e0fa20bfd1af081e46e20bed2bd0a0613fc09691fa82eb47d48fb908f098643320b8c2e7221d00b6016934b060905be1b4836b09ca2e320a8c5cb01cd04eeabd859082132ccc0e040cd873e1652061c5330a6e021203ec12d1f59016e12c80c28077412cacc8eb503ca3c5a017cf7b230a44a483c803b201600bc0f5807d2172016c8c392bd1d0a18e4154917d02ea144a02dc07d217241e48c28f7b025a096c8c194651dee042429480cd001a005482982a5245e14440f3946704d2016a084c07d2172096ca328ef7025a460c2d8850b0076402c0f58f7b005e41e48949185027643bc0b781e900fe04241529461046d042603081090ea901f601d900b03d63dec01790792252461412194690dda1b14a53403ba30a41e42a691291ef600e496a9187257a18e401d8363260a43bc11d8259217251a415385a3126e1bac38687990df20b342e8828f044100ee96a91870072461483c91291ef6460c0b890ef00524b1c2738151217201f4588803b20a609a415294670dce1b6c71681191ded054631c8245054e168c38894e102a2218a0b8d183230a44a496a91870c724af483c854d02de18140b890b90b4624dc6684171a5aa461c8c18605225205bc12c808c8277162c7bd9185225241e42a6806102e243bc0b7813b230e58943bf8785248a24dc357946721720a9401d900b1d0a0aa421f917d02eb45bc3ae83f0827744a40b890ef02de41e48c28f7b041e0824108812d25aa142c652900b0276376412d8ab1217225648be85a908c504ee285804f03964a0415e801102764b9a0b8c171230e4b5480581eb0a52009c00980110a1600a483c91851ef6083c104858b0546)) (q (ReplayFast.packedGroup 6 0x3134515858b0172015c5b68007066202ec0668b6916e217b422b883f1a322d9405a85e281cb03545b68007066203345b4845101ce2dc462685cb01a612241f08102819b2db422d8c5901da17ec5b681b908b605e414e80d514562dc429c828501ca0c3405c805700160cc405d882f10622dbc156868b107e58145b28a8d0b0e073423f80cd0dc21b7c36e865f0ace15a438987ab0f1e182c683834903761414116c5c324f503b607380ed08b22dc2076ca2b16162db422d80ed01aa0a24151831681db2dc45158b6d08b60a44014831681ab03b4116808d159603b45668533048e2b04a0f8ad1158a177ca5e80d4848f0dcc12382d112ed091e0038aca81db2b2c003897703720b5c568824705762b0cb178c59000a4fbc048948f025a116c04683d7158e03b45628ac106ba51dc08a8ac91056054c55442bb8576091a16bcacb048e507c0038ac112ee01cc1eb803285a32b041238073158a0c247bd4011802200640dc88588103020405542cf8cbe0c0a15dc3d100090a1e1438130856712f464641c38586070a157c0050bc5061633c818485571894159429b80962efa143c0d70b9d094e0258ca8848703bc2a2400d84a6090c0778545000e06b4025940504fe4d2c427800c81971114017833f0195094e12180ef0a8a00a4003808d00960d1c57b8ad50a661112121c0ef0a8a090a127d2530bc5090e1218029000e06b4025934b0b6d090e12180ef000e093c61d80c300f9093e29c807c8487001c07780ff00fe00a40258253068e503416b80c3001b40b403e824f048647f400690ce84a7001c07780ff0052177c268884f23f904fe29c95ec81df00a4016c13f0096083c00381ad053612bc252802d269651542db8483050a001496b828705260a0c1298cc3055d00b6000804b177e001c977845d087204fc14d84af035a012c00385df041e03bc2488a55005a015c087429b809651545df8007026204fc1fa804b177e001c098857b027e21e43e994cc851b00bc6128bf3081e262213bc26105760a32116c24707b62b32050c2ab014105fe69f80da82bf05fc1938df682674d3c0294117853a032206cc00501ab15148fe40999ef251dc1f8409182360474085811700a6146c06c809700da035404c829b00a248cc04885fb24de336c11640d982360474029851b022e042c02580d10272001416780e301d6211443c948f0a4a0c5409982d101b204c470e833127de116c10780bb09064c5416c82dd0ede37fc03d815f0d961c5c16d897504ee386c1e88bb085bb012c0a68481096d0b6628d80191b9d0b461d0847719250b3e08d811d00a6146c02592911b9d0b364cb8b0506290b0623494b309e2265c6ed83148197032c1c59294857b0a5c29a87d50cbe341a15dc1ab02e90ac61eb83d503c9000e00188da855f000c525415980060562156c00309410aae00183c88553000c24d42a5800611ca149c003273106c600181b0851b000c1f540af800602ba143c00313290a0e0018d0e8143000c050409b8006026a140c003062509fe0018d1281ff000c07f427d8006311213cc003051909de0018b5684eb000c49c42718006377a136c0031bc109a600188a284cf000c934426180060c1a12fc0032a5d095e0018caa84a7000c6a142518006249a125c00311b9092600188e8848f000c46b423d8006234a11cc00311bd08d600188e28467000c4604231800622f2115c003113508a600188ba8443000c47d421f800623da10dc0031139086600188ca842f000c46842158006233a109c00311dd08460018920841b000c4a44201800622aa0ffc003126107f6001890083ef000c49441f38006251a0f5c003121107a6001891683cf000c48d41e5800623920f1c0031185077600188f083af000c48941d5800622ba0e8c00311b1072e001889e836b000c464419d800623d20c9c00312a1063e00188a48303000c459417d800622820bac003116105ae001894c82cf000c4a741658006240a090c003120d047e001890a8227000c4564107800622a2067c00312950316001893c817f000c486406f8006247202ec00311c1016e001893e8083000c482403783be17ec1144027801e00741ea80e68003000c74380db0002049401b93790a1204e42a285430af2035c00180052bc602fc062400180024de4013400180063a1c0008029065e06e406d802900060cf474380370a8a04b443a816a8003033c08d8119082e044c0258003020e00dc3af826504b2072402e826104fa010402d88950a8a085433c8673178e16140b385bd08ea00041d287b909aa56b417387f480b7046406b8113000600dc13092691d0e038c037887510f2324c09840398072016a087cef12b22043c775812d1de63a3c28083911d7649dc3c28729023e4c2c03192631dcd047e01495910a12222a087c58b021e14244f58b52821f3bac03e858d1de103de1048300817b215c3e980bd00a5038614982950109032607c804f0281020604081832911029e00188b480fb009c898914906723bba03bc39701cd01663e9812d0901013e02c81ad009601dc06b807d041e013c07c926f13d101f602581ad2696084419e8077046208dc07c84c709da038202cc0c901ee01f409f84af094a04840878211067a06b4025807701ae177c0b180a72ac2147411a805909da16d408f407d874e05d406b80770422) (q (ReplayFast.packedGroup 6 0x19602c93a11b710166014801480630e9c008402d809e012c018401580da018c008802d10f2523c1f98509260a17d441a9335041e00540e980df074e498411b824300b212d2018c81500ed00b600883a1074e00c401686910786128c0328cbe805b0004018820f005a018c05c406d88460004104813280cb004c29440638d2e004403192c9291e04b46238005001e316422d810301220fdc6d68c7e80c70044002941f00c6523c007819918b2116c0ab81030122061c1fb8c7e80c71a5c8d88c5908b609ac06d403d83aa0f84089401180020044228808e802301947bc800100c603440088285041e008c0778331010e02ec23e82f30e321e9c38b879d0142040401e823103ce075c29c9506807b000403180d100220a1401e820f004603bc1988087017611f417987190f4e1c5c3ce80a1020258bc38e86bb00da025c04f94290b9204fc51f40a197a22f4c164816901cd021e01e86912592004410780ef066202ec000806301a2008c14281310202039c069808705e61c643d3809f0462079c0eb85390cb9027e008820f004603bc19880bb050a018c06880010262021c179871d0d76040404b809f14760e145d4409f8022083c01180ef066202ec14282f30e3a1aec00081310202208c1e889ff013e08241dc4097810a208c5d740878202195434681e7175e2f1404683b5013e2c6a031c063004e000401e83e880db2ec44118a4680c70044107802300da06b4025934b1682021c14e8ad50572018a036c01100da0a74043c20f004607a45208bd1010e2c62036c06d17a22b5404b815110fd025e008811d0232023e01e834080db4b5403683310022083c011806300f60b241598bd280db018c198820f00460b1456a403d807a009c000803d000a166c2cc8011022201940368f79024604044d780e7011e067c63f408f80ca00f400081010166004401480a1260901b662c803d800a01946d682a480230194036809702620004008803d264e06e407b406d8002014a032c001011e014c6d380c100da0192060c08f00630004018408f80520194047962f000215ec3e9820f01de02e637d958e811f083ca478879282236b4014850906c6146c28b8a1917d2005493081d280cb023c014820900ca019c12f89e106d90196047802902de03041b684e5258a02e4171885108e213c427285e100c90306047806905c602e662c8130811f000405c80530916023c09840b980021424443404f81de013a050c20904bd022e149808b04e9023e34b859c81170a641414089801626aa01ec1b9007901de077814080d7041c10886170fb1011e292952d040500e67718ed900723b9409b8ee1066e3b7201cceb91a22011c01c8320808f3a3476c8089021d00e601c8ec90986043a01ec0f9004e049a01ac5010459009e008811d006a009c2a28340804f004408e8c58802300d4702802700a64e84008815519b2585c048808e804f00d470281b9004e03740974027802200d470281b902aa009c9c8803d0d260fc426782db1a6e3092013c01102aa00d4702804700d6009c045807705620f541eb85cb02d5022e050807780ee022c1e687e8814302742e5838903cd02760e883db15ad01de4338d3705b501ae265801102aa00d4702802f00660274160806b093e11bc2ef80c702be01dc9e4406b806600bc0088155006a381403580cb252a0e5c69b93c680d7001c25b801102aa00d4702806b01420c7423380c100d2053a04ec02f0022055401a8e0503720f040cb809d093e3de4050c0351c0a53ac00881b901ce01ac1998375079a0a3204ec5df23a6133c16d83751849011e0088155006a38140508319005e011c8e9806b093e177c26782da80d7039c01780351c0a53ac06d813902bd011e0088155006a381439d831500ce0db427588790fd1004601a8e050372001c07580e30022042c02384cb00d60274166855309d613c41ad859d0bfa02e4050873b062a220c96e82ae817313ac2a98ded06ca4e840de409d80d600d404e962f050e336204ecf7900d64b7412780a102e205fcad6406b802202442a240478372011c9f78544808f01ac27584e3008e004408580351c0a001c59280db2742148468f84e903f603c4a1c827880d700d466c8b25013a011c008810b01c603ac01a8e050372001c03593a1063a065c00c80b9029a12b41f895ac817351041f8807b2b1d027602380110216038c07580351c0a06e41fc8185262a13b42738543164a336403593a108ea1ee40784047806a3814023931509da139c2a18c9c808f0e1c07382650815004601a80111c0a38aa01ac1b9006a069408d933f0d2606e400384d5096e00d40a3804718b20272011c1bb09062db400380b900f62cc41988a2b019a2da45b885390bda115c0f880e702f2127c5b5928901ca008c0688b0b053a027c31f80d7013907c65b68be502f106ee5b6817b02f3039c0668b6916e2115c2f68a2b0a7202e45988b6d000e0cc45b989750d0a2b3c0e140b996da001c1988a2b019a2da49438b6b01722dcc5b885390bda115c34280e712ea3934636860881db58c42a29208817303b45b686930172006c4e640b981722dc40768a2b00ae2db4003833101762dbc156883f055e2d9433089bc8207049406b40ed817228ac02b80d5189a03b45b7810308a2039c5b885390b96183c3d786e303e1040e62c8b6c81db) (ReplayFast.packedGroup 6 0x1254a2587ad0f4a1d84399879d0012070c5188051143901ce03f8a3304520f6c07b80c908b647ca036c459145901a6114807f07b603dc0648a2b0ab247ea02cc0d30229011e2c38046805b4eac066401b8036018a00cc001007500262f684550761000e034807b01aa00243d08483258611440468005000601b4342801d297a048c02c84ab093a031c01689c70c2e025c235807307c21d9c19b801880d300240038009000a177c034808f013201b4a5e80c901ca47f204cc08d0a6a0024002807b01aa1e842ef81bf0d36271c0648bf3075e036a047c07f00d2002400285df011a14cc04794bd01b101a603d80d5011a01a400e897d0d16069c50080a9003901ee03d808c811f00240028a0a80f701ec00480051416023c347806900060264afa87190e361e9c3c885330cfe197c04e94bd08b2182204ec07b14010266164807b0012001c4aa408f80fe01ee676806903560b940048005011a0324072949b000e1c6438e86dd0d76015c41181ef039a00542c38ae312f60b2403e406980f601a4a11800880f7068c04680a1000608f403d8109043101ee102806981aa02340048005049201a4154824b297a03540508009000a092434380030126068a034c007001101762f782910a6a319a00fc0fb003d002602e80d5001233b450240678e321b740f6405d811e08d4502805d0012000c046820514fa15b404181c10f2a1e2c35d92b31ba1017611a81a7004225fa004c001011e281429b823500ba000c00480d5002a1a3c0d587d114ba02d456e400980ba023c50285370006002478b405d80ba08d2030d6130cad017602b8a048007023434583db00c200141248067047201a40018533188e0174125807388ae17b4a5e848707c20d44a25406987b601a2033c3db00ce01a609181d080cf018422d83db00c20014124824b297a57ec96181cb04da035424a82a9273a1274232805c80c30f6c11a40198eb210a200bcead1dfa109c7944013a49651b430f864a802314e400c4005a83e2f943498017000a00440569391004e127c03080131ef100ce069809e8023001422880170d264ddc00e83d500664e44013849f00ce01cc4be89d10a66111409c88791ef2050c0084067815a007400b9377049607fc10081f70a6617b440081fd00122242030c3f11ef21334030809905be13c46ed406190562b6c017839111190016000801726ee009c06480e70662563c1f4815301a60014019401782f6507c3f5869300c2175c2ec80170c8a02b45f2813901b60bfc3e3826a80c31a4c325819b283e01840739377164a02b403d8aa5004e0652030c0611ef21a4c325862101ea05eca0f87eb0dfe376c1e281c900520644057406182f6507c3f580171ef1014624e82b4808b00740ff8c1107b2003c073403780420052012c1030a72044200fc1ad009604aa00dc3db04190066061807e802704b406d80132842128c323850b03120edc5c683708027191c00c812d0026062408b80da8033191c00b929f08d2117c00c863304ca03bc017803304b600a411d801b205e2b648f790d12222104411189d10522257a00dc02f072e140c073812d15fa0d64030877f248a00040fa8207054e563a00bc0190966012c00c801b09661914323945500521f2400a8025038e005c101804501fa0d5a00dd421132e006414d84b28033127c254801928420dbc009c013248d0066254849f0c8a191c2ec85d7003202dc17f8a188033191c1ad855309d6006c96e84a9093e00540e380370032019c034801f03be09ec0dc81a0806f0dac9d5858700a200dc18e401b8952127c323801a800b001404e40b1800a02c2091c0050561029600280a480070014001411b800a056208bc00502b50076002801c80ff001403f4111800a0ada085c005036102be00280ae814700140514103800a264a07fc005072503e60028e3c81ef001461840f1800a0a02077c00504fd03ae00280fe81cb00146c240e3800a1d8a06fc0052b7d0376002953e81af001418840d1800a10ca066c00504a1032e002932c819300142a240c7800a2602060c00516f502f600289e28177001459440b9800a07ca059c00503d5028600281e4813f00140c0409b800a26b204bc00515dd02460028ba0811f001457b408b800a2e6a043c00516dd01de0028b9880eb00140b54071800a059a036c00515fd01960028aaa80c7001461d405f800a2e4202cc00515ad014e0028ba2809f001461e4031800a2fea016c00515e5006e28580290a5205cc009835e802b00142f1401188f60d541268f66800b00b41078209000a00c400a805900c6004422e8c270bf601c40e940058062013c00a800500b2018c00883170116006c979404f80b2018c228820903f20d9a018c2090002005402c930700a50056032820f00da082402c805f009e099c018801500c600440b18ca51bb20e84979899f096a11c404d830b25e9017e0328059002a014c10481c703b200641298059002a00c402980650412076c03a80bd041e48cc03184b5250e052c02f826f05f101b60318e0080cb00c402c806300ca058c00a8077022e309c0088da70976128c036407780ca0164031801102c649bc9f085fb15124bd41cd956080cb018c032820f0d224b24045800480cb0164064807700ca036a03bc03100db01649f08063002201b469f81af05a501b6031899f2855)))) (q (q (ReplayFast.packedGroup 6 0x14006807f0236015c14c82f300e21c643d3800f8ff20072006c055002a004400580c9001a0a14009892300aa003c22d8340801f00241428007001e16ac09e81131a7220f49d58106801f00241428017000e0014007832d079e006406282330226171c5084019850a002400882ed0cae09b43d6829d0ec226f49e68212802f01540088007000a009c080801700320f5403782310662075c16481a90bda12fa00cc5ab027a029c08983310bda052200bc4570686031408981d7059206a42ac813a8027015400480110192248c1f6400d80aa004400580c9001a0f6c02b910f001603240048011000e00141478019001203840018661007e01f2006ce05001200440038005001a0a6400994f7027a09b41349287028a08bc1fe8201007a4452009ce05000a1c643d38657018a1fe40fb400d8022001c002827100f9002e0058013001a09dc00b80090532526c011802b0172209c22c84908057002413b82990219008e00580130012005c14c80dd002a003413b801101a200ac05c8057004500ae07780d100260054929834d271e0034078800b04ee005c004829929361c7439983db00b64e5c067802b04424e6c2448490805703442c382ab260626f41398001044e062c4b59588804702d452e40178026003400580170012004413b807f01d6006c14a8003019201f44a286612b35007e008802280370b3c0ae4017802e004c004800d00160044064807d14e20b244b1401984ba01f200bc5bf00260024006827700160044064801700fa1944004829500060a144a295292b35005e075949b1502005a009c01f01fe00340058011019201f400d82f5053e0a846828013005616fc00c845120ba00040b6402b8006025407a898f05f9004e064800b001a007c008807d00360a7c1508d0500060bd408e802b0b7e0914328886501ea004c12a92f520ba4362015c00b003e03fc00d829f1502006200dc0c90016004403e801f01fe003400d401f80020324005801100fa00ac001801f001a00bc02b8039053e00d40788991017a08143778970806b007c0058011001a00ac00180c900fa00bc02b8039053e0bd40db82cb006a02ec027820504823adc032403580160044006801f0056000c064807d025200be05c8175040a1a2c16582bf042a033c110898f107616fc0ee85ef165e322a015c01f001a002c00880c90aa20a8410e91211dc2015c0178451040a01f401a80b9042a033c2b68635058600ac110818d03b900d607880a70436027c31c8224805f0a8420b401f850a105c005801f052e000c0178001050a117401a825924dd00d60058291050a0324085820500760124051402f8016007c1488001050a06dc064870b264e042c10283010075008610289f8803f03fc142800d00160044064807d0037105c69284511a0a29c400d896300320b0c0c68a228037171c52a401980fe00440f18a15040a17bc4fa860924be34ea006c02100960034000886a8017002c00d801908a2003400f83668033006406180628033006c00c800b08a20d9c07d8023186a101422594bb088e19e42fb80468047032403e401b840a006600a802100c6021400d8257155a08344f2856d00ae069c2cb940f16561a1c41d8c3e8017002c00c89e5010a018c061801b0192095c1068057034e02ac35b872f06960c3406d4019806e002e031802f010a006c0648023050a081400c8085001233b400580c3039a380410689e50cc2015c5ae80670c9100be102800903560832011c0c3010a008c10280088047006c34782f30c821c641068bf50dba015c4738586802f01fc2d58084801700240708003050a008a004c0f70012014400b800b000600bc06e829701162104421808907b6098402b810516f202940e6847f0dc21b7c36e86bb0f561e3c5a38591052e165415e865f0ace15a401a860a805f00245ce400b80122e74004800b04ee005c07b805100ae022c1ed802f061a010414e94ff01160f6c02b834b0e5a1cd4397875b0dc61af43c780ab0cfe060c32f8437171e4f840e681ec80830c34004808b01ee014458794ff0e620172017c00900a2002c13b801701ba022c0828b792c0a4eac54840238002381a00bc121001301440028023002e0154003853700ae02fc0fe818f092a032408f84590b8e00bc0b288290f5a1e943b087330f3a00240e18041250e087a017c5c70372116c07d8e0b04c6483a00bc0170046047c1ed80f70192000478b40178002017c00b802f01ee032496a8f2900d2116c0138053188e103ca758f1c80d303dc064801725aa3ca402f8023000a116c02985c716fe34e45ca405f802e00bc06480f71e42009c96a8f290836003c78b401781ee03247568005005e014c00b84110bbe3c740e48ab080a703dc0648023113207f2017c00101ee032477e402380d201dc0118053010e00bc00e405380d201dc62380c1093a02cc0288057000a014c003809b019203dc036845b00be00741878495238e5074791406d80d201dc24e80f70122001c04d800500a6007424a845901d9008e05983d707a2008c62380c080d301a400e402f861200ba034c00500a6121c22f80b300a2015c04880f70d0a171c22c806900be032ca2585ed06a101a6064845b1e42483c0e2899d00f101460288a39000a28ca028c08500da28cc0348073145e01fc04280f70d16001c4ad8a2d0b8e) (ReplayFast.packedGroup 4 0x1843d685650ec21aec040400f801a0024008800b000a081400782170026271c06240138d16001422b889328460672007c00900162c9400180110192003a006c0090022002c00280c9001a004c0da8b250033003c00140178bbe47f2009c00b00120f6c008800501922c94009802114b613442ef84591856483c22d8a6480272c94001800d0022003e165807c801b00440038005045625a4592820507b6000c4a981350b92020c3c78c2b240e1e9c4b081cd13ae255c2f7828b1a0d0026008800b000e00140648015001200340078013002e08ac4b481ab07b601f4419825d0cc207ec00c801a802f004c064800b001a004403e800905320054007868d05aa00440038005002e0b1c001801f04d21984943817d03aa17bc30b802302ee009c305820b0f4615ac3808107016a50c2013c5c704f9008e2f7800905321a3416a8a5d2b0605840e687150c7618e42c381e10ad601aa00fc2990d1a06ac1ed8093003318e43cb401780120a640038005014e0fb422c89d28027002c00a800d001e0024008801f00260a643a280428027002416280030592001c00281b504ba584433089bd149d003e004868d0022001c002807f02360a641798a5d0e321c740e687a70d76004c4118587001e00c2009c299000a003c038400d80121a34008800b000e)) (q (ReplayFast.packedGroup 3 0x1a6c00480850372032400680db075e08fa006c5df0006011400e8b1f183208148fe94a90ada0a240798c1f039e17c4382804d0f221ecc0c940098016001c00280c900220024006807f164a271c001829701ae007406f85df241e448c092811d1e5221fc02b8032801b002c004800d001e08144e38007164a000c14b8011000a032400985c90032086c1ed80168033001c59280030b921a2c00880190226115c449942302f900660038b2500060a5c1ed95bd0449004e4b980a713ba15b41ed8060801f003434580090022002c00280c9001e0f6c02b81a7107e581459282050006006414b8a97138e2a9c22b85ed0cae) (q (ReplayFast.packedGroup 2 0xc00a8009019220f401681b28007002c0038005001a0094592800301f202c408a40038016001c00680e3000a009459280030596002404280c300ea015c96e8119021d0036005800d01d24b74005400d8016508c0058b250016002400380050006003461689db00b23012006c00b0d364e4400580050bbe) (ReplayFast.packedGroup 1 0xc00580011c0a00a4001800b0002116c0648eed000600240058007000a271c20640038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31632 : (runProg 6 (evenMask 217) (s31632,get4 s31632 0) p31632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h48 h76 h82 h84 h86 h88 h98 h104 h106 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4344 u106 106),(R (R Z7121 u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R u88 Z1162 88),(R (R Z5228 u84 84) u106 106),Z7833,(R u88 Z1162 88)⟩,⟨Z2137,(R (R Z5839 u48 48) u106 106),Z2137,Z2137⟩,⟨Z3082,(R Z6576 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z300,Z4684,(R (R Z7450 u85 85) u98 98),Z300⟩,⟨Z1392,Z5431,Z1392,Z1392⟩,⟨Z2347,Z6000,Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z6706,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4852 u106 106),Z7657,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5586 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6131 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,(R Z6847 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),Z5112,(R (R Z7750 u98 98) u104 104),(R u15 Z734 15)⟩,⟨Z1932,(R Z5732 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z6430,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3813,(R (R Z6997 u70 70) u98 98),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,Z7144,(R u65 Z30 65)⟩,⟨Z1257,(R (R Z5251 u84 84) u106 106),Z1257,Z1257⟩,⟨Z2153,Z5856,Z2153,Z2153⟩,⟨(R u127 Z3152 127),Z6619,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,Z4755,(R Z7571 u104 104),Z366⟩,⟨(R u76 Z1432 76),(R (R Z5492 u106 106) u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2378,Z6026,Z2378,Z2378⟩,⟨Z3323,Z6736,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z609 76),Z4878,(R Z7685 u118 118),(R u76 Z609 76)⟩,⟨(R u36 Z1819 36),Z5638,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2634 113),Z6160,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,Z6875,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R Z5136 u124 124),(R (R Z7766 u98 98) u118 118),(R u79 Z753 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z5750 u124 124),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z6482,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,(R Z7015 u70 70),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4537 u48 48),Z7166,(R u65 Z115 65)⟩,⟨Z1292,(R (R Z5281 u48 48) u84 84),Z1292,Z1292⟩,⟨Z2224,(R Z5872 u124 124),Z2224,Z2224⟩,⟨Z3200,(R (R Z6648 u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R Z4778 u84 84),(R (R Z7595 u98 98) u118 118),(R u65 Z437 65)⟩,⟨Z1507,Z5533,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6062 u70 70) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,(R (R Z6786 u85 85) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z647 79),Z4895,(R (R Z7710 u94 94) u118 118),(R u79 Z647 79)⟩,⟨(R u36 Z1835 36),(R Z5676 u48 48),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6272,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3680,(R (R Z6922 u70 70) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5166,Z7788,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5803 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R Z6522 u94 94),Z2966,Z2966⟩,⟨Z3880,(R (R Z7034 u70 70) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4628,Z7387,(R u1 Z200 1)⟩,⟨(R u82 Z1329 82),(R Z5300 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2300,(R Z5956 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3242 63),Z6675,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4821,(R Z7634 u94 94),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5564 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6092 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3514,Z6826,Z3514,Z3514⟩⟩,⟨⟨Z695,(R Z5067 u84 84),(R (R Z7734 u98 98) u104 104),Z695⟩,⟨Z1901,Z5706,Z1901,Z1901⟩,⟨(R Z2778 u22 22),(R Z6316 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3722,(R (R Z6975 u70 70) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R Z969 u81 81),Z5186,Z7811,(R Z969 u81 81)⟩,⟨Z2084,(R (R Z5821 u106 106) u124 124),Z2084,Z2084⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6551 u98 98),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z4140,(R Z7100 u104 104),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4372,(R Z7129 u98 98),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5233 u84 84) u124 124),Z7843,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2141,(R (R Z5843 u48 48) u106 106),Z2141,Z2141⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z328 79),Z4697,(R Z7458 u85 85),(R u79 Z328 79)⟩,⟨Z1396,(R Z5450 u48 48),Z1396,Z1396⟩,⟨Z2355,Z6007,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z6712 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4856,(R Z7667 u104 104),(R u76 Z594 76)⟩,⟨(R u36 Z1723 36),Z5597,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6140,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3591,Z6853,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z741 15),Z5116,(R Z7754 u98 98),(R u15 Z741 15)⟩,⟨Z1936,(R (R Z5736 u106 106) u124 124),Z1936,Z1936⟩,⟨Z2855,(R Z6442 u118 118),Z2855,Z2855⟩,⟨Z3823,(R Z7001 u70 70),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4496,(R Z7153 u104 104),(R u1 Z36 1)⟩,⟨Z1264,(R Z5257 u84 84),Z1264,Z1264⟩,⟨Z2157,(R Z5860 u124 124),Z2157,Z2157⟩,⟨(R u127 Z3163 127),Z6628,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4760,(R (R Z7581 u94 94) u104 104),(R Z377 u24 24)⟩,⟨Z1454,(R Z5499 u48 48),Z1454,Z1454⟩,⟨Z2388,(R Z6031 u70 70),Z2388,Z2388⟩,⟨Z3372,(R Z6741 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z613 76),(R Z4883 u106 106),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u76 Z613 76)⟩,⟨(R u36 Z1823 36),(R Z5647 u48 48),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2653 36),Z6168,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3639,Z6882,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z761 15),Z5142,Z7770,(R u15 Z761 15)⟩,⟨Z1977,Z5790,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6494 u94 94) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,(R (R Z7019 u70 70) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4552,Z7171,(R u65 Z126 65)⟩,⟨Z1300,(R (R Z5285 u84 84) u106 106),Z1300,Z1300⟩,⟨Z2237,Z5883,Z2237,Z2237⟩,⟨(R Z3224 u118 118),Z6654,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4783 u84 84),Z7604,(R u65 Z447 65)⟩,⟨Z1516,Z5537,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,Z6806,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4899 u48 48) u124 124),(R (R Z7715 u94 94) u104 104),(R u79 Z658 79)⟩,⟨(R u36 Z1841 36),(R Z5683 u48 48),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u49 Z2701 49),(R Z6286 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3688,(R (R (R Z6936 u70 70) u85 85) u98 98),Z3688,Z3688⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5172 u106 106),(R Z7794 u118 118),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u36 Z2031 36),(R Z5807 u48 48),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2978,(R (R Z6528 u94 94) u118 118),Z2978,Z2978⟩,⟨Z3884,(R Z7058 u98 98),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4649 u106 106),(R (R Z7424 u85 85) u98 98),(R u65 Z238 65)⟩,⟨Z1341,(R Z5304 u84 84),Z1341,Z1341⟩,⟨Z2326,(R Z5970 u85 85),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R Z6683 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4825,(R Z7642 u94 94),(R u76 Z497 76)⟩,⟨Z1619,(R (R Z5570 u106 106) u124 124),Z1619,Z1619⟩,⟨(R u113 Z2528 113),(R Z6098 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3521,(R Z6830 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z710,(R Z5072 u84 84),(R Z7738 u98 98),Z710⟩,⟨Z1918,Z5719,Z1918,Z1918⟩,⟨(R u63 Z2811 63),(R Z6338 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3738,(R (R (R Z6982 u70 70) u94 94) u98 98),Z3738,Z3738⟩⟩,⟨⟨Z990,(R Z5190 u124 124),Z7816,Z990⟩,⟨Z2104,(R Z5826 u124 124),Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z6557 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4164 u106 106),Z7104,(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u48 48),(R Z7133 u98 98),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5238 u84 84),(R Z7848 u118 118),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2145,(R (R (R Z5848 u48 48) u106 106) u124 124),Z2145,Z2145⟩,⟨Z3096,(R Z6595 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z340 79),(R Z4712 u48 48),(R (R Z7471 u85 85) u104 104),(R u79 Z340 79)⟩,⟨Z1403,(R Z5460 u48 48),Z1403,Z1403⟩,⟨Z2365,Z6015,Z2365,Z2365⟩,⟨(R u127 Z3292 127),(R (R Z6721 u70 70) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4869 u106 106),(R (R Z7671 u104 104) u118 118),(R u76 Z601 76)⟩,⟨Z1783,(R Z5606 u124 124),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6147,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R Z6863 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z745 79),(R Z5123 u48 48),(R Z7758 u98 98),(R u79 Z745 79)⟩,⟨Z1940,Z5740,Z1940,Z1940⟩,⟨(R Z2882 u24 24),(R Z6452 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3829,(R (R Z7007 u70 70) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4519,(R Z7157 u104 104),(R u1 Z42 1)⟩,⟨(R Z1282 u81 81),(R Z5263 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2205,(R (R Z5864 u48 48) u124 124),Z2205,Z2205⟩,⟨Z3175,(R Z6636 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4764 u48 48),(R (R Z7586 u94 94) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5509,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2395 u106 106),(R (R Z6042 u70 70) u85 85),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3380,Z6747,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4887 u106 106) u124 124),(R (R Z7694 u94 94) u98 98),(R u76 Z617 76)⟩,⟨(R u36 Z1827 36),Z5654,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2662,Z6246,Z2662,Z2662⟩,⟨Z3656,(R (R Z6890 u70 70) u94 94),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z787 79),Z5147,(R Z7777 u104 104),(R u79 Z787 79)⟩,⟨Z1993,Z5795,Z1993,Z1993⟩,⟨(R u113 Z2947 113),(R Z6500 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R (R Z7025 u70 70) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4600,(R Z7352 u94 94),(R u65 Z130 65)⟩,⟨(R Z1310 u18 18),(R (R Z5292 u84 84) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2242,(R Z5911 u94 94),Z2242,Z2242⟩,⟨(R (R Z3229 u94 94) u118 118),Z6660,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z459,Z4812,(R (R Z7616 u104 104) u118 118),Z459⟩,⟨(R Z1526 u22 22),Z5541,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2499,(R Z6078 u70 70),Z2499,Z2499⟩,⟨Z3456,Z6815,Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z4903 u124 124),(R Z7722 u94 94),Z671⟩,⟨Z1885,(R Z5692 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6298 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R (R Z6961 u70 70) u98 98),Z3703,Z3703⟩⟩,⟨⟨Z926,(R (R Z5176 u106 106) u124 124),(R Z7800 u104 104),Z926⟩,⟨(R u36 Z2037 36),(R (R Z5812 u48 48) u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2987,(R Z6536 u98 98),Z2987,Z2987⟩,⟨Z4016,(R Z7074 u85 85),Z4016,Z4016⟩⟩⟩,⟨⟨⟨Z260,(R Z4661 u106 106),(R (R (R Z7437 u85 85) u94 94) u104 104),Z260⟩,⟨Z1366,(R (R Z5309 u48 48) u84 84),Z1366,Z1366⟩,⟨Z2330,(R Z5986 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3253 127),Z6688,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4834 u48 48),(R Z7646 u98 98),(R u15 Z530 15)⟩,⟨(R Z1630 u24 24),(R Z5577 u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3539,(R (R Z6837 u94 94) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5098 u48 48),(R Z7742 u98 98),(R (R Z722 u70 70) u94 94)⟩,⟨Z1923,(R Z5723 u124 124),Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6404,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3746,(R (R Z6987 u70 70) u94 94),Z3746,Z3746⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5213 u84 84),(R Z7822 u104 104),(R (R Z996 u18 18) u24 24)⟩,⟨Z2109,Z5831,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4188,(R Z7108 u98 98),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4444 u106 106),(R Z7138 u104 104),(R u65 Z24 65)⟩,⟨Z1236,(R (R Z5245 u84 84) u124 124),Z1236,Z1236⟩,⟨Z2149,(R (R Z5852 u106 106) u124 124),Z2149,Z2149⟩,⟨(R u63 Z3128 63),(R Z6603 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4732 u124 124),(R Z7487 u85 85),(R u79 Z346 79)⟩,⟨Z1412,(R Z5488 u106 106),Z1412,Z1412⟩,⟨(R Z2369 u48 48),Z6020,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3299 127),(R Z6728 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4873,Z7677,(R u76 Z605 76)⟩,⟨(R Z1813 u100 100),(R Z5621 u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6155,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,(R (R Z6867 u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),Z5129,(R Z7762 u98 98),(R u79 Z749 79)⟩,⟨Z1944,Z5744,Z1944,Z1944⟩,⟨(R u88 Z2892 88),Z6460,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3842,(R Z7011 u70 70),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4527 u106 106),Z7162,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1287 u81 81),(R Z5267 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2217,(R Z5868 u124 124),Z2217,Z2217⟩,⟨Z3195,(R Z6642 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),(R Z4771 u84 84),(R (R Z7590 u98 98) u104 104),(R u1 Z420 1)⟩,⟨Z1501,Z5523,Z1501,Z1501⟩,⟨(R Z2400 u106 106),(R Z6054 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3395,(R Z6781 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z630 15),Z4891,(R Z7700 u94 94),(R u15 Z630 15)⟩,⟨(R u36 Z1831 36),(R Z5661 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2667 36),(R Z6255 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3665,(R Z6895 u70 70),Z3665,Z3665⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5162,(R Z7781 u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2016,(R Z5799 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6511 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,(R (R Z7029 u70 70) u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4612,(R Z7361 u98 98),(R u76 Z172 76)⟩,⟨(R u82 Z1322 82),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u36 Z2256 36),Z5935,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3237 63),(R Z6667 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4817,Z7624,(R Z482 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5557 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6084 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3467,(R Z6819 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z691,(R Z5061 u84 84),(R Z7729 u94 94),Z691⟩,⟨Z1894,(R Z5698 u48 48),Z1894,Z1894⟩,⟨Z2767,(R (R Z6308 u85 85) u94 94),Z2767,Z2767⟩,⟨Z3710,(R (R Z6969 u70 70) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5180,Z7804,(R (R Z964 u81 81) u84 84)⟩,⟨Z2046,(R Z5817 u106 106),Z2046,Z2046⟩,⟨Z3009,(R (R Z6544 u98 98) u104 104),Z3009,Z3009⟩,⟨(R Z4036 u48 48),(R Z7096 u94 94),(R Z4036 u48 48),(R Z4036 u48 48)⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4668 u106 106) u124 124),(R (R (R Z7446 u85 85) u98 98) u104 104),(R Z270 u22 22)⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨Z2342,(R Z5992 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z6696 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4840,(R (R Z7650 u98 98) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1659,(R (R Z5582 u48 48) u124 124),Z1659,Z1659⟩,⟨Z2541,Z6122,Z2541,Z2541⟩,⟨Z3559,(R Z6842 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),Z5106,(R (R Z7746 u98 98) u118 118),(R u15 Z728 15)⟩,⟨Z1928,(R Z5728 u48 48),Z1928,Z1928⟩,⟨(R u127 Z2837 127),Z6414,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3769,(R (R Z6993 u70 70) u98 98),Z3769,Z3769⟩⟩,⟨⟨Z1141,(R Z5221 u84 84),(R (R Z7828 u104 104) u118 118),Z1141⟩,⟨(R Z2131 u106 106),(R Z5835 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6568 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4240 u48 48) u84 84),Z7115,(R (R Z4240 u48 48) u84 84),(R (R Z4240 u48 48) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4356 u48 48),(R Z7123 u94 94),(R u1 Z4 1)⟩,⟨(R Z1181 u85 85),(R Z5229 u84 84),Z7836,(R Z1181 u85 85)⟩,⟨Z2138,(R Z5840 u106 106),Z2138,Z2138⟩,⟨Z3085,Z6579,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),(R Z4688 u124 124),(R (R (R Z7451 u85 85) u98 98) u118 118),(R u15 Z308 15)⟩,⟨Z1393,(R Z5436 u106 106),Z1393,Z1393⟩,⟨Z2348,(R Z6002 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z6707,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4853,Z7659,(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6132 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R Z6849 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z735 15),(R Z5113 u124 124),(R (R Z7751 u98 98) u104 104),(R u15 Z735 15)⟩,⟨Z1933,(R Z5733 u106 106),Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6438,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3814,(R (R Z6998 u70 70) u98 98),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4484,(R Z7145 u104 104),(R u65 Z32 65)⟩,⟨Z1259,(R (R Z5254 u48 48) u84 84),Z1259,Z1259⟩,⟨Z2154,(R Z5857 u48 48),Z2154,Z2154⟩,⟨(R u127 Z3153 127),Z6620,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4756,(R Z7576 u118 118),(R Z374 u24 24)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5493 u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2382,Z6027,Z2382,Z2382⟩,⟨Z3324,(R Z6737 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z610 76),(R Z4879 u48 48),Z7686,(R u76 Z610 76)⟩,⟨(R u36 Z1820 36),(R Z5639 u48 48),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2635 113),(R Z6163 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,Z6878,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),Z5137,(R Z7767 u98 98),(R u79 Z754 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5751,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),Z6483,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3858,(R (R Z7016 u70 70) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4539 u48 48),Z7167,(R u65 Z116 65)⟩,⟨Z1294,(R Z5282 u84 84),Z1294,Z1294⟩,⟨Z2229,Z5875,Z2229,Z2229⟩,⟨Z3201,(R Z6649 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4780 u48 48) u84 84),(R Z7596 u98 98),(R u65 Z440 65)⟩,⟨Z1510,Z5534,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6063 u70 70) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z6790 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R Z4896 u124 124),(R Z7711 u94 94),(R u79 Z648 79)⟩,⟨(R u36 Z1836 36),Z5677,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6276,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3682,(R (R Z6925 u70 70) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5168 u48 48),(R Z7789 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z5804,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2969,(R Z6524 u94 94),Z2969,Z2969⟩,⟨Z3881,(R Z7035 u70 70),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4632,(R (R Z7412 u85 85) u94 94),(R u1 Z201 1)⟩,⟨Z1330,(R (R Z5301 u84 84) u124 124),Z1330,Z1330⟩,⟨Z2303,Z5958,Z2303,Z2303⟩,⟨(R u63 Z3244 63),Z6679,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4822 u48 48),(R (R Z7636 u94 94) u104 104),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5565,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3515,(R Z6827 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z696,(R (R Z5069 u48 48) u84 84),(R Z7735 u98 98),Z696⟩,⟨Z1905,(R Z5707 u124 124),Z1905,Z1905⟩,⟨(R Z2779 u22 22),(R Z6320 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3733,(R Z6978 u70 70),Z3733,Z3733⟩⟩,⟨⟨Z978,(R Z5187 u48 48),(R Z7813 u118 118),Z978⟩,⟨Z2086,(R Z5822 u106 106),Z2086,Z2086⟩,⟨(R Z3016 u106 106),(R Z6552 u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z4148,Z7101,Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4388,(R (R Z7130 u98 98) u104 104),(R u1 Z9 1)⟩,⟨(R u88 Z1218 88),(R Z5234 u84 84),(R Z7844 u118 118),(R u88 Z1218 88)⟩,⟨Z2142,(R Z5844 u106 106),Z2142,Z2142⟩,⟨Z3093,Z6588,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z331 79),Z4699,(R (R Z7459 u85 85) u118 118),(R u79 Z331 79)⟩,⟨Z1398,Z5453,Z1398,Z1398⟩,⟨Z2356,Z6008,Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R Z6718 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4857 u124 124),(R Z7668 u104 104),(R u76 Z595 76)⟩,⟨Z1737,Z5599,Z1737,Z1737⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6142 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3593,(R Z6854 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z742 79),Z5118,(R Z7755 u98 98),(R u79 Z742 79)⟩,⟨Z1937,(R Z5737 u106 106),Z1937,Z1937⟩,⟨Z2859,(R Z6444 u118 118),Z2859,Z2859⟩,⟨Z3826,(R (R Z7002 u70 70) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4500 u48 48),(R Z7154 u104 104),(R u1 Z37 1)⟩,⟨Z1265,(R Z5259 u84 84),Z1265,Z1265⟩,⟨Z2159,Z5861,Z2159,Z2159⟩,⟨(R u127 Z3164 127),(R Z6631 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4761 u106 106),(R Z7583 u94 94),(R Z378 u24 24)⟩,⟨Z1470,(R Z5503 u48 48),Z1470,Z1470⟩,⟨Z2389,(R Z6032 u70 70),Z2389,Z2389⟩,⟨Z3375,Z6742,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z614 76),(R Z4884 u106 106),(R (R Z7691 u94 94) u98 98),(R u76 Z614 76)⟩,⟨(R u36 Z1824 36),(R (R Z5648 u48 48) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2655 36),(R Z6234 u85 85),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3641,(R Z6883 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R Z5144 u48 48),(R Z7774 u118 118),(R u15 Z766 15)⟩,⟨Z1978,(R Z5792 u48 48),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3862,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4592,(R Z7336 u104 104),(R u65 Z127 65)⟩,⟨Z1301,(R (R Z5288 u48 48) u84 84),Z1301,Z1301⟩,⟨Z2238,(R Z5895 u85 85),Z2238,Z2238⟩,⟨(R (R Z3225 u94 94) u118 118),Z6655,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4799,Z7607,(R u65 Z449 65)⟩,⟨Z1519,(R Z5538 u48 48),Z1519,Z1519⟩,⟨Z2492,(R (R Z6074 u70 70) u104 104),Z2492,Z2492⟩,⟨Z3452,(R Z6807 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),(R Z4900 u48 48),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z659 79)⟩,⟨(R u36 Z1843 36),Z5686,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2706 49),(R Z6288 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3694,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5173 u106 106),Z7795,(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2033,Z5808,Z2033,Z2033⟩,⟨Z2981,(R Z6532 u94 94),Z2981,Z2981⟩,⟨Z3885,Z7062,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4652 u106 106),(R (R Z7427 u85 85) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨Z1343,(R (R Z5305 u84 84) u124 124),Z1343,Z1343⟩,⟨Z2327,Z5978,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z6684 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4827,(R Z7643 u98 98),(R u76 Z499 76)⟩,⟨(R Z1627 u24 24),(R Z5571 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R Z6099 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3522,(R (R Z6832 u94 94) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5090,(R (R Z7739 u98 98) u118 118),(R (R Z718 u70 70) u94 94)⟩,⟨Z1919,Z5720,Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R Z6340 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R (R Z6984 u70 70) u94 94),Z3739,Z3739⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5191,(R Z7817 u118 118),(R (R Z991 u18 18) u24 24)⟩,⟨Z2105,Z5827,Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R Z6559 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4168,(R Z7105 u118 118),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4416 u124 124),(R Z7134 u98 98),(R u65 Z20 65)⟩,⟨(R u88 Z1228 88),(R (R Z5240 u84 84) u106 106),(R Z7849 u118 118),(R u88 Z1228 88)⟩,⟨Z2146,(R (R Z5849 u48 48) u106 106),Z2146,Z2146⟩,⟨Z3097,(R Z6596 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4716 u48 48) u124 124),(R (R Z7473 u85 85) u104 104),(R u79 Z341 79)⟩,⟨Z1405,(R Z5474 u106 106),Z1405,Z1405⟩,⟨Z2366,Z6016,Z2366,Z2366⟩,⟨(R u127 Z3293 127),(R Z6722 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4870,Z7674,(R u76 Z602 76)⟩,⟨Z1808,Z5607,Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z6864 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R Z5125 u124 124),(R Z7759 u98 98),(R u79 Z746 79)⟩,⟨Z1941,(R Z5741 u124 124),Z1941,Z1941⟩,⟨(R Z2883 u24 24),(R Z6454 u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3830,(R Z7008 u70 70),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4520,Z7158,(R u1 Z44 1)⟩,⟨(R Z1283 u81 81),(R (R Z5264 u48 48) u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2210,(R Z5865 u48 48),Z2210,Z2210⟩,⟨Z3177,(R Z6638 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z406,Z4765,(R Z7587 u94 94),Z406⟩,⟨(R (R Z1495 u85 85) u94 94),Z5510,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2396 u106 106),(R (R Z6044 u70 70) u85 85),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3392,(R Z6768 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z618,(R Z4888 u106 106),(R (R (R Z7695 u94 94) u98 98) u118 118),Z618⟩,⟨(R u36 Z1828 36),(R Z5656 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2664 36),Z6248,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3658,(R (R Z6891 u70 70) u98 98),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z788 79),(R Z5158 u106 106),(R Z7778 u104 104),(R u79 Z788 79)⟩,⟨Z2001,(R Z5796 u106 106),Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z6504 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,(R Z7026 u70 70),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z139,Z4601,(R (R Z7355 u98 98) u104 104),Z139⟩,⟨(R u82 Z1316 82),(R (R Z5293 u84 84) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u36 Z2244 36),(R Z5915 u98 98),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3233 63),Z6662,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z478,Z4813,(R Z7617 u104 104),Z478⟩,⟨Z1553,(R Z5552 u106 106),Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R Z6079 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3458,(R Z6816 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z688,(R Z5058 u84 84),(R Z7723 u94 94),Z688⟩,⟨Z1886,Z5693,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z6300 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z6963 u70 70),Z3704,Z3704⟩⟩,⟨⟨Z936,(R Z5177 u106 106),(R (R Z7801 u104 104) u118 118),Z936⟩,⟨Z2040,(R Z5813 u48 48),Z2040,Z2040⟩,⟨Z2989,(R Z6539 u98 98),Z2989,Z2989⟩,⟨(R Z4024 u106 106),(R (R Z7075 u85 85) u104 104),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨Z262,(R Z4663 u106 106),(R (R Z7443 u85 85) u94 94),Z262⟩,⟨Z1369,(R (R Z5310 u84 84) u124 124),Z1369,Z1369⟩,⟨Z2338,(R Z5988 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3254 127),Z6691,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4836 u124 124),(R Z7647 u98 98),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),Z5578,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6110 u85 85),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R Z6838 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5101,(R Z7743 u98 98),(R (R Z723 u70 70) u94 94)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨(R u63 Z2824 63),(R Z6408 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3756,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5215 u84 84) u106 106),(R Z7824 u104 104),(R Z1046 u22 22)⟩,⟨Z2121,(R Z5832 u48 48),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R Z6564 u98 98) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4212 u84 84),Z7109,(R Z4212 u84 84),(R Z4212 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,Z7139,(R u65 Z25 65)⟩,⟨Z1248,(R Z5246 u84 84),Z1248,Z1248⟩,⟨Z2150,(R Z5853 u48 48),Z2150,Z2150⟩,⟨(R u63 Z3137 63),Z6608,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z349,(R Z4751 u84 84),(R (R Z7488 u85 85) u118 118),Z349⟩,⟨Z1421,(R Z5489 u106 106),Z1421,Z1421⟩,⟨(R Z2370 u48 48),(R Z6022 u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3300 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4874 u124 124),Z7679,(R u76 Z606 76)⟩,⟨(R Z1814 u100 100),(R Z5623 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),Z6156,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,(R Z6868 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),(R Z5131 u106 106),(R Z7763 u98 98),(R u79 Z750 79)⟩,⟨Z1946,(R Z5747 u48 48),Z1946,Z1946⟩,⟨(R u88 Z2903 88),(R Z6466 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3845,(R Z7012 u70 70),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z88,(R Z4528 u106 106),Z7163,Z88⟩,⟨Z1288,(R Z5277 u84 84),Z1288,Z1288⟩,⟨Z2218,(R (R Z5869 u48 48) u124 124),Z2218,Z2218⟩,⟨Z3196,(R Z6643 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),(R Z4773 u84 84),(R Z7591 u98 98),(R u1 Z423 1)⟩,⟨Z1503,(R Z5525 u106 106),Z1503,Z1503⟩,⟨Z2401,(R Z6056 u70 70),Z2401,Z2401⟩,⟨Z3397,(R (R Z6782 u85 85) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R Z4892 u124 124),(R Z7702 u94 94),(R u15 Z634 15)⟩,⟨(R u36 Z1832 36),Z5662,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2669,(R Z6256 u98 98),Z2669,Z2669⟩,⟨Z3668,(R Z6896 u70 70),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z792 79),(R Z5163 u124 124),Z7782,(R u79 Z792 79)⟩,⟨Z2019,(R (R Z5800 u106 106) u124 124),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6512 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3876,(R Z7030 u70 70),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4616 u124 124),Z7372,(R u76 Z178 76)⟩,⟨(R u82 Z1323 82),(R (R Z5297 u84 84) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u76 Z2275 76),Z5939,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3238 63),(R Z6668 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4818,Z7626,(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5558,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),(R Z6087 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3500,Z6820,Z3500,Z3500⟩⟩,⟨⟨Z692,(R Z5062 u84 84),(R Z7731 u94 94),Z692⟩,⟨Z1896,(R Z5702 u48 48),Z1896,Z1896⟩,⟨(R Z2775 u22 22),(R (R Z6310 u85 85) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3716,(R (R Z6972 u70 70) u98 98),Z3716,Z3716⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5181 u124 124),(R Z7806 u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨(R u36 Z2049 36),(R Z5818 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6546 u98 98),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z4048,(R Z7097 u98 98),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z4672 u106 106),(R (R Z7447 u85 85) u98 98),(R Z271 u22 22)⟩,⟨Z1387,(R Z5424 u106 106),Z1387,Z1387⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R Z6702 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4845 u48 48),(R Z7651 u98 98),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5583 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6124,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3560,(R Z6843 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),Z5107,(R Z7747 u98 98),(R u15 Z730 15)⟩,⟨Z1929,Z5729,Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,(R (R (R Z6994 u70 70) u98 98) u104 104),Z3773,Z3773⟩⟩,⟨⟨Z1142,(R Z5222 u84 84),(R (R Z7830 u104 104) u118 118),Z1142⟩,⟨(R Z2133 u106 106),Z5836,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6572,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4336,Z7117,Z4336,Z4336⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R Z7127 u94 94),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5231 u48 48) u84 84),Z7839,(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2139,(R (R Z5841 u106 106) u124 124),Z2139,Z2139⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4692,(R (R Z7452 u85 85) u98 98),(R u15 Z309 15)⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨Z2353,(R Z6004 u104 104),Z2353,Z2353⟩,⟨(R u63 Z3265 63),Z6708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4854,Z7662,(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5589,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6135,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,Z6850,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z737 15),Z5114,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u15 Z737 15)⟩,⟨Z1934,(R (R Z5734 u48 48) u106 106),Z1934,Z1934⟩,⟨(R u127 Z2850 127),Z6439,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3816,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4488 u106 106),Z7147,(R (R u65 Z34 65) u81 81)⟩,⟨Z1260,(R Z5255 u84 84),Z1260,Z1260⟩,⟨Z2155,(R (R Z5858 u48 48) u124 124),Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R Z6623 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z375,Z4757,Z7577,Z375⟩,⟨Z1447,(R Z5495 u48 48),Z1447,Z1447⟩,⟨Z2383,Z6028,Z2383,Z2383⟩,⟨Z3325,(R Z6738 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z611 76),Z4880,(R (R Z7688 u94 94) u98 98),(R u76 Z611 76)⟩,⟨(R u36 Z1821 36),Z5640,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2636 113),(R Z6164 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,Z6880,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z757 79),Z5139,(R (R Z7768 u98 98) u118 118),(R u79 Z757 79)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z5752 u124 124),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2927 49),(R Z6486 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3859,(R (R Z7017 u70 70) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4540 u48 48),Z7169,(R u65 Z117 65)⟩,⟨Z1295,(R (R Z5283 u84 84) u124 124),Z1295,Z1295⟩,⟨Z2230,(R Z5879 u70 70),Z2230,Z2230⟩,⟨Z3209,(R Z6650 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z441 65),(R Z4781 u84 84),(R Z7598 u104 104),(R u65 Z441 65)⟩,⟨Z1512,(R Z5535 u106 106),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6064 u70 70) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R (R Z6791 u85 85) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),Z4897,(R (R Z7713 u94 94) u104 104),(R u79 Z656 79)⟩,⟨(R u36 Z1837 36),(R Z5678 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6282,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3683,(R (R Z6930 u70 70) u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5170 u124 124),Z7790,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5805 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R (R Z6526 u94 94) u118 118),Z2976,Z2976⟩,⟨Z3882,(R (R Z7036 u70 70) u118 118),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4636 u48 48),(R (R Z7413 u85 85) u98 98),(R u1 Z213 1)⟩,⟨(R u82 Z1334 82),(R Z5302 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z6680,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z491,Z4823,(R Z7640 u94 94),Z491⟩,⟨Z1606,(R (R Z5568 u48 48) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z6828,Z3517,Z3517⟩⟩,⟨⟨Z697,(R Z5070 u84 84),(R Z7736 u98 98),Z697⟩,⟨Z1911,Z5717,Z1911,Z1911⟩,⟨Z2806,(R (R Z6323 u85 85) u104 104),Z2806,Z2806⟩,⟨Z3735,(R Z6979 u70 70),Z3735,Z3735⟩⟩,⟨⟨Z979,(R (R Z5188 u48 48) u124 124),Z7814,Z979⟩,⟨Z2095,Z5823,Z2095,Z2095⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6555 u98 98),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z4156,Z7102,Z4156,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4396 u106 106),(R Z7131 u98 98),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5235 u84 84),Z7845,(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2143,(R (R Z5845 u106 106) u124 124),Z2143,Z2143⟩,⟨Z3094,Z6591,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R (R Z7468 u85 85) u104 104),(R u79 Z334 79)⟩,⟨Z1399,Z5455,Z1399,Z1399⟩,⟨Z2357,Z6011,Z2357,Z2357⟩,⟨(R u63 Z3271 63),(R Z6719 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4858,(R Z7669 u104 104),(R u76 Z599 76)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨Z2594,(R Z6143 u104 104),Z2594,Z2594⟩,⟨Z3598,Z6855,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z743 79),(R Z5120 u106 106),(R Z7756 u98 98),(R u79 Z743 79)⟩,⟨Z1938,Z5738,Z1938,Z1938⟩,⟨Z2871,Z6448,Z2871,Z2871⟩,⟨Z3827,(R Z7004 u70 70),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R Z7155 u104 104),(R u1 Z39 1)⟩,⟨Z1267,(R (R Z5261 u84 84) u106 106),Z1267,Z1267⟩,⟨Z2162,(R Z5862 u124 124),Z2162,Z2162⟩,⟨(R u127 Z3165 127),(R Z6632 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4762,(R Z7584 u94 94),(R Z379 u24 24)⟩,⟨Z1471,(R (R Z5504 u48 48) u124 124),Z1471,Z1471⟩,⟨Z2390,(R Z6038 u70 70),Z2390,Z2390⟩,⟨Z3376,Z6745,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4885 u48 48) u106 106),(R (R Z7692 u94 94) u98 98),(R u76 Z615 76)⟩,⟨(R u36 Z1825 36),(R Z5649 u48 48),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2656,Z6242,Z2656,Z2656⟩,⟨Z3652,(R (R Z6886 u70 70) u85 85),Z3652,Z3652⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5145,Z7775,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1980,Z5793,Z1980,Z1980⟩,⟨(R u113 Z2943 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R (R Z7021 u70 70) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4593 u106 106),Z7340,(R u65 Z128 65)⟩,⟨Z1304,(R (R Z5290 u84 84) u124 124),Z1304,Z1304⟩,⟨Z2240,Z5903,Z2240,Z2240⟩,⟨(R (R Z3227 u94 94) u118 118),Z6656,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4806 u106 106),(R Z7613 u104 104),(R u65 Z450 65)⟩,⟨(R Z1522 u22 22),Z5539,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2493,(R (R Z6075 u70 70) u104 104),Z2493,Z2493⟩,⟨Z3454,(R Z6808 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z660 79),(R Z4901 u124 124),(R (R Z7717 u94 94) u104 104),(R u79 Z660 79)⟩,⟨Z1871,(R (R Z5689 u48 48) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6290,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R (R Z6943 u70 70) u85 85),Z3697,Z3697⟩⟩,⟨⟨Z917,(R (R Z5174 u48 48) u106 106),(R Z7796 u118 118),Z917⟩,⟨Z2034,(R Z5809 u124 124),Z2034,Z2034⟩,⟨Z2984,(R Z6534 u98 98),Z2984,Z2984⟩,⟨(R Z3946 u106 106),Z7067,(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨Z249,(R Z4656 u106 106),(R (R Z7432 u85 85) u118 118),Z249⟩,⟨Z1363,(R (R Z5307 u48 48) u84 84),Z1363,Z1363⟩,⟨Z2328,Z5980,Z2328,Z2328⟩,⟨(R u127 Z3251 127),Z6686,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4829,(R Z7644 u98 98),(R Z510 u106 106)⟩,⟨(R Z1628 u24 24),(R Z5573 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6100 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z6834 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R Z720 u94 94),Z5093,(R Z7740 u98 98),(R Z720 u94 94)⟩,⟨Z1920,(R Z5721 u48 48),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R Z6348 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3741,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z5192 u124 124),(R Z7820 u104 104),(R (R Z993 u18 18) u24 24)⟩,⟨Z2107,(R Z5828 u48 48),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6560 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4172,Z7106,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R (R Z7135 u98 98) u118 118),(R u65 Z21 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5243 u48 48) u84 84),Z7850,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2147,(R (R Z5850 u106 106) u124 124),Z2147,Z2147⟩,⟨Z3124,Z6599,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R Z4720 u48 48),(R (R Z7481 u85 85) u118 118),(R u79 Z343 79)⟩,⟨Z1407,(R Z5481 u106 106),Z1407,Z1407⟩,⟨Z2367,Z6018,Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4871,Z7675,(R u76 Z603 76)⟩,⟨Z1809,(R Z5618 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2621 113),Z6150,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z6865 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),Z5126,(R Z7760 u98 98),(R u79 Z747 79)⟩,⟨Z1942,Z5742,Z1942,Z1942⟩,⟨(R Z2884 u24 24),(R Z6455 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3831,(R (R Z7009 u70 70) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4524,Z7159,(R u65 Z63 65)⟩,⟨(R Z1285 u81 81),(R Z5265 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2212,(R Z5866 u124 124),Z2212,Z2212⟩,⟨Z3186,(R Z6639 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R Z7588 u98 98),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),Z5512,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u106 106),(R Z6050 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3393,(R Z6772 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),Z4889,(R (R Z7696 u94 94) u98 98),(R u15 Z621 15)⟩,⟨(R u36 Z1829 36),(R Z5659 u48 48),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,(R Z6250 u94 94),Z2665,Z2665⟩,⟨Z3660,(R Z6893 u70 70),Z3660,Z3660⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5159,(R Z7779 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2002,(R Z5797 u106 106),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,(R Z7027 u70 70),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,Z4604,(R Z7356 u98 98),Z141⟩,⟨Z1317,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1317,Z1317⟩,⟨Z2245,(R Z5927 u104 104),Z2245,Z2245⟩,⟨(R u63 Z3234 63),Z6663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4814,Z7618,(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5555 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),(R Z6080 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3460,Z6817,Z3460,Z3460⟩⟩,⟨⟨Z689,(R Z5059 u84 84),(R Z7724 u94 94),Z689⟩,⟨Z1892,(R Z5694 u48 48),Z1892,Z1892⟩,⟨(R u113 Z2743 113),(R Z6302 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R (R Z6964 u70 70) u104 104),Z3706,Z3706⟩⟩,⟨⟨Z941,Z5178,(R Z7802 u104 104),Z941⟩,⟨(R u36 Z2042 36),(R Z5814 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2990,(R Z6540 u98 98),Z2990,Z2990⟩,⟨Z4028,(R Z7079 u85 85),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4664 u106 106),(R (R Z7444 u85 85) u98 98),(R Z268 u22 22)⟩,⟨Z1370,(R Z5311 u84 84),Z1370,Z1370⟩,⟨Z2339,(R Z5990 u98 98),Z2339,Z2339⟩,⟨(R u127 Z3255 127),Z6692,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4837,(R Z7648 u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1650 88),(R Z5579 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),Z6118,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z6839 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z726 15),Z5103,(R Z7744 u98 98),(R u15 Z726 15)⟩,⟨Z1925,(R Z5725 u106 106),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z6410 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,(R (R Z6991 u70 70) u94 94),Z3763,Z3763⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5218 u48 48) u84 84),(R (R Z7825 u104 104) u118 118),(R Z1048 u22 22)⟩,⟨Z2122,(R (R Z5833 u48 48) u124 124),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6566 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4220 u84 84),(R Z7111 u104 104),(R Z4220 u84 84),(R Z4220 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4456 u48 48),Z7142,(R u65 Z27 65)⟩,⟨Z1254,(R Z5247 u84 84),Z1254,Z1254⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u63 Z3140 63),Z6612,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,Z4753,(R Z7567 u94 94),Z353⟩,⟨(R u76 Z1423 76),(R (R Z5490 u48 48) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2376,(R Z6023 u118 118),Z2376,Z2376⟩,⟨Z3317,(R Z6730 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z607 76),Z4875,Z7682,(R u76 Z607 76)⟩,⟨(R Z1815 u100 100),(R Z5635 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6158,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z6871,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),Z5132,(R (R Z7764 u98 98) u118 118),(R u79 Z751 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R Z5748 u48 48) u124 124),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6470,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3847,(R Z7013 u70 70),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4532,Z7164,(R u1 Z91 1)⟩,⟨Z1289,(R (R Z5278 u84 84) u106 106),Z1289,Z1289⟩,⟨Z2219,(R Z5870 u48 48),Z2219,Z2219⟩,⟨Z3197,(R Z6644 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R Z4775 u84 84),(R Z7592 u98 98),(R u1 Z426 1)⟩,⟨Z1504,(R Z5528 u48 48),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6058 u70 70) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R (R Z6783 u85 85) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),Z4893,(R Z7704 u94 94),(R u79 Z645 79)⟩,⟨(R u36 Z1833 36),(R Z5673 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6260,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3671,(R (R Z6899 u70 70) u118 118),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z793 79),Z5164,Z7784,(R u79 Z793 79)⟩,⟨Z2022,(R Z5801 u106 106),Z2022,Z2022⟩,⟨Z2961,(R Z6514 u94 94),Z2961,Z2961⟩,⟨Z3878,(R Z7031 u70 70),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4620,(R Z7380 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1324,(R Z5298 u84 84),Z1324,Z1324⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5943,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3239 63),Z6671,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z484,(R Z4819 u106 106),(R Z7630 u118 118),Z484⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5562 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6090 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3510,(R Z6822 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z693,(R Z5064 u84 84),(R (R Z7732 u94 94) u118 118),Z693⟩,⟨Z1899,(R (R Z5703 u48 48) u124 124),Z1899,Z1899⟩,⟨(R Z2776 u22 22),(R (R Z6312 u85 85) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3718,(R Z6973 u70 70),Z3718,Z3718⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5182,Z7808,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2054 u48 48),(R (R Z5819 u48 48) u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z3013 u124 124),(R Z6547 u98 98),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z4135,Z7098,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4676,(R (R Z7448 u85 85) u98 98),(R Z272 u22 22)⟩,⟨Z1388,(R Z5427 u48 48),Z1388,Z1388⟩,⟨Z2344,Z5995,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R Z6703 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4848,(R Z7653 u104 104),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5584 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6128 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3561,(R Z6845 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z731 15),(R Z5108 u106 106),(R (R Z7748 u98 98) u104 104),(R u15 Z731 15)⟩,⟨Z1930,(R Z5730 u124 124),Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R Z6423 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3799,(R (R Z6995 u70 70) u98 98),Z3799,Z3799⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5224 u84 84),(R Z7831 u104 104),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R Z5837 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3068 u124 124),(R Z6574 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R Z4341 u106 106),(R (R Z7118 u94 94) u98 98),(R Z4341 u106 106),(R Z4341 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4368,(R Z7128 u98 98),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5232 u84 84),Z7841,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2140,(R Z5842 u106 106),Z2140,Z2140⟩,⟨Z3091,Z6583,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z320 15),(R Z4696 u48 48),(R (R Z7454 u85 85) u104 104),(R u15 Z320 15)⟩,⟨Z1395,(R Z5447 u106 106),Z1395,Z1395⟩,⟨Z2354,Z6006,Z2354,Z2354⟩,⟨(R u63 Z3266 63),(R Z6711 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4855 u48 48),(R Z7665 u118 118),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5594 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3589,Z6851,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z739 15),Z5115,(R (R Z7753 u98 98) u104 104),(R u15 Z739 15)⟩,⟨Z1935,(R Z5735 u106 106),Z1935,Z1935⟩,⟨(R u127 Z2852 127),Z6440,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3817,(R (R Z7000 u70 70) u98 98),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z35,Z4492,(R Z7150 u118 118),Z35⟩,⟨Z1262,(R (R Z5256 u84 84) u124 124),Z1262,Z1262⟩,⟨Z2156,(R Z5859 u48 48),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z6624 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4759,(R (R Z7578 u94 94) u98 98),(R Z376 u24 24)⟩,⟨Z1452,Z5498,Z1452,Z1452⟩,⟨Z2384,(R Z6030 u70 70),Z2384,Z2384⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z612 76),(R Z4881 u124 124),(R (R Z7689 u94 94) u98 98),(R u76 Z612 76)⟩,⟨(R u36 Z1822 36),(R Z5643 u48 48),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,Z6167,Z2647,Z2647⟩,⟨Z3637,(R Z6881 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z760 15),(R Z5141 u106 106),(R Z7769 u104 104),(R u15 Z760 15)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z5789 u106 106),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),Z6492,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3860,(R (R Z7018 u70 70) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4544,(R Z7170 u118 118),(R u65 Z118 65)⟩,⟨Z1298,(R Z5284 u84 84),Z1298,Z1298⟩,⟨Z2236,Z5882,Z2236,Z2236⟩,⟨Z3215,(R Z6651 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4782 u84 84) u124 124),(R Z7603 u118 118),(R u65 Z446 65)⟩,⟨Z1513,Z5536,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6067 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z6792 u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z4898 u48 48),(R (R Z7714 u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R u36 Z1838 36),Z5679,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6284,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3686,(R (R Z6933 u70 70) u85 85),Z3686,Z3686⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5171,Z7791,(R u86 (R u82 Z907 82) 86)⟩,⟨Z2029,Z5806,Z2029,Z2029⟩,⟨Z2977,(R (R Z6527 u94 94) u118 118),Z2977,Z2977⟩,⟨Z3883,Z7055,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4648,(R (R Z7423 u85 85) u94 94),(R u65 Z233 65)⟩,⟨(R Z1337 u94 94),(R (R Z5303 u48 48) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z6682 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4824 u124 124),(R (R Z7641 u94 94) u118 118),(R u76 Z496 76)⟩,⟨Z1618,(R Z5569 u106 106),Z1618,Z1618⟩,⟨(R u113 Z2527 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3519,(R (R Z6829 u94 94) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z704,(R (R Z5071 u84 84) u124 124),(R Z7737 u98 98),Z704⟩,⟨Z1912,(R Z5718 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2808 63),(R Z6330 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3737,(R (R Z6980 u70 70) u118 118),Z3737,Z3737⟩⟩,⟨⟨Z980,(R Z5189 u48 48),(R Z7815 u118 118),Z980⟩,⟨Z2096,(R Z5824 u48 48),Z2096,Z2096⟩,⟨Z3018,(R Z6556 u98 98),Z3018,Z3018⟩,⟨Z4160,Z7103,Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4400,(R Z7132 u98 98),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5236 u84 84),Z7847,(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2144,(R (R Z5847 u48 48) u106 106),Z2144,Z2144⟩,⟨Z3095,Z6592,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z335 79),Z4708,(R (R Z7469 u85 85) u104 104),(R u79 Z335 79)⟩,⟨Z1401,(R Z5457 u106 106),Z1401,Z1401⟩,⟨Z2358,Z6012,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4868,(R Z7670 u104 104),(R u76 Z600 76)⟩,⟨(R u36 Z1770 36),(R Z5604 u48 48),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),(R Z6144 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3601,(R Z6861 u118 118),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z744 79),Z5121,(R (R Z7757 u98 98) u118 118),(R u79 Z744 79)⟩,⟨Z1939,(R Z5739 u48 48),Z1939,Z1939⟩,⟨(R Z2881 u24 24),(R Z6450 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3828,(R Z7006 u70 70),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4517,(R (R Z7156 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z1268,(R Z5262 u84 84),Z1268,Z1268⟩,⟨Z2191,(R Z5863 u48 48),Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R Z6635 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4763,(R Z7585 u94 94),(R u88 Z385 88)⟩,⟨Z1492,(R Z5505 u48 48),Z1492,Z1492⟩,⟨Z2394,(R Z6040 u70 70),Z2394,Z2394⟩,⟨Z3378,(R Z6746 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z616 76),(R Z4886 u106 106),(R (R Z7693 u94 94) u98 98),(R u76 Z616 76)⟩,⟨(R u36 Z1826 36),(R Z5650 u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2661 36),Z6244,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3654,(R Z6888 u70 70),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z786 79),(R Z5146 u124 124),(R Z7776 u104 104),(R u79 Z786 79)⟩,⟨Z1989,(R Z5794 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6498 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R Z7022 u70 70),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4596 u106 106),(R Z7350 u94 94),(R u65 Z129 65)⟩,⟨Z1307,(R Z5291 u84 84),Z1307,Z1307⟩,⟨Z2241,Z5907,Z2241,Z2241⟩,⟨(R (R Z3228 u94 94) u118 118),Z6659,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4809 u48 48),(R Z7615 u104 104),(R u65 Z452 65)⟩,⟨(R Z1525 u22 22),(R Z5540 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2496,(R (R Z6076 u70 70) u104 104),Z2496,Z2496⟩,⟨Z3455,(R Z6811 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z669,Z4902,(R Z7718 u94 94),Z669⟩,⟨Z1873,(R Z5690 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2712 49),Z6292,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3701,(R (R Z6945 u70 70) u85 85),Z3701,Z3701⟩⟩,⟨⟨Z922,(R Z5175 u106 106),(R Z7798 u104 104),Z922⟩,⟨(R u36 Z2036 36),(R Z5811 u48 48),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2986,(R Z6535 u98 98),Z2986,Z2986⟩,⟨Z4008,(R (R Z7072 u85 85) u98 98),Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z258,(R (R Z4660 u48 48) u106 106),(R (R (R Z7434 u85 85) u94 94) u98 98),Z258⟩,⟨Z1364,(R (R (R Z5308 u48 48) u84 84) u124 124),Z1364,Z1364⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R u127 Z3252 127),Z6687,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4830,(R (R Z7645 u98 98) u104 104),(R u15 Z525 15)⟩,⟨Z1629,Z5574,Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R Z6836 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5095 u106 106),(R (R Z7741 u98 98) u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨Z1922,Z5722,Z1922,Z1922⟩,⟨(R u63 Z2821 63),Z6402,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3745,(R (R Z6986 u70 70) u94 94),Z3745,Z3745⟩⟩,⟨⟨(R Z995 u24 24),(R Z5210 u84 84),(R (R Z7821 u104 104) u118 118),(R Z995 u24 24)⟩,⟨Z2108,(R Z5830 u124 124),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R Z6562 u98 98) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4176 u48 48),(R Z7107 u94 94),(R Z4176 u48 48),(R Z4176 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4436,(R Z7136 u98 98),(R u65 Z23 65)⟩,⟨Z1235,(R Z5244 u84 84),(R Z7852 u118 118),Z1235⟩,⟨Z2148,(R Z5851 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3127 63),Z6600,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4728,(R (R Z7486 u85 85) u118 118),(R u79 Z344 79)⟩,⟨Z1409,Z5487,Z1409,Z1409⟩,⟨Z2368,Z6019,Z2368,Z2368⟩,⟨(R u127 Z3298 127),(R Z6726 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4872 u48 48),(R Z7676 u118 118),(R u76 Z604 76)⟩,⟨(R Z1812 u100 100),Z5619,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6152,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z6866 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),Z5127,(R (R Z7761 u98 98) u118 118),(R u79 Z748 79)⟩,⟨Z1943,(R Z5743 u48 48),Z1943,Z1943⟩,⟨(R Z2885 u24 24),(R Z6456 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3832,(R Z7010 u70 70),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4525 u106 106),Z7160,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1286 u81 81),(R (R Z5266 u84 84) u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2214,Z5867,Z2214,Z2214⟩,⟨Z3194,(R Z6640 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R Z4770 u84 84),(R Z7589 u98 98),(R u1 Z415 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5519 u124 124),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2399 u106 106),(R Z6052 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3394,Z6776,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z622 15),(R Z4890 u48 48),(R (R Z7698 u94 94) u104 104),(R u15 Z622 15)⟩,⟨(R u36 Z1830 36),Z5660,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),(R Z6254 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3661,(R (R Z6894 u70 70) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5161 u48 48),(R (R Z7780 u104 104) u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2015,(R (R Z5798 u48 48) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,(R Z7028 u70 70),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4608 u48 48),(R (R Z7360 u98 98) u118 118),(R u36 Z160 36)⟩,⟨Z1318,(R (R Z5295 u84 84) u106 106),Z1318,Z1318⟩,⟨(R u36 Z2250 36),Z5931,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3235 63),Z6664,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4815,Z7622,(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5556,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,(R Z6082 u70 70),Z2503,Z2503⟩,⟨Z3465,(R Z6818 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z5060 u84 84),(R Z7726 u94 94),Z690⟩,⟨Z1893,Z5697,Z1893,Z1893⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6306 u85 85) u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3708,(R Z6968 u70 70),Z3708,Z3708⟩⟩,⟨⟨Z960,(R Z5179 u48 48),Z7803,Z960⟩,⟨(R u36 Z2043 36),(R Z5816 u124 124),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2998,(R (R Z6543 u98 98) u104 104),Z2998,Z2998⟩,⟨Z4032,Z7095,Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4665 u106 106) u124 124),(R (R Z7445 u85 85) u98 98),Z269⟩,⟨Z1371,(R (R Z5312 u84 84) u124 124),Z1371,Z1371⟩,⟨Z2340,(R Z5991 u98 98),Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R Z6695 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4838,(R Z7649 u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1655 u94 94),(R Z5581 u48 48),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6120,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3557,(R (R Z6841 u98 98) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z727 15),Z5104,(R Z7745 u98 98),(R u15 Z727 15)⟩,⟨Z1927,Z5726,Z1927,Z1927⟩,⟨(R u127 Z2834 127),(R Z6412 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R (R Z6992 u70 70) u98 98),Z3765,Z3765⟩⟩,⟨⟨Z1129,(R (R Z5220 u84 84) u124 124),(R Z7826 u104 104),Z1129⟩,⟨(R Z2130 u106 106),(R Z5834 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6567 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4225 u84 84) u106 106),Z7112,(R (R Z4225 u84 84) u106 106),(R (R Z4225 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4468,(R Z7143 u118 118),(R u65 Z28 65)⟩,⟨Z1256,(R Z5249 u84 84),Z1256,Z1256⟩,⟨Z2152,(R Z5855 u124 124),Z2152,Z2152⟩,⟨(R u127 Z3151 127),Z6616,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z357,Z4754,Z7569,Z357⟩,⟨(R u76 Z1426 76),(R Z5491 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2377,(R Z6024 u118 118),Z2377,Z2377⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z608 76),(R Z4876 u106 106),Z7684,(R u76 Z608 76)⟩,⟨Z1817,(R (R Z5636 u106 106) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,Z6873,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),Z5135,(R Z7765 u98 98),(R u79 Z752 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z5749 u48 48),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2912,Z6476,Z2912,Z2912⟩,⟨Z3848,(R (R Z7014 u70 70) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4536,(R Z7165 u118 118),(R u1 Z92 1)⟩,⟨Z1291,(R Z5279 u84 84),Z1291,Z1291⟩,⟨Z2223,(R (R Z5871 u48 48) u124 124),Z2223,Z2223⟩,⟨Z3199,(R (R Z6647 u104 104) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4777 u84 84) u106 106),(R Z7594 u98 98),(R u65 Z434 65)⟩,⟨Z1506,(R Z5530 u124 124),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6060 u70 70) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,(R Z6784 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),(R Z4894 u48 48),(R Z7707 u94 94),(R u79 Z646 79)⟩,⟨(R u36 Z1834 36),Z5674,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6264,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3675,(R Z6900 u70 70),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z794 79),(R Z5165 u106 106),Z7786,(R u79 Z794 79)⟩,⟨(R Z2024 u104 104),Z5802,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6519 u94 94),Z2965,Z2965⟩,⟨Z3879,(R (R Z7032 u70 70) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z194,(R Z4624 u106 106),(R (R Z7381 u104 104) u118 118),Z194⟩,⟨(R u82 Z1328 82),(R (R Z5299 u48 48) u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2295,(R Z5947 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6672,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4820,(R (R Z7633 u94 94) u98 98),(R Z485 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5563,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6091 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3512,Z6824,Z3512,Z3512⟩⟩,⟨⟨Z694,(R (R Z5066 u84 84) u106 106),(R Z7733 u98 98),Z694⟩,⟨Z1900,(R Z5704 u48 48),Z1900,Z1900⟩,⟨(R Z2777 u22 22),(R Z6314 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3719,(R Z6974 u70 70),Z3719,Z3719⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5183 u48 48),(R Z7810 u118 118),(R (R Z967 u81 81) u84 84)⟩,⟨Z2083,(R Z5820 u106 106),Z2083,Z2083⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6548 u98 98),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z4136,Z7099,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R Z273 u22 22),(R Z4680 u48 48),(R (R Z7449 u85 85) u98 98),(R Z273 u22 22)⟩,⟨Z1390,(R Z5429 u124 124),Z1390,Z1390⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z6704 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4850,Z7655,(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5585,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6130 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3563,(R (R Z6846 u98 98) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z732 15),(R Z5111 u48 48),(R (R Z7749 u98 98) u104 104),(R u15 Z732 15)⟩,⟨Z1931,Z5731,Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6428,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3810,(R (R Z6996 u70 70) u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5226 u84 84),(R (R Z7832 u104 104) u118 118),(R u88 Z1161 88)⟩,⟨Z2135,(R Z5838 u106 106),Z2135,Z2135⟩,⟨Z3073,(R Z6575 u104 104),Z3073,Z3073⟩,⟨(R Z4343 u106 106),(R Z7119 u94 94),(R Z4343 u106 106),(R Z4343 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31632 ok31632)
