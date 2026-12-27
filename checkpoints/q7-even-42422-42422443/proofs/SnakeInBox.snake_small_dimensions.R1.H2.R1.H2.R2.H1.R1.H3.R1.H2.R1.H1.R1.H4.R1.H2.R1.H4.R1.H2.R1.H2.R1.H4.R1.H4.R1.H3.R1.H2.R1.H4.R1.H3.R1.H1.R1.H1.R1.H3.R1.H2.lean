import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s25512 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 89619861667856) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 7600977378459460927516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 8707745998485074772004) (lf 113813078204559) (lf 113813078204559)) (lf 2007283)) (node (node (lf 5033517067) (lf 927837191689322542) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 8855337970971087274030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605901) (lf 134152364916786) (lf 68725718605901) (lf 68725718605901)) (lf 139105067245805)) (node (node (lf 720655664502898824) (lf 1080969471201902627) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581241) (lf 8265042170506912530496) (lf 1581241) (lf 1581241)) (node (lf 15906709733) (lf 9003074065242245660740) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 121506840682637) (lf 7084360451406527102992) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899512329) (lf 111059801817096) (lf 4899512329) (lf 4899512329)) (lf 139104127639757) (lf 3277139))) (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 963869282075574312) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832787653) (lf 9003056033251550101540) (lf 14832787653) (lf 14832787653)) (lf 2023655)) (node (node (lf 9887797105876965343236) (lf 963877534721294388) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187621) (lf 8265042163909842763828) (lf 3557187621) (lf 3557187621)) (node (lf 139103053766813) (lf 107764488110136) (lf 139103053766813) (lf 139103053766813)) (lf 1720445434587955310)) (node (node (lf 151734483828740) (lf 927853686511222860) (lf 151734483828740) (lf 151734483828740)) (node (lf 175930450911288) (lf 8855401031261475225664) (lf 175930450911288) (lf 175930450911288)) (node (lf 16577798375) (lf 129756465823826) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 108861046964236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960495) (lf 3514795))) (node (node (node (lf 13221568645) (lf 918841536836894748) (lf 13221568645) (lf 13221568645)) (node (lf 1351821) (lf 1080969471201902632) (lf 1351821) (lf 1351821)) (node (lf 7986667543) (lf 134151559610406) (lf 7986667543) (lf 7986667543)) (lf 1153056760913526968)) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 134152566751396) (lf 9298167918430513791028) (lf 134152566751396) (lf 134152566751396)) (node (lf 140752589652128) (lf 1622086) (lf 140752589652128) (lf 140752589652128)) (lf 17249050849)) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 9298122893429356281928) (lf 1613893) (lf 1613893)) (lf 16175145191) (lf 3506487)) (node (node (lf 1581217) (lf 1008892084880736284) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 120955675049996) (lf 51132458688581) (lf 51132458688581)) (lf 13577380161132323242088) (lf 3457393))) (node (node (node (lf 13355901063) (lf 109962102112296) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 1135024762163740712) (lf 16040452239) (lf 16040452239)) (node (lf 121510733439131) (lf 127554758180906) (lf 121510733439131) (lf 121510733439131)) (lf 16846315739)) (node (node (lf 11745222791) (lf 900827140743299136) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685277846) (lf 9298167919530025418806) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892515) (lf 129757136912476) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 6107389979) (lf 6641530507245635469328) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 90169080578056) (lf 113812943986823) (lf 113812943986823)) (lf 16040943787) (lf 3260741)) (node (node (lf 10773348921001831055364) (lf 7084387479601361141788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793800333) (lf 7305712384087305895972) (lf 121509793800333) (lf 121509793800333)) (lf 7852679219) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 819744752043212816) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 8855355975473992138780) (lf 31338833174537) (lf 31338833174537)) (node (lf 130855776895118) (lf 8707755005684329529380) (lf 130855776895118) (lf 130855776895118)) (lf 16980549861)) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 9297978767246163886132) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555702301) (lf 115460666966066) (lf 53332555702301) (lf 53332555702301)) (lf 139104664527069)) (node (node (lf 417811) (lf 1135012670153392192) (lf 417811) (lf 417811)) (node (lf 67623924883483) (lf 7896125303430559924288) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443613413) (lf 127556637229126) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 990879889489084556) (lf 8855247882485865283600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (lf 16175177957) (lf 3277145))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 864791188308672552) (lf 12550791339) (lf 12550791339)) (node (lf 134155184259268) (lf 93469628776486) (lf 134155184259268) (lf 134155184259268)) (lf 16577880247)) (node (node (lf 10537246859) (lf 1008913530995081268) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864357) (lf 7896125296833490157620) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218701) (lf 120958627840056) (lf 139103322218701) (lf 139103322218701)) (lf 2056439)) (node (node (lf 151736094523396) (lf 981896874993221699) (lf 151736094523396) (lf 151736094523396)) (node (lf 12953526433) (lf 9298140903429819285568) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 134155183489116) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 1318945) (lf 9298059812248247402512) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 127552744914956) (lf 113813212455051) (lf 113813212455051)) (lf 16175194343) (lf 3342691))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 981894675969933352) (lf 1433647) (lf 1433647)) (node (lf 135254360244374) (lf 120957419880486) (lf 135254360244374) (lf 135254360244374)) (lf 140753864818872)) (node (node (lf 5301739535) (lf 878307492936286266) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 7600923349557583544374) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 1654858) (lf 942181) (lf 942181)) (lf 2105537)) (node (node (lf 10738647176) (lf 1135024766928781398) (lf 10738647176) (lf 10738647176)) (node (lf 11953940559313576148996) (lf 8855446071655795523656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175145161) (lf 3522875)) (node (node (lf 1335331) (lf 7527055294175667142684) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 8707854071681992327180) (lf 51132458688525) (lf 51132458688525)) (lf 1657395039200706664) (lf 3178869))) (node (node (node (lf 22541129293829) (lf 123156241842216) (lf 22541129293829) (lf 22541129293829)) (node (lf 1974447) (lf 1080987063388209192) (lf 1974447) (lf 1974447)) (node (lf 138003407855819) (lf 7748542331546732412970) (lf 138003407855819) (lf 138003407855819)) (lf 16846119099)) (node (node (lf 1187857) (lf 918841539252813888) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 7896071256936496496698) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 108864805060676) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 14698127515) (lf 8264843985735028801552) (lf 14698127515) (lf 14698127515)) (node (lf 7896134315035445444742) (lf 93467615510536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9224444023324234301610) (lf 3424585)) (node (node (lf 1026919682161262724) (lf 7600923335263932383260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 101166076067876) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662547) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 9298167905236374257692) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512451469747699730) (lf 115459727441956) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16443547829)) (node (node (lf 13624369291) (lf 819754099167117364) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 7527136372163099492404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709890977997) (lf 8707809056576439468082) (lf 123709890977997) (lf 123709890977997)) (lf 1153060609606910172)) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 9298077853035035983936) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547813) (lf 9003074066341757288518) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 270351) (lf 9297978747454954586128) (lf 270351) (lf 270351)) (node (lf 127556839325892) (lf 7305649320498383061004) (lf 127556839325892) (lf 127556839325892)) (lf 139104127590605) (lf 3490139))) (node (node (node (lf 106501) (lf 819744752848519196) (lf 106501) (lf 106501)) (node (lf 15772115115) (lf 900822184887795752) (lf 15772115115) (lf 15772115115)) (node (lf 134155184259268) (lf 101166210285606) (lf 134155184259268) (lf 134155184259268)) (lf 16577896681)) (node (node (lf 10537279629) (lf 837769597188259894) (lf 10537279629) (lf 10537279629)) (node (lf 101716973740197) (lf 9298077846437966217268) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832738461) (lf 108864805060676) (lf 14832738461) (lf 14832738461)) (lf 8658067569)) (node (node (lf 1237139) (lf 1080976073842098252) (lf 1237139) (lf 1237139)) (node (lf 565315) (lf 8043699260418551283784) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 9003074072938827055186) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522863)) (node (node (lf 4362346513) (lf 9298239956233342550032) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 8117450174931155845132) (lf 129207314800843) (lf 129207314800843)) (lf 16040943791) (lf 3178861))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 1360147563759878182) (lf 927853678659469352) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 23086235720) (lf 97867943788586) (lf 23086235720) (lf 23086235720)) (lf 8389615707)) (node (node (lf 5301723143) (lf 927843788759089210) (lf 5301723143) (lf 5301723143)) (node (lf 11437512781245968597014) (lf 8855301946572114755638) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892581) (lf 134153975529546) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 12349341832) (lf 1135026963804553306) (lf 12349341832) (lf 12349341832)) (node (lf 13490495621) (lf 8265123241897275113548) (lf 13490495621) (lf 13490495621)) (lf 7315742795) (lf 3440961)) (node (node (lf 417827) (lf 7527082315773431414812) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 7305658340891777351716) (lf 59928551661581) (lf 59928551661581)) (lf 16175177961) (lf 3252619))) (node (node (node (lf 9731907719) (lf 138549404860456) (lf 9731907719) (lf 9731907719)) (node (lf 1974417) (lf 7527082325669036064814) (lf 1974417) (lf 1974417)) (node (lf 990912328639266970) (lf 101167015591986) (lf 990912328639266970) (lf 990912328639266970)) (lf 70926889558125)) (node (node (lf 1224996691971784716) (lf 981890277923356707) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416639157) (lf 9298023806540972556346) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 8707773037675025088580) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 14698111115) (lf 900799095143464976) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 1114120) (lf 1646665) (lf 1646665)) (lf 68727060930637) (lf 3342667)) (node (node (lf 30239321546759) (lf 8855301932278463594524) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695823) (lf 111061680865316) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 89619861889040)))) (node (node (node (node (lf 1597575) (lf 963859940119330832) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 864790088797028392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 134151425392676) (lf 14430134419) (lf 14430134419)) (lf 7986896951)) (node (node (lf 15944059559947) (lf 900818892459933748) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 8265006135112823734324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 1507384) (lf 16980353243) (lf 16980353243)) (lf 1056879)) (node (node (lf 14161436819) (lf 1080973869248479267) (lf 14161436819) (lf 14161436819)) (node (lf 137451504287898) (lf 8855365002464456196160) (lf 137451504287898) (lf 137451504287898)) (node (lf 7047274535) (lf 134153975529546) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 1288047087359016974) (lf 7600923328666862616592) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127556839325832) (lf 93467883945996) (lf 127556839325832) (lf 127556839325832)) (lf 9298240007368016167116) (lf 3408225))) (node (node (node (lf 565253) (lf 900809546141335580) (lf 565253) (lf 565253)) (node (lf 1400973) (lf 927847081589604392) (lf 1400973) (lf 1400973)) (node (lf 7986667603) (lf 1359910) (lf 7986667603) (lf 7986667603)) (lf 17248985273)) (node (node (lf 112710479093893) (lf 927841589735833654) (lf 112710479093893) (lf 112710479093893)) (node (lf 101167217918116) (lf 8265123228703135580212) (lf 101167217918116) (lf 101167217918116)) (node (lf 1843297) (lf 120959433146436) (lf 1843297) (lf 1843297)) (lf 8657969217)) (node (node (lf 12282159251) (lf 1008919577168183374) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 8043708267617806041160) (lf 1614019) (lf 1614019)) (lf 62129453998121) (lf 3424565)) (node (node (lf 10805813393) (lf 918820090991149084) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 8117477196528920117260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855513644349823500462) (lf 3342701))) (node (node (node (lf 13355786375) (lf 100066497314856) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 1135019264605519912) (lf 11745452175) (lf 11745452175)) (node (lf 12765696388745191374874) (lf 107763548586026) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16980599027)) (node (node (lf 11745239183) (lf 1008913531397734458) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 7600977392753112088630) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 1933420) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 9298167937122211463254) (lf 47834058006599) (lf 47834058006599)) (lf 16846266603) (lf 3547567)) (node (node (lf 1466531) (lf 8855247889082935050268) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 93469494558756) (lf 112713566560397) (lf 112713566560397)) (lf 1990771) (lf 3375485))) (node (node (node (lf 13490069641) (lf 864786796906020910) (lf 13490069641) (lf 13490069641)) (node (lf 30240126951443) (lf 7600923345159537033262) (lf 30240126951443) (lf 30240126951443)) (node (lf 1810525) (lf 1458226) (lf 1810525) (lf 1810525)) (lf 14020102025499227619420)) (node (node (lf 9731956877) (lf 1008911876090232867) (lf 9731956877) (lf 9731956877)) (node (lf 1515703) (lf 9298167921729048674362) (lf 1515703) (lf 1515703)) (node (lf 7315693605) (lf 129755526299716) (lf 7315693605) (lf 7315693605)) (lf 3490065)) (node (node (lf 51129237069837) (lf 1008885487810969616) (lf 51129237069837) (lf 51129237069837)) (node (lf 7047028807) (lf 107761266884616) (lf 7047028807) (lf 7047028807)) (lf 13429788191944845590604) (lf 3457359)) (node (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1504245711217672206) (lf 129753378816036) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1675407238955417652) (lf 123158389325859))))) (node (node (node (node (node (lf 155655) (lf 107212047712272) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 7896125283639350624284) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 9002893903664964468772) (lf 131405532684431) (lf 131405532684431)) (lf 16443662517)) (node (node (lf 9597722763) (lf 963865988708352046) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 9298059828740921819182) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398229021) (lf 9002893911361545863218) (lf 51133398229021) (lf 51133398229021)) (lf 139105067180253)) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8855337980866691924032) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 7748542346939895201862) (lf 16443580645) (lf 16443580645)) (lf 3326229)) (node (node (lf 87971467575436) (lf 7527082309176361648144) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259970569) (lf 8707773004689676255240) (lf 57729259970569) (lf 57729259970569)) (lf 16980484331) (lf 3293523))) (node (node (node (lf 1597587) (lf 1008913528579162128) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318601250) (lf 1008905279020367912) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443482323) (lf 9003074047650059616292) (lf 16443482323) (lf 16443482323)) (lf 2023639)) (node (node (lf 9887797112474035109892) (lf 1008905279020367907) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 8855337974269622157364) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305037) (lf 108863999754296) (lf 15101305037) (lf 15101305037)) (lf 2105595)) (node (node (lf 151736094523410) (lf 963882481382768716) (lf 151736094523410) (lf 151736094523410)) (node (lf 1441222253865271328) (lf 9298122889031309770816) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 15638257863) (lf 134154512400466) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 1269903) (lf 9298023783451228373008) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 111060070252556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7449927727) (lf 3539297))) (node (node (node (lf 13221601413) (lf 963859940924637212) (lf 13221601413) (lf 13221601413)) (node (lf 1941669) (lf 1135012667535654952) (lf 1941669) (lf 1941669)) (node (lf 135254360342726) (lf 107763280150566) (lf 135254360342726) (lf 135254360342726)) (lf 140753999134904)) (node (node (lf 1140973579) (lf 1080963977066709046) (lf 1140973579) (lf 1140973579)) (node (lf 134152768102564) (lf 9298239976024551850036) (lf 134152768102564) (lf 134152768102564)) (node (lf 140752589652128) (lf 115462009143366) (lf 140752589652128) (lf 140752589652128)) (lf 17249050817)) (node (node (lf 12416376969) (lf 1008923977362178134) (lf 12416376969) (lf 12416376969)) (node (lf 11953940561512800755778) (lf 8265123239698251857992) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 15638257865) (lf 3522871)) (node (node (lf 1843361) (lf 1080949679992406044) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 129751768203276) (lf 59928551710789) (lf 59928551710789)) (lf 1657386792662171752) (lf 3482023))) (node (node (node (lf 13356032135) (lf 112161125400616) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 1008926169741606952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139083) (lf 129753781469226) (lf 138003542139083) (lf 138003542139083)) (lf 16846315707)) (node (node (lf 13892706439) (lf 918839882200645667) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685179542) (lf 7379562422871689527354) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990891) (lf 134155183489116) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 10537361555) (lf 7084252365015470014480) (lf 10537361555) (lf 10537361555)) (node (lf 127008023060679) (lf 90169080578056) (lf 127008023060679) (lf 127008023060679)) (lf 16846250187) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 7527109337371195686940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 97867541135396) (lf 130305886822541) (lf 130305886822541)) (lf 7718199347) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 9298077833243826683932) (lf 57728185999399) (lf 57728185999399)) (node (lf 130855776862350) (lf 9002902910864219226148) (lf 130855776862350) (lf 130855776862350)) (lf 2072821)) (node (node (lf 11476787339) (lf 1008913530592428078) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 7084387492795500675124) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 127555295051826) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228)) (node (node (lf 679955) (lf 1135014321366990912) (lf 679955) (lf 679955)) (node (lf 1414197357163462682) (lf 8043699256020504772672) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15906676933) (lf 129755660517446) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 120956816408716) (lf 9297969740255699828752) (lf 120956816408716) (lf 120956816408716)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091597) (lf 3359067))) (node (node (node (lf 73733) (lf 89620666974236) (lf 73733) (lf 73733)) (node (lf 11745452171) (lf 900819985864507432) (lf 11745452171) (lf 11745452171)) (node (lf 14765670596) (lf 8560054953404329705510) (lf 14765670596) (lf 14765670596)) (lf 16577781975)) (node (node (lf 112710479093899) (lf 1080962877555081268) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852204085) (lf 8043699249423435006004) (lf 7852204085) (lf 7852204085)) (node (lf 123709890863261) (lf 127555697705016) (lf 123709890863261) (lf 123709890863261)) (lf 2056431)) (node (node (lf 1237015) (lf 981896882039767116) (lf 1237015) (lf 1237015)) (node (lf 17248559289) (lf 8855446067257749012544) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 129757942218856) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 2214830097) (lf 8043699229632225706000) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 134149814779916) (lf 129207314784459) (lf 129207314784459)) (lf 16175194319) (lf 3539303))) (node (node (node (lf 1543577607) (lf 1008913529384468508) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 1008916274136809512) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108003719927611542) (lf 127554489745446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056315)) (node (node (lf 3154239499) (lf 900822190994817082) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258023) (lf 7896071254737473241142) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 115462277578826) (lf 876647) (lf 876647)) (lf 17248952545)) (node (node (lf 12349341846) (lf 1008926174237950042) (lf 12349341846) (lf 12349341846)) (node (lf 11953940561512599404548) (lf 9298167929425630068808) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080992019110461640) (lf 3350935)) (node (node (lf 303139) (lf 6715425576528734748700) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 9003074034455920082956) (lf 59928551710733) (lf 59928551710733)) (lf 132507192107241) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 123158389325864) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174669969) (lf 1135030259721961512) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 127554758180906) (lf 120410684874907) (lf 120410684874907)) (lf 9298289549712696230074)) (node (node (lf 10035172900632860393480) (lf 927847087293972544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 8043645209526441345082) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 8707755023276515573828) (lf 1990819) (lf 1990819)) (lf 3260685)) (node (node (lf 12550627475) (lf 9297861653864642740240) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 93467615510536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 3162443)) (node (node (lf 1368103) (lf 7896071240443822080028) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 101166076067876) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443662515) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 918823943845543952) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 810743593928343592) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668770955282) (lf 120957285662756) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2007221)) (node (node (lf 13624500363) (lf 837768497676632116) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 7600923348458071916596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103322218715) (lf 9003056040948131495986) (lf 139103322218715) (lf 139103322218715)) (lf 1139548161054703836)) (node (node (lf 14161207443) (lf 981894683016511560) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 7896134310629814681664) (lf 138001260109979) (lf 138001260109979)) (node (lf 15369543845) (lf 115462277578826) (lf 15369543845) (lf 15369543845)) (lf 3473695)) (node (node (lf 221207) (lf 7084387473004291375120) (lf 221207) (lf 221207)) (node (lf 110514207752328) (lf 90169349013516) (lf 110514207752328) (lf 110514207752328)) (lf 16980484325) (lf 3539291))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 1080966172666970152) (lf 129205167055019) (lf 129205167055019)) (node (lf 16376365252) (lf 101166210285606) (lf 16376365252) (lf 16376365252)) (lf 16577896633)) (node (node (lf 112710479126669) (lf 864791194952532022) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 8265069185507607035956) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353181) (lf 111063828348996) (lf 16980353181) (lf 16980353181)) (lf 8658067553)) (node (node (lf 1237127) (lf 1135019267223158860) (lf 1237127) (lf 1237127)) (node (lf 581699) (lf 8265060189303468556360) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 9003074085033454960744) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 6509830161) (lf 810733698323644444) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 8707745985290935238668) (lf 120410416439435) (lf 120410416439435)) (lf 16040911055) (lf 3244397))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 1360147563759878158) (lf 981896874993221672) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1794139) (lf 97867943788586) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 5301985295) (lf 963877535123947578) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 7527172402059630149686) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 1720402) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 1269787) (lf 1080987066810892384) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 8855419052257054507084) (lf 15369609413) (lf 15369609413)) (lf 7315742763) (lf 3473729)) (node (node (lf 1351843) (lf 7600869292068403839004) (lf 1351843) (lf 1351843)) (node (lf 59929625468941) (lf 91270471270436) (lf 59929625468941) (lf 59929625468941)) (lf 17248952557) (lf 3449251))) (node (node (node (lf 13490004103) (lf 810743601377476654) (lf 13490004103) (lf 13490004103)) (node (lf 131954281660560) (lf 8264952088618760306734) (lf 131954281660560) (lf 131954281660560)) (node (lf 1126020867820241050) (lf 107764085456946) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 68727329366109)) (node (node (lf 1224996691971784712) (lf 981890282822516800) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416639157) (lf 8855337977568157040698) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 9002920942854914785348) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 14698373275) (lf 918813493921382416) (lf 14698373275) (lf 14698373275)) (node (lf 4899528773) (lf 129751499767816) (lf 4899528773) (lf 4899528773)) (lf 13429788193594314408036) (lf 3359055)) (node (node (lf 56628540153895) (lf 9298023790048298139676) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028197556295) (lf 1343524) (lf 61028197556295) (lf 61028197556295)) (lf 16846315699) (lf 89620667195420)))) (node (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378424328) (lf 900818886352863272) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16309248211) (lf 8707809048879858073636) (lf 16309248211) (lf 16309248211)) (lf 7986798647)) (node (node (lf 15944059559941) (lf 918833290969448500) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 8855301945472603127860) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 115461069619256) (lf 14832853149) (lf 14832853149)) (lf 1007735)) (node (node (lf 945853788618670227) (lf 1080973869248479299) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 137451504222362) (lf 9298086860234290741312) (lf 137451504222362) (lf 137451504222362)) (node (lf 6912794663) (lf 8707809069770579001418) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 1319067) (lf 7896071233846752313360) (lf 1319067) (lf 1319067)) (node (lf 127556839309448) (lf 97865930522636) (lf 127556839309448) (lf 127556839309448)) (lf 1957999) (lf 3440993))) (node (node (node (lf 4630814725) (lf 900827138327379996) (lf 4630814725) (lf 4630814725)) (node (lf 1941675) (lf 963875879145439272) (lf 1941675) (lf 1941675)) (node (lf 5839151127) (lf 120957419880486) (lf 5839151127) (lf 5839151127)) (lf 16443580601)) (node (node (lf 13758472325) (lf 963877534855512118) (lf 13758472325) (lf 13758472325)) (node (lf 1098979476296319140) (lf 8855419039062914973748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1585337444088905760) (lf 129755526299716) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 8657838145)) (node (node (lf 14429642899) (lf 1008919579315667022) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 8855365006862502707272) (lf 1630403) (lf 1630403)) (lf 13282160193960349040712) (lf 3359031)) (node (node (lf 12953329821) (lf 927827290380107804) (lf 12953329821) (lf 12953329821)) (node (lf 8634058123378647646346) (lf 8707773006888699510796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1974385) (lf 3285391))) (node (node (node (lf 11208351879) (lf 102265520603176) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 1008919572671741992) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388745191309338) (lf 111062083518506) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16980599019)) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 8043699250522946633782) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1998964) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 6107144219) (lf 1135039058432458864) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 9298167939321234718810) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726091) (lf 3178821)) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 8560054952304818077732) (lf 130306960629963) (lf 130306960629963)) (lf 7986913395) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 878307492130979886) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225610018867) (lf 8265006131814288850990) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555817037) (lf 120958225186866) (lf 53332555817037) (lf 53332555817037)) (lf 14020102025499227553884)) (node (node (lf 9731956873) (lf 1008911880586788928) (lf 9731956873) (lf 9731956873)) (node (lf 12953526453) (lf 7527172407557188288576) (lf 12953526453) (lf 12953526453)) (node (lf 7852564549) (lf 134153572876356) (lf 7852564549) (lf 7852564549)) (lf 3522833)) (node (node (lf 6241361933) (lf 1080943082922639376) (lf 6241361933) (lf 6241361933)) (node (lf 4899528713) (lf 8707745983091911983112) (lf 4899528713) (lf 4899528713)) (lf 13429788193594314358860) (lf 3490127)) (node (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1504262753983479822) (lf 134151425392676) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1675403390463279156) (lf 123156241842243))))) (node (node (node (node (node (lf 155659) (lf 783715955024183312) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 8043699236229295472668) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855776895174) (lf 108862657576996) (lf 130855776895174) (lf 130855776895174)) (lf 16980549875)) (node (node (lf 10403029131) (lf 963877534318641198) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 8043699246124900122670) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 9002902918560800620594) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719085)) (node (node (lf 188435) (lf 1080969471201927232) (lf 188435) (lf 188435)) (node (lf 32439015923739) (lf 9298059838636526469184) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241477) (lf 8707773038774536716358) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 990879889489084556) (lf 8043591143241168617488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047028745) (lf 115457848393736) (lf 7047028745) (lf 7047028745)) (lf 15906726093) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 1080962874132037672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443400389) (lf 93469628776486) (lf 16443400389) (lf 16443400389)) (lf 2023607)) (node (node (lf 9731940491) (lf 1008905283517022260) (lf 9731940491) (lf 9731940491)) (node (lf 7852171315) (lf 9298059832039456702516) (lf 7852171315) (lf 7852171315)) (node (lf 16980386013) (lf 111063023042616) (lf 16980386013) (lf 16980386013)) (lf 2105591)) (node (node (lf 151736094441476) (lf 963882483530252364) (lf 151736094441476) (lf 151736094441476)) (node (lf 175930450911264) (lf 8265123235300205346880) (lf 175930450911264) (lf 175930450911264)) (node (lf 15638257831) (lf 127558113624156) (lf 15638257831) (lf 15638257831)) (lf 3424553)) (node (node (lf 1237135) (lf 8043681215233716191248) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 1146892) (lf 120410416455883) (lf 120410416455883)) (lf 7449731119) (lf 3162467))) (node (node (node (lf 13221798021) (lf 963877533110681628) (lf 13221798021) (lf 13221798021)) (node (lf 1941645) (lf 918844280247222312) (lf 1941645) (lf 1941645)) (node (lf 118211594469526) (lf 108862791794726) (lf 118211594469526) (lf 118211594469526)) (lf 135256306679992)) (node (node (lf 1140973575) (lf 1135007172595253302) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 17181712544) (lf 129755660517446) (lf 17181712544) (lf 17181712544)) (lf 2105585)) (node (node (lf 12416458889) (lf 1080981571400237142) (lf 12416458889) (lf 12416458889)) (node (lf 11953832472922519257092) (lf 8855419050058031251528) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16175145189) (lf 3359035)) (node (node (lf 15100813457) (lf 1134992876326158364) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 134149814779916) (lf 42336231399437) (lf 42336231399437)) (lf 1657395039200723052) (lf 3506545))) (node (node (node (lf 1122313) (lf 113260637044776) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 1080983764853276712) (lf 1581231) (lf 1581231)) (node (lf 121510733373595) (lf 134151828045866) (lf 121510733373595) (lf 121510733373595)) (lf 16846250203)) (node (node (lf 13892968591) (lf 918839888039215168) (lf 13892968591) (lf 13892968591)) (node (lf 1107986125593821334) (lf 7527136375461634375738) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925315) (lf 129757942218856) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 10537361547) (lf 7379400270195359711248) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 91268592222216) (lf 127008023109831) (lf 127008023109831)) (lf 16846250155) (lf 3342661)) (node (node (lf 10773348927598900822020) (lf 7379562406379015110684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472097464516) (lf 7748434241857140441124) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 8265123215508996046876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071970524325265550) (lf 111061680865316) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549813)) (node (node (lf 13624270987) (lf 1080959579020197934) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 8264979113515059462196) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718491165) (lf 129754318340146) (lf 68725718491165) (lf 68725718491165)) (lf 1153060609606975724)) (node (node (lf 5570224147) (lf 918844286085726280) (lf 5570224147) (lf 5570224147)) (node (lf 1414197357163397146) (lf 8265060184905422045248) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 15906676901) (lf 134153707094086) (lf 15906676901) (lf 15906676901)) (lf 3522845)) (node (node (lf 120957017759884) (lf 7084369458605781860368) (lf 120957017759884) (lf 120957017759884)) (node (lf 128106595147913) (lf 134149546344456) (lf 128106595147913) (lf 128106595147913)) (lf 16980517101) (lf 3391835))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1135007169977434152) (lf 15772016811) (lf 15772016811)) (node (lf 16376365266) (lf 97867675353126) (lf 16376365266) (lf 16376365266)) (lf 16577781943)) (node (node (lf 13758472331) (lf 1080971125033140276) (lf 13758472331) (lf 13758472331)) (node (lf 7852171301) (lf 8265060178308352278580) (lf 7852171301) (lf 7852171301)) (node (lf 139103322218653) (lf 129754720993336) (lf 139103322218653) (lf 139103322218653)) (lf 2023663)) (node (node (lf 3691175955) (lf 1008918477656555596) (lf 3691175955) (lf 3691175955)) (node (lf 140750441873568) (lf 9298167925027583557696) (lf 140750441873568) (lf 140750441873568)) (node (lf 16577781927) (lf 134155988795496) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 4362346525) (lf 9298086833846011674640) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 7453367388276404027404) (lf 120410282221707) (lf 120410282221707)) (lf 16175194287) (lf 3211625))) (node (node (node (lf 2617319431) (lf 1080953531236483100) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1080973869248479272) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272585) (lf 129753513033766) (lf 6510272585) (lf 6510272585)) (lf 8389615731)) (node (node (lf 5301723147) (lf 918836589504331834) (lf 5301723147) (lf 5301723147)) (node (lf 11437233557518980268054) (lf 8043645207327418089526) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 942187) (lf 120959835799626) (lf 942187) (lf 942187)) (lf 17248821441)) (node (node (lf 12349259912) (lf 1008926176385433690) (lf 12349259912) (lf 12349259912)) (node (lf 13758963909) (lf 9298239987019668127816) (lf 13758963909) (lf 13758963909)) (lf 1925227) (lf 3375425)) (node (node (lf 319523) (lf 7084360458003596869660) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 6272640672762163413028) (lf 59929625468997) (lf 59929625468997)) (lf 16175194349) (lf 3309941))) (node (node (node (lf 9740205152082650513412) (lf 131952334995496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581201) (lf 1135039055815114792) (lf 1581201) (lf 1581201)) (node (lf 138003407855771) (lf 134151828045866) (lf 138003407855771) (lf 138003407855771)) (lf 2072701)) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 8265006138411358617658) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 111063828348996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453)) (node (node (lf 14698111123) (lf 810727101253877776) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 97865662087176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930667) (lf 3244363)) (node (node (lf 30239724216359) (lf 8043645193033766928412) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 107763145932836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 900815587817930792) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 127554355527716) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 7453250302387237781643) (lf 864790095440904244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 7896071253637961613364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709890977949) (lf 107764488110136) (lf 123709890977949) (lf 123709890977949)) (lf 1153060609204256988)) (node (node (lf 12013756563) (lf 1008916278633300040) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 8043708263219759530048) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 120959835799626) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 221199) (lf 7379562399781945344016) (lf 221199) (lf 221199)) (node (lf 1044945627757707400) (lf 91268860657676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906676941) (lf 3318163))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 900825483422728232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 107763280150566) (lf 1761367) (lf 1761367)) (lf 16577798329)) (node (node (lf 13758505101) (lf 918834390481076278) (lf 13758505101) (lf 13758505101)) (node (lf 134702322573477) (lf 9298086853637220974644) (lf 134702322573477) (lf 134702322573477)) (node (lf 139103053652125) (lf 1605700) (lf 139103053652125) (lf 139103053652125)) (lf 8658067521)) (node (node (lf 1499287) (lf 1135019269370642508) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 8855355999663247949896) (lf 614467) (lf 614467)) (lf 62129454243881) (lf 3309875)) (node (node (lf 6510092321) (lf 864776894657396764) (lf 6510092321) (lf 6510092321)) (node (lf 129207314768011) (lf 9002893890470824935436) (lf 129207314768011) (lf 129207314768011)) (lf 16040911023) (lf 3260781))) (node (node (node (lf 10134560903) (lf 95668450738216) (lf 10134560903) (lf 10134560903)) (node (lf 1360147563759845390) (lf 1008918473160097832) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12765696388745191374922) (lf 101166478721066) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 8255332411)) (node (node (lf 9731956875) (lf 981886984287633466) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 8855337975369133785142) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 1802332) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1946378259) (lf 1080987068958376032) (lf 1946378259) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 9298140910026889052236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7181262891) (lf 3506497)) (node (node (lf 1368227) (lf 8043591149838238384156) (lf 1368227) (lf 1368227)) (node (lf 121509793849541) (lf 7748380198661611896868) (lf 121509793849541) (lf 121509793849541)) (lf 17248952553) (lf 3187075))) (node (node (node (lf 9731907717) (lf 819750800632234030) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 1126020867820175514) (lf 108863597101106) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 114852675792889672658419804)) (node (node (lf 1224996691971768328) (lf 981890277923381312) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953526455) (lf 9298059835337991585850) (lf 12953526455) (lf 12953526455)) (node (lf 7852630117) (lf 120959433146436) (lf 7852630117) (lf 7852630117)) (lf 3440913)) (node (node (lf 8043618171440365453450) (lf 927820693310341136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 134149546344456) (lf 57729259987013) (lf 57729259987013)) (lf 13429734148749317144652) (lf 3408207)) (node (node (lf 56628540203047) (lf 7527172387765978988572) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 120957285662756) (lf 43435743043599) (lf 43435743043599)) (lf 16309182643) (lf 10939293736)))) (node (node (node (node (lf 1335435) (lf 981874338628845584) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 918833285130780712) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 9002956954059747770404) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 42333143965709) (lf 918841538447507508) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 9298023803242437673012) (lf 31339638579237) (lf 31339638579237)) (node (lf 139103053766861) (lf 127555697705016) (lf 139103053766861) (lf 139103053766861)) (lf 1007727)) (node (node (lf 3557007379) (lf 1135017068199903304) (lf 3557007379) (lf 3557007379)) (node (lf 1126002723126591642) (lf 8043744292016778559552) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118569510) (lf 8707854105766852788298) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3227941)) (node (node (lf 1319063) (lf 8043645186436697161744) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 97865930522636) (lf 1663051) (lf 1663051)) (lf 7584211023) (lf 3473761))) (node (node (node (lf 9463472261) (lf 918823944650850332) (lf 9463472261) (lf 9463472261)) (node (lf 11476967565) (lf 981890277923356712) (lf 11476967565) (lf 11476967565)) (node (lf 7986667591) (lf 127554489745446) (lf 7986667591) (lf 7986667591)) (lf 17248886969)) (node (node (lf 13758603405) (lf 981884785264377910) (lf 13758603405) (lf 13758603405)) (node (lf 134152768102578) (lf 9298140896832749518900) (lf 134152768102578) (lf 134152768102578)) (node (lf 17181712604) (lf 134153572876356) (lf 17181712604) (lf 17181712604)) (lf 2105597)) (node (node (lf 12282159239) (lf 1080977171206242382) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 9298086864632337252424) (lf 1663171) (lf 1663171)) (lf 108807456308923179341512744) (lf 3424567)) (node (node (lf 15100813469) (lf 963856087935942684) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 9002920912068589207564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 70926084186217) (lf 3375473))) (node (node (node (lf 13355835527) (lf 105564055535656) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 1135020364117164072) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 1392682) (lf 121510733439179) (lf 121510733439179)) (lf 16980599003)) (node (node (lf 11745222795) (lf 1135009371618508858) (lf 11745222795) (lf 11745222795)) (node (lf 828762948696850582) (lf 8265060179407863906358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990887) (lf 134154512400466) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 3959644179) (lf 1135039060579942512) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 6051162634893771505672) (lf 118211393167559) (lf 118211393167559)) (lf 15906726059) (lf 3195205)) (node (node (lf 29139809902597) (lf 7084369465202851627036) (lf 29139809902597) (lf 29139809902597)) (node (lf 121509793849485) (lf 97867541135396) (lf 121509793849485) (lf 121509793849485)) (lf 8255348851) (lf 3416479))) (node (node (node (lf 2885787659) (lf 918829992434565166) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 9298023799943902789678) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057755) (lf 127555295051826) (lf 68725987057755) (lf 68725987057755)) (lf 14020088513050675347548)) (node (node (lf 9731940489) (lf 1008911876090257472) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 7600959383852160712768) (lf 12953526453) (lf 12953526453)) (node (lf 7852564517) (lf 8707854102468317904964) (lf 7852564517) (lf 7852564517)) (lf 3178773)) (node (node (lf 10478164982626875817996) (lf 1134986279256391696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091627) (lf 3539279)) (node (node (lf 1035927981531652258) (lf 8855337961075482624028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1504262753983447054) (lf 107763145932836) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1675407238955302964) (lf 734172510832263184))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737552788455440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 8265060165114212745244) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813011087502) (lf 7748524313849688014884) (lf 113813011087502) (lf 113813011087502)) (lf 16443662517)) (node (node (lf 11476770955) (lf 981880387217866798) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 8264961099116549947444) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057741) (lf 9002920932959310135346) (lf 68725987057741) (lf 68725987057741)) (lf 141304224653533)) (node (node (lf 221203) (lf 1080971125838446656) (lf 221203) (lf 221203)) (node (lf 67623924949035) (lf 7600977398250670227520) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241445) (lf 115462009143366) (lf 15638241445) (lf 15638241445)) (lf 3391773)) (node (node (lf 120957017759898) (lf 8264952072126085890064) (lf 120957017759898) (lf 120957017759898)) (node (lf 12101532526851584983048) (lf 120955406614536) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 139104396091621) (lf 3211609))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 1135006070465789992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482309) (lf 7453250308979743342630) (lf 16443482309) (lf 16443482309)) (lf 16577880279)) (node (node (lf 112709673787531) (lf 1008905279020490804) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639461) (lf 7600977391653600460852) (lf 3825639461) (lf 3825639461)) (node (lf 15101304989) (lf 115461069619256) (lf 15101304989) (lf 15101304989)) (lf 2105583)) (node (node (lf 1243022086335774724) (lf 981896879892283468) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 1441222253865271328) (lf 8855419045659984740416) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16040911047) (lf 129757136912476) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 87971266216078) (lf 8855337954478412857360) (lf 87971266216078) (lf 87971266216078)) (node (lf 129206509478091) (lf 115458116829196) (lf 129206509478091) (lf 129206509478091)) (lf 16175194347) (lf 3309923))) (node (node (node (lf 882795696314450053) (lf 981874339434151964) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 129753781928076) (lf 927851479636181032) (lf 129753781928076) (lf 129753781928076)) (node (lf 135254360342678) (lf 115459861659686) (lf 135254360342678) (lf 135254360342678)) (lf 140753999036600)) (node (node (lf 3154255887) (lf 864793393975787578) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 7527136373262611120182) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 134153707094086) (lf 876645) (lf 876645)) (lf 2105569)) (node (node (lf 101165808402568) (lf 1135024764781297750) (lf 101165808402568) (lf 101165808402568)) (node (lf 97926681079912863791333380) (lf 9298140907827865796680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241481) (lf 3391803)) (node (node (lf 15101075617) (lf 7084333436405832597532) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 8707809035685718540300) (lf 59929625469003) (lf 59929625469003)) (lf 1657395039200723048) (lf 3539313))) (node (node (node (lf 22541129293831) (lf 119857706909736) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433745) (lf 1135026961187029032) (lf 1433745) (lf 1433745)) (node (lf 138003542139035) (lf 7748524317148222898218) (lf 138003542139035) (lf 138003542139035)) (lf 16846250171)) (node (node (lf 7600842263877932630150) (lf 918839882200670272) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 7600923351756606799930) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 134156257230956) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 12550643867) (lf 7526974222785304559632) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489772093634) (lf 91268592222216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15772246187) (lf 3162439)) (node (node (lf 15369412773) (lf 7527136358968959959068) (lf 15369412773) (lf 15369412773)) (node (lf 990904631520952460) (lf 8560090981101837107236) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846332147) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 864780748316999696) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 9298140883638609985564) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 7748542328248197529636) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 11476885643) (lf 1135002774548742190) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 7379562419573154644020) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 134152364916786) (lf 15101305051) (lf 15101305051)) (lf 1153060609606975708)) (node (node (lf 5570453523) (lf 918844288233209928) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 8855355995265201438784) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 8707809067571555745862) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 270363) (lf 7527091316375616405520) (lf 270363) (lf 270363)) (node (lf 128106595131529) (lf 90169349013516) (lf 128106595131529) (lf 128106595131529)) (lf 16175177933) (lf 3473755))) (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 864793387331960872) (lf 12550758539) (lf 12550758539)) (node (lf 16376283332) (lf 97867675353126) (lf 16376283332) (lf 16376283332)) (lf 16577650871)) (node (node (lf 9731940485) (lf 1135006073083625524) (lf 9731940485) (lf 9731940485)) (node (lf 11363716797751741530148) (lf 8855355988668131672116) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16980353229) (lf 134152767569976) (lf 16980353229) (lf 16980353229)) (lf 140754267586798)) (node (node (lf 5838921751) (lf 1008918479804039244) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 9298239982621621616704) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 134156257230956) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 6509830173) (lf 9298122862643030704144) (lf 6509830173) (lf 6509830173)) (node (lf 129206375243915) (lf 107761535320076) (lf 129206375243915) (lf 129206375243915)) (lf 16040943823) (lf 3309929))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 4764803079) (lf 4764803079)) (node (lf 1360112928808026126) (lf 1135017065582231592) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 23086153800) (lf 134151559610406) (lf 23086153800) (lf 23086153800)) (lf 8389615723)) (node (node (lf 3154239495) (lf 918841538850160698) (lf 3154239495) (lf 3154239495)) (node (lf 11437512781245968695318) (lf 8265006136212335362102) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 106994141370981130044981282) (lf 129755928952906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 101165808402568) (lf 1080983770423492698) (lf 101165808402568) (lf 101165808402568)) (node (lf 112713432342661) (lf 8043708269816829296716) (lf 112713432342661) (lf 112713432342661)) (lf 7449976939) (lf 3408193)) (node (node (lf 352291) (lf 7379508363183486566428) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 91270471270436) (lf 51132458639373) (lf 51132458639373)) (lf 16175194345) (lf 3342709))) (node (node (node (lf 9740205152083120300036) (lf 131954482479144) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1974465) (lf 7084360467899201519662) (lf 1974465) (lf 1974465)) (node (lf 1126020867820241098) (lf 101167015591986) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 68727732019293)) (node (node (lf 1224988445433233416) (lf 963877535526600768) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542185) (lf 8855301948771138011194) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 8117477227315245695044) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 12550627467) (lf 864770297587630096) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 101164197019656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727060930661) (lf 3293515)) (node (node (lf 25841275035655) (lf 8265006121918684200988) (lf 25841275035655) (lf 25841275035655)) (node (lf 1062970472097415308) (lf 108862657576996) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577880243) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 927848735286345744) (lf 1335431) (lf 1335431)) (node (lf 10920940888539839889416) (lf 1080959575597105192) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16309215443) (lf 129753378816036) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 1155085) (lf 878307492533633076) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 8043645206227906461748) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832853197) (lf 108863999754296) (lf 14832853197) (lf 14832853197)) (lf 1056891)) (node (node (lf 14161240211) (lf 1008916280780783688) (lf 14161240211) (lf 14161240211)) (node (lf 137451504287914) (lf 8265069192104676802624) (lf 137451504287914) (lf 137451504287914)) (node (lf 7047274567) (lf 129755928952906) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 188431) (lf 7527136352371890192400) (lf 188431) (lf 188431)) (node (lf 1044945627757707400) (lf 91268860657676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16980484301) (lf 3375457))) (node (node (node (lf 303109) (lf 878307490923020316) (lf 303109) (lf 303109)) (node (lf 1400997) (lf 918839882200645672) (lf 1400997) (lf 1400997)) (node (lf 5839151175) (lf 111061815083046) (lf 5839151175) (lf 5839151175)) (lf 17248985321)) (node (node (lf 10537246853) (lf 918841538581725238) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025317) (lf 9298122882434240004148) (lf 134702591025317) (lf 134702591025317)) (node (lf 9298167940976811278492) (lf 115461874925636) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8657969249)) (node (node (lf 1761431) (lf 963883583041880142) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 9298077857433082495048) (lf 680003) (lf 680003)) (lf 62129454227497) (lf 3326259)) (node (node (lf 1319069) (lf 900805692213231644) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 111060070252556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040714415) (lf 3309933))) (node (node (node (lf 11208302727) (lf 98966985670696) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 1080976068271767592) (lf 11745452199) (lf 11745452199)) (node (lf 12765561280206010400794) (lf 101166478721066) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8255135803)) (node (node (lf 9731956871) (lf 1008908582051905594) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 9298059833138968330294) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 1900648) (lf 1876163) (lf 1876163)) (lf 3260675)) (node (node (lf 1946378251) (lf 1135030262339436640) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 9298167931624653324364) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3522881)) (node (node (lf 1400995) (lf 8264952078723155656732) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 93469494558756) (lf 130305886871749) (lf 130305886871749)) (lf 1153054011731837160) (lf 3219847))) (node (node (node (lf 13490004101) (lf 837765199141748782) (lf 13490004101) (lf 13490004101)) (node (lf 32439284441139) (lf 7527136368864564609070) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126020317460381850) (lf 111062620389426) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020102025499227619436)) (node (node (lf 79724190736521) (lf 981891934036115520) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 8043699252721969889338) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 127556503011396) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 1286173) (lf 981863889644093456) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (lf 13429788193594314408012) (lf 3440975)) (node (node (lf 100617059360903) (lf 7600959364060951412764) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504262753983479878) (lf 127554355527716) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 2007157) (lf 102265520676922)))) (node (node (node (node (lf 1597579) (lf 981891930814890000) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 927840484519739432) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 8707908128071660404772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023667)) (node (node (lf 9887580933094851559428) (lf 927840490224205876) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 7527172400960118521908) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733389981) (lf 134152767569976) (lf 121510733389981) (lf 121510733389981)) (lf 974959)) (node (node (lf 3557007365) (lf 1135017070347386952) (lf 3557007365) (lf 3557007365)) (node (lf 175926222979104) (lf 8265105220901695832128) (lf 175926222979104) (lf 175926222979104)) (node (lf 16040927463) (lf 9003074068540780544074) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 1319055) (lf 8265006115321614434320) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 101164465455116) (lf 50033081294923) (lf 50033081294923)) (lf 7584210991) (lf 3490145))) (node (node (node (lf 11074084997) (lf 918820090991370268) (lf 11074084997) (lf 11074084997)) (node (lf 15906201741) (lf 1008911876090232872) (lf 15906201741) (lf 15906201741)) (node (lf 5839052823) (lf 129753513033766) (lf 5839052823) (lf 5839052823)) (lf 140753999134952)) (node (node (lf 7526974222789667537028) (lf 1008906383028650038) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098979476296319140) (lf 8855446060660679245876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101296800) (lf 111063962566726) (lf 15101296800) (lf 15101296800)) (lf 17249050865)) (node (node (lf 14429642887) (lf 1135020366734786638) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 8855401035659521736776) (lf 1728707) (lf 1728707)) (lf 13282128667113555558440) (lf 3473719)) (node (node (lf 1319057) (lf 981870486713860124) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 115458116829196) (lf 1679437) (lf 1679437)) (lf 13577380161132323242088) (lf 3408241))) (node (node (node (lf 11208417415) (lf 107215269134376) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 1008923970718318632) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139091) (lf 120957688315946) (lf 138003542139091) (lf 138003542139091)) (lf 16980598971)) (node (node (lf 13892706443) (lf 900825489529700416) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277862) (lf 8855355989767643299894) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892547) (lf 127558113624156) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 3959644171) (lf 702640709391581200) (lf 3959644171) (lf 3959644171)) (node (lf 127007486189767) (lf 76974940848136) (lf 127007486189767) (lf 127007486189767)) (lf 16040943819) (lf 3227973)) (node (node (lf 10773348927599102173218) (lf 7527091322972686172188) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 130306960629957) (lf 7231925407792333471780) (lf 130306960629957) (lf 130306960629957)) (lf 7852679251) (lf 3441021))) (node (node (node (lf 5033271307) (lf 918841538044854318) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 7527172397661583638574) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 129754318340146) (lf 53332555816989) (lf 53332555816989)) (lf 14020102025498824900700)) (node (node (lf 10805715081) (lf 1008913531800387648) (lf 10805715081) (lf 10805715081)) (node (lf 1515701) (lf 8043681241621995257920) (lf 1515701) (lf 1515701)) (node (lf 6778560549) (lf 8707908145663846449220) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 121506572230797) (lf 7084333429808762830864) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028805) (lf 8707754990291166740488) (lf 7047028805) (lf 7047028805)) (lf 16175177963) (lf 3162451)) (node (node (lf 1035923583015338118) (lf 9298059818845317169180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 8560172045895129923620) (lf 131405532717255) (lf 131405532717255)) (lf 16980549875) (lf 878287698908119056))))))
set_option maxRecDepth 524288 in
private def p25512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dce3f387728e8b1f9c3a2473b8fce1cea3ddc7bb0f951e263dd87888edb1f443b646e98fa21ba23c3c7d70f0d133e3ea84ce8d9f1f54367477f8faa1dfa350c7ef0d411eae3f486a08f531fb435047a78fd61a823d2c7e50d4114763d5851c899f1e9426747178f52133a38ac7a7099d066638a81988e271c4c0cc470f8e2e066236fc70f0331001e36f80068db71b6c00346d78dae001a36ac6d5000d1b3e36780069c8706bc25d87990fba05643ed86530cf21e5c3f38745054a0c2a1d1c3350745104e19b84129bff07546ff4e0983ae3822720c2fb1be936ce2978db29c7f06cc6e54d358d7634d26f2c5551bc936de2fa8db69ac70cc46b14d7189f235c271ec1bd1b0135860ec8d609b2f0cf46cb435b86660d6a6acc3391ab107a60e981e886ab0ce41aa43bd867a0ef21dbc33d076d08060ea820083fb07540fe429183b20a4214ac1d90529107e19f841e83f707540fd436d86760db214cc1d905310a4e0ec8292852f076414b423583ae08d21b7c33b06dd0dae19d836a86cf0cec1b3436986760da21dcc33d07710eee19e83ba993f0cf464f4e2b867638aa712c2f91c4937860e98de0831b07640c6457783aa15da0ffc52f03fd1c4638881989c7737741a44e3982163852392c7d30e491cf63e9873c9c6f016c0d34e3584520c52719c167030538c62fd83490ec61f32717c1091c2938b638087cc9c57018c297836e9c53038406e802486930cc41a44e2789be00646d14e258c4a388e09a82e0898312942604e2182e203540d3470d8eb21c3270fc65f062d38762d485a709d9386e09a82dc9c3302c40c54bbd87860f445de4e178d4a1aa43454e15866200e40928ddd0691384e19f8339085d38460b280a90305383e69d8dff1c1b18ac2244e0b8386052a704c33d0ace13b2703c1c30d821302395c74b0e5538160db81a1030d380e2968dfe9c0305bc18d4dff80ae0802296c52d0a521aba140c1d10501051e0db81469b071afc6c14dfd8d860cb23d7c517009e14fc03687af0dc71e543714dfb837e053a6fcc13505c537de0ea852503f937d60e0832c8f5b031c2cf86b71b26171c396c7ad0e5937ce06382549793197c18d4bb98b6a16c42764bb3886e113a5d8c6cb09892eb65d68bb317620f0c5e44bb3975a2ee41e08bb297770e0c278834897730f1c5d6cbbb17720f345d646e58e4e1b926f8c6a90d46191a6f7c6b10cf137b609b84469a970cd42aa8d4b1bc933f61e483c519f937ae01a834a9bd3066c0d081489bcf179c2f583169bcb073c0408226869713dc1a547638f2a1d8a6f1c19b0342053a6f0c513008a07a2380c7950e01377e2ea85cf0d5d37763b287038e961c0a6edc4db09ba19aa69dc52f1a75376628085251b49375e06d84089bab1b0c3484dd38b3e031c1294dd18b8a373e3ed87dd0f7d373635a83229b971adc25d4dc989f2154c0e7807d1ae208946e3c7270e3137162f08109024a0a0439986fc9b87369435e86ae9b771b346dd4dc18c6a18f43574dbf84c6023407283b89b7b020411247338faa1cca6ddc1c7098936e66dc84fd09f234026dccc0109ea300a0a8c15119f213ec697415189ea13dc67d414d829a06740a84db78232107a6dac33b00ba03941b741ff83aa018c12f81fe9b670b4c69d4db18e9a36be3f3872c9b5b1e64383c7dd0e0d36ae35b859d07fa36a62e38da78f5a1dca6d2c65b0cb213b26d1c1d503fd365e04483b89a77075469d4ced9b4233e46cb8cec9b4336841e283c31785368668b83d1176d367e1028c169b3b06540784d9b8cba12843484d9982b6116a6cbc3cb07862eba6cac59f0b8d364e2cf81ed04a9353e0728d4e9b23198420d847299eb33d467c83cf178533d61e683d3175d2f065e08d2707a233d26c7c1b51b1b34d46c5c4bb0eaa1e7e3d0879e9b130bb469a4d878cae05841854d858cce360e2d386ae9b03129c2604d7f8c161a3a0c6c5f502320a520c5c18b033606326b9c4cf1ae615e26bec4f303c50d6e28d805106b535ee04784e109be136c11a816b00491b8638d86498fae1b82322c6490d4a19126bcc6bf0d1535de3d9871c9aeb084c0f0434386620d0a6b9c7b10faa1e920efc1cb03bd35c60e5803303c935be2a885749adb0cc41a54d6b8aa615d26b4c1b702951d7e3af87b38fa21eca6b3c7b10ae93596317814105c1358e27d8039069535862f98669052d357e3178141088d049e093871f0dff1eec37f4d5d83321e343ee87108ed71dac3ea86e49ab718c431b86ae9ab3010c1aa4d578cba11ca6a9c56509d915ee19e8d528aef149416b805f0401131e2bd84c70aed35562a883c70af1354e2b380930771354633383169a9f16dc20446958b6e1032349c6930d461a526a6c6a10b8e1f943d6c7e70f791d9e3ea876a8da31b443b347278faa1c9a3c0c137034d1b6636c87808da71b4c3d64d4b8742352636e87289a8f15e46a2c76b0faa1ec23b7c6b10b8d1b7636e876e9a8703d437bc79d027b1f0c37b4139827a04e40124d41826604c40124d3f82d211ca69ec0c701e534ee03182009a731d143f387d89a6f06740d08188993f05940b483ba83c3072c0f0429f853e327a5d5cc9918f20a745f942a997362e3c1518baa853f0a7c5fd829d19010a7e14f82a917b9327e5f48c6f0546327a1a2c33106892d760158031006e2d7269ac1b50645) (q (ReplayFast.packedGroup 6 0x3e3608b8113034d3e2e20e84b6941f121c244847b141d3e2635a865109023ba27c3c167034d3e160b3831a9f0706dc05581489f0316dc072840a9ebf04bc7af4747861a1d1c3a74e7d836a39f27bfc6571d7d33d624685710d6206bc7798cf51d6d3be60d586b1013a3be26cec1ab0df21c2c6ce4f7b813a3dea7bec0c91ef706ac7798f798dee03c27bbc1671e3d3dd6114831a8e271c4c0784f73882a111a7b5cf6b02da0a427b8c41d08553dae0c68f6b05253dbe0d78ef29edb194433d4f6b8be611ca3bcc7790f393da605e81829b0f09dc6c34f61825e3d827b3c7451b0d3d960a084489ec704dc2244e499c9219e27b0c61d04ee1d0e16786a18e861a8275bc6b31d6d02e619f833d08e102ae25881a1026604c474a80b901553d7e30e82ce9ebb0eb40b884749eb71c3c3be4f5982da069a7abce5b01e53d560d184089ea7125c748470d82b2194c386817c99eb1e7434e8cf49c87122c7214f51826e352a7a7c3fd07f6145c36e83a29e9b1b6c3944f4b8da61d72776c1bd1dd93d26333823106353d1e0e28bb09d2f197474b4f45874a12fc25e819b0d4611d27a1c34d07cd3d063a5815b0ca2066421d845896e72dcc6cfcd9f187d09466d782509e7f04d40a54f3d88f23862733c6c11ccd3cee1e28cc89e73122c66a4f3797122d8c1038b669e6b05a40db81869e6712d40c54f318f1a1e626c0c1bd0d963602797c1b703053cb625284bc9e570c94794c17d0e161d52793c0c901e13c9636584bc9e4705ec66a4f219dba0d2277cc5711df13abe3608eae9e3f08a45e44eef82b23bba78ec16302ca009278dc16903111c4e09e87129e331e343ba4f178a7201ac72a4f1582ce2f22789c1b71bd2060a788c6a50d521a42787c0bd03153c3635a8eca9e17189c3574f09873e3c1e2d283fa9e0b198c18c85ef8bde1aba781c5a504a53c0629f87158da61c6a36ec6dd0e293bfe2b282349dfb199c18d44c1838e130277dc6cf0e320792260c6c109813be6063859f1b893bde06380f09deb12a42614ef389161acc25d4ef18f3a1f0409e87971b5e031c2cf8d951be608340794eef8ca60c32776c6cb09853bae35a8ee9864a19ec773c7cb0e9d1b9e051853f0da61b9a772c6ef0e2d3b8e0da8e309dc310546f640b981720612725c6b71c9638fa76fc39d07f53b1e35c8ec69dbb1c8c3b24edb9b5e1bc276cc657073e116a6abc41d1aad3b5e06983fc9d8306b47604ed58cd211da769c58909d91cce05780a500490a06329815909161acc0d787970f321d1438387cb061a0c2c0be867b0cf22eec03e85530bc2042404e85750f621c9c39984cf044a0a0430d85a30f493b461ce8e778b3a39da767c0c907fa0df42e34ecd818e3b2e1928e7f01e13b262cf8ec79d1a3b163e385c49d3715c4358848d02b619441cf867b1d36116a386c67b0e1a1f8a761c1610cae0c32384c70901e13b062458e309d7f058422d4ebd869a0fa275dc19f034a052275cc0571b453ade72584ba9b3b36740be4eb58a4a368a759c6b506493ac625484bc9d5f06f425684c29d5b05a423a4eab8b3a0fea754c06b01e53a9e297836c895712ac0de84be9d4b128c751c1c5097d3a860ad84851d3f194422d4e9d837a129c25f4e9b8e961f8274cc0c90b3a03cc10985c69d2f0e9423a4e79835e39e274ac1b703093a4e1d28d4e9d230e94747c1730cd211d22e4c4a30979170e2e486990b853a360d68e8b8d720c92744c67b0d3a1712743c1c509893a161a683ee9d0703241928e8181e639fe37c87549cfb1aec1924e7b807e07a230ac5910c2a1a2a1fbc39d06ae0fda73cce3f1b5a05f2718c6bb1c6139de06483fa9ceb1f042e34e7382fa36b425d4e718b3a0d641fe47c78eae1f1a737c6cf0eb539b623c84bc9cd707142614e69807e383a733c1c5098139960de84c29cc7380c03d4e618b3a171a72fc4bb1cbb1e7c3e24e5b8ee61bc272cc5a504a9395e2928dfe9cab03cc729cdbf0b8d39460be80f50e1304f43844e4f8ca21162726c1a5029d392e33d8e498f961e62723ce3f0dee03ca722c1c3098938c66c583248e571cac38b4e0f8a0e07a2701c05300aa069a6f5c6db0e29350e6a18e3e9bb306643d44dc581e217146dfc6fb0f8d36f62d5840a9b1313ec7184d8388f210ca6bfc1b7029102ae05580249afb16ac2eb4d4b86ba112269ec6511b3133f606480f299eb1f042e247498e921e8a5e0c1190bea0a5a5ddc67909ea19ea3d7c37d0f5d1fbe0ea8e028fdb07446e247eb867a36fa3f4c1d51c1d1f9e01581248fcb33d45e047dd879633f23edc3d11bd500be0178bba8faf196c6c147d58102352a3e9c1d51bb10d2e198834a8fa315546de47c3839635f23d0c6bb1b111e5635e8d7e8447073c1114227839e089a112c1cf04491e460d88d3c87430cd41d041e38396078a0f2c1cb03c90a0e0e88282868f0cc41a3475980720d12208c33708211c3e3ac870e8eaf1d643ab47498eb21d223a1c7590e851cc63ac87308df71d6437d41998f420662385c7a10e151dee3d0877a8e971e843c846f98f421be2003c74b000d1c8e3a587228ddf1d2c37747378e961cda36dc7950db51bb63ca86ec8f071e543c147c18f861f023bcc7c30ef11ce63e987388ed31f4c3b447cb8fba1f6a3c6c7dd0f191d1e3ee87468f4b1f9c3d246df8fce1b7a3c5c7e70f15) (ReplayFast.packedGroup 6 0xe561ab83949d5b12847564c9382820b92610c6a70d5a18fa5f3cc9317ce3082841d08318320a945f150bf8f9640da85ec059080d2f9e15282ad17cd42ee30e86a11f2d36360d082e4990b12246c64be1990a2f8285cc49308e942de39e82d08a2f145c3e1406f805a01ba37bc14105c503b637b80eca16b09dc63c50b3835a3732858c60f0c7d42be3c6874e99d712c474a4b7f99d62dfc1b98b7a99d70e041bd8ceaa15b00dc0f050ab855a3f22721c6b31c8542a602f820097c3302c1528be0a14f127434550a597fa0e045b150a382e60c72850c0631b45427e1b98c049a3f0f2c1fd4d019f1a107a37fc38d00b21bfa2dfc79d0f8216fa5e5cd011a3e0f145e5509d82220a5284dc05906d540c68188346a0af0cdc82b472b866a1caa7edc2ab1fb533360d88ccc9f1f11f47c74f95835e3e52055c19d01553b2635c8ec89d9b06c476647ed854a1fb2843c51f210d41f60d9907ca0db11fc836504b80660782784c03520953b660698f0882c3058476c4615895e185277bc1b11ded38c60d98e30a13313fc84c4eb3894612fa74bc1ad1d651f6e24e8e9686630cc43ed402f866200ba3e8c1cf0fa136f606d8dbc9c831b0c720509980760d1a84bc5170a3231127e4c4ff1f91425603e90938aa60892848c45d07753d963178f64a11f147c29086aea05b14948164fdf8a0a3f7a846c5051ab1422e1149034a113125477643fd89761de41fe50878aae1404276508180ba069a1fcc0c907f1333618f8db11be52dde5bb8ccd21020df467b4ccd999a2de25bbd087199a2dda843d08119d1421617981fc96bf2dac5af8b8b1b922d8a841c2a1055a323a642c2a1055a3212649c2a1055a324a840c38306ee3422666cb8906ea2df265cc5ef052d32ce65983cd07863332659ccb9078e32ca767c59d01921d543a986f90ef61f0476780f2a0ff16bc2764f4589223d1283ec0c71ef238fa6c7c6bb1b1d41ee064859d07f91196048846507753f2601d8fc8a0f31af431f5077837e38847ac8fa2a0eb11ec71f507383760cb2838c6130c8941062ce9040a0db056c836506f83663e72836c1af02f93f4621b8fd085670acc14a4e1582120a8470a506b85ea052a834c5e9083d049e01b812703c50ade28882b703d1419e211863e9aeb00b46ba5065856e3f1a831c03d01fa01ea830c41f085d417e1698295002a406282ec2b71bc1416e28882b51cf53fbe0168fee9fdb01347f646e1809a1b821f1c50b00860f8a6a1c1b31a85416614a831ca0af043c2f18716a0ab3d2c1a35053853607a2377c6ef1fed414604b8246a09f3d2c1a44d7589e635d2826c4f303c13d6e7ad83faa0970f146b6504989c6107a381c7030ec903462f58296819b033406886ce9f6f00ec7db8d6c9e07034c781503f835e377681f84ba8f0f3774090475d8f0e1d72823c58f0bad411635c859d0362410e73a8326a0831adc71f903f9cba171a81ec6b9064139d673a8752a07706d435d865108fa3734324cee70cf101be324806e9b6f0cfc6db450d8a1a39ea81cc05906d140de359867ea06b19a40b9831a9dd31ad43288ee8a01713dc8054ea780c63a9a819c6c50c8d40c67a5853ca05f149480c502d84ae368a37fc52306d51bae37f86eaa0571b1431f90298d5a175a813c65d08dd409626e8200a047049c0f250218ace0eea80fc71503c1407603f83cb0141406e0b48476874301fc2a883a0a0330b4c10050178a2e0df429f43a187960e8280ac2d305291c0e3818124a0270d9c1b780590735351e03f85510796351c1d04f2b845e05bc18a41f389fe00ec0f241f1839a07c40f98dea8e6f06b4795471785061cdc38b4f0d818e06c478650118d9e1bf2807cf4d0fa14036006801b017d402e6b6875f0ae94026138854a9b8b15c46e2500782160492802cd770ae9400e05a8272a003145c29e4fff89c608d2395c5550e5637927fec727044d3fee26d85989ff300ec79081e29fef01f40504ff580763c840f04ff3805a3fb27f8c567012608d27f7c7210dc601b23e1c4f31e021f0a7f6c06d0c93192438d81e09fd7004c05f4fc99ada3f243b246ed80fe1c8437680a29fd301641b64fe7810215541d14fe580fe028a7f1c1190bea0a627f0c55b0b313f7e1c78fdd80820d521f1c3e306a919c63388dd89fb717840848e2c9fb31c040924e2d824a38b42fd4fd78bd60a4a7eac07d01451ba6374871c9fa7148c1b64fd18bc6043c2084fcf824a1bfc38f81e49f9b17842fd4fcb89fa17843e7c5fb0f9e3f2639181e49f8f00fc7e2c51103d13f0e17f814a9f83015c0fd4fbf8b3e17127dec6530f493da60cf81a31ed11cee097861d04ee0ba41678dcd0e761d327ddc6b91d9706c47654fb980760d0c7dbcedd03c117be2f985ee9f6b194c33d4fb3995e0ab45f54fb18a1e3562735c6cb1cd53ebe3658e449e0f034c7834fad826e0522779c19501e5392623e86510d6606bc7248ef29f5702cc0dc81888dc301b437081e29f5314cc1ca4fa782e619a42394fa58d7a182c32140d78d8e190a06ac0d501ae00927d1c07500e2009277ac6c11de93e8673f83269f3f0564329830a9f3b1acc23e84ba9a2b11ec1cf8d149f371b1c2624f9983663c9a7cbc61d025e0b427cac48b02f93e4e246870c9f2304e4012828705c13e3e3288eb69a3b058c0c14cef975a1f7467783d11a39))) (q (q (ReplayFast.packedGroup 6 0x1460e68050a423142c7f0520f87b2010c05f501782da046a38ac4f3042635d438a9016a41b183c30084eca41716d43575209837202c40c452078a460d9a8f9c17123e5475e01e91d6a40b04dc6bf5203894646b223bc40508ee1022900c5090b3147fe17b9072a3fb479427683b108e947ee1d283e49beb0c046fa51f98a463fa28fbc6231a9547d61808272a3e705b401251f185fe05328f7c6bd05fe190a8f6c6c50d5e46848f251eb8b56437223bc1a3080211da8d8d1b109d93cb63608f2ca3d30d7c2d9840aa3cf02cc1f34ed582e63b5288cc56b07d142e63608493223242e28f2c6610cca13b28f1c5ab0811478606d840aa3bf148431384eca3bb173435751db891e46b28ecc041071646426aac7b11aa9088e2a982229acf15446b3502d80ae40b28ebc08900494756020838f00f537b63118deca3a712d48c74dfb80e237ea8e8c5510745473e01f805700f547362ff860920fd472e31286ae9da715fc7695021812640828e3c063238d47262a2854109d92f7e1568bdea38f14bc1b54bdf854a2f7a8e2c5ef05251f3e27e87ce8bdb17c42f686ae8897189c35785f1089517962f385e50d5d470e32f831ca38315242eb4ea983623aa272cc0d31cb146fe2d281ed1be546f6310861f09d944762c1911ca37716742e24fa183623e8272ac1b101921ae42ce8e54a3730be46fc51b78c4618fa8dac4791b1d46ce2a490329f433e84079427984f20b3a6d2c5430a8e3692345c6bd0d1546c600e83baa35f188c22451ad8d8e12f28d5c59f018e3c5a8d4c55b0779469e29586ae830b37a40c251a583621cea8d1c1d504c54686007801700f5467e0d89152a0d310cc834842a80bb01741b4519d83620c92767c1b10d723b3c192519b9f4203c28ccc59d22a5465e03d805300b2102a8cac36723270db402e8408a323016403d518f8b2e1a4a1dbc563076d33c63a8874d0e7a1d1467882cea31b1a8c3548642a317182c8c4c4b30d25461e0e08dfca30b1aa48c1c60b20f146062a285411b493b167818f070ef61cba094c1c31f35048e35c8ec5064100060948001024545fe291838d0a9545f62ac8dc0a07f1adc81f517b832a0fea8bcc50b07be16628bbc6b70d662cba8bac9ef22e72cb42428b24a2e329ac24289c09c0314e42e1422f845e380260fc4ff183d45262b59148a173197485c4ed78b4a3b5a850c6c71d0d0a2631482889d5b197475644178c4e105a37bc62f0ded1c5e29790a083a3074438b514d82163f622e5c5cb229945be5a48b4508fe27f28b6ccab1866081c5f5516b995a2e7c1e88ca0a2d3147c282854aa2cf0864392875099cb081c6724cf79a1233a41bc8cf6a2cb050c0d34d0986e60dfc68451639b5e364a8b0c1ed1729457e61c8bf3040e335a8aec52707fe426a8a8c05722a111ae048846b02e9456e5fe8c43040e33da8acc1bf226e0522294c52903f9397e35b8e5f0b8937ae6f591428b7f1adc2df84baa2af147c283854aa2ab28d46c78a4aa2a73a2c6f5c7c7228101460288dea9e4307cc27f803b1e413b760f98edd213134ce2798d32983f13dc2788c1e99ff13cc27c84ff19fd45462948da2a29f305c1e18c0c8f87081c3e1514d8a3e3cde280854a9bbb1adc6ee4bdb9e6e08245ed8b62841308241078bd29e6f30cc5f5820516dd30ae6258f3697b7080c5b34bcd97b608341098bcc97b72f6c1028c2a9897312c106914b84262f4a625cc15040a312a1c1cb7119ae0e0c65a41e389f2078a8a4c4f71b7139d635c8e751d19451e0ac8736a28b195c22d51438d720c9a7dcc4ff1f71450635c85c49cbb39742e1513f8d72170289ec60d0c8144ee35c85c122731f1c7455137833a0694080513586760ce41c95133816a0fa2898c119085d44be328815b090a11623a4cf6f0e923bba896cf73096d442e0b6910aa1ab105c86a512b890e12ea739c1a1034a02546a04cf183260c2a677c4990d152eb60d98e728fbb2eb467787dd07a60f3c67851298e9e1f2c7da4e73813a12247395127873e2eda874d0e91ddd449601e80bea247155c2cc512188fa27b288fc5971ba944762c984ec990b1aec64240ed81da12ea1bbccfb1a1a0ddc5c6511b8d660ff288cc19b0985445e35586a70d19418624b9060a22b2f042155113801e007405f4feb80123faa866c033219944460688bc1085d443e23f8b0a86df149c1b7510d8ae23e3a885c41d08ed44262b88eb6a20f17ac14a510581b6101a881c419088d44064ea89d708fa276a87fc561046943f62938366a1f727cc23f8b28a1d717ac87550f989f201ba86dc48d090a2d42794c1ad1e52436a87bc55f077143d60428083034d43ce004800b01cd43c602e836aa1df09dc7af50ed867e0ce421450eba1a210ba874cd391f69439e0ad8198a1c705cc87150e5890e11f455550e3892e3642809d013072143860f68f96a1bf1dec3aa50dd8a3e152a86dc1ad06450a2617882888b73137427185b8a0af074482b50d9869a10ca86bc4b103150b7e0ea81d905bd3ef67de86530fb219e283fc5b320fd435627690d3867e0cec22150d183b20cfc2fa84eca19f0d041f442898512388a866c4f903c1432e2fa842e882f105c6f650c9882e357a6c5c1b50d76121c6c582ef1b99431e07381a6a18b06bc4b150c3893a11d2642c1b5190905860b08f199e323b62860c4b107dd) (ReplayFast.packedGroup 6 0x2e422088371a4e12c44748571120e126c47b849511fe1acc249887b06760cf40d984bb0f2e1dcc76c926b11d9349e05c856b092a23fc359849310f6449c04b8d27112e2042693c441016220da68ac43908b1238619e92751a2a23b205cc49511fe02e4483833906763bd447088ef8a920e4244bc0c70f7f06cc384cf79097502e624a88ff017211e4249887b0b3e1acc38485c50f7e1f2c33a85f71c2502e62dd849511fe110441b866d017223dc23e889706720cf469391e709c9225e249887b0b3e434c4084495888220dc25584a7088220dc24a88f711d212043368eed120e13942b88d268e130cf419f865324d9110644b849310f636f447f86b3035e122c5bd88ef0e1223dc0ad86511dea3d0447087c51cd623b42d287a9087211046ae84589cd70ce419d833d0722101429985490b36171c4834897892621ec19d833d018e034c93988108e1336f447f870906720cf419f8ed5092e225c3098428912f232472188969b7b480c384c66d1b7a139485c927511da3c643848811091e39aa384c33f067a19b46de84e524ea23b478c8ed51192124c43d80d311d212340d5809d0e1142e63368dbd09ca0cec19e926b24f536f619d9271217249ec93c8dbd120d49ee47f81af0d6623a4246849310f60cf419f88ed09761e5c3cc87730e0e1f2c76c8f0711ee3b54464923d07963ed285cd27111fe06bc35988e9091a05dc336801f0672004419e833f102202fc3ee84bb096e1e6476a87072172232293cc8e9092621ec19d833d1df244144084f1991ee23a4246849310f60e7c78c8d3ca4e323a40bb801f0672004419e9271120e33b493bc271017d49d619d833d24d549ce88288eca4e3124c43d8ef921422042937c56b0b16241c2ce8e5e8927099c249512786720cf41f687dd11d143b609e879d0975434e0d98e5e9bfb06ec6fe449384ca124a813c33d067e409a140cf6f1c860a02384c7092173027491e506f8932242a249c26909253ea605c88f69deb0cfc2268ded11dd2e0e4748811003e004419e8eaf217220dc05f88f7013a449a24ac4950171217e09b84448927124c42f4b7b8c46434a249c40d11da241c2ce881101920ce419d926f0926242c3588ef520de23fc5bd8b8301e63c5c37c88e10f8a3ea42e34b83835612ac41b4b7b920e242c3588339067a1394474857116f62e0c8dd83c50f8a1be40774ef5a4de43b44084493a4de241c4088ef511ee124c876c06b226a238277ad26f120e204420688ed06720cec77a806b11c23cb447f83970a6643b48204ef5920e103447680c91de949be4838811081a23b4064806524de242c24988f71deb49c447f8eaf03863bd441b88e903560e7c0798e5b1d5549c60d980f3027a1e7471f90ed88f2182c8764493867a0cfc756865d106e11bc23c849d092623a447f809d1a8549be483840d24de23b2206c5b7081949be032906f025223fa936c8c90ca23b5447b506f819206cc079813d0f3a38fc8378f6f08f223dc05c8836881b0cec19e80e5081949ae2d58404817305a405c4f8f836a3e3a781cf991db63c0a34ac0e50d290a161429218a4d30be479f52678ae2397a932c1b71f0d498e1df8fc8a4c33f24650525f97f20ab46734eb78d0e1a0c3574c03891606bc75b452b8a56188c7f4443188d210c25efcbdf180542fe2458dcd217e1d3a92ec5570ab21aba863d0f5218d3fd627f8ff4a4b716542c284eca4b3335465a83cf174948763128fa4a20738b41ed8432a1d31acc24590e89ff3353c90e4cff854e3fe260fc13b088d3006311910297ff1ab435386468c1333fc60f8c0109de2ffa2ffc5ff0c1213b2913c6c9244d495e0d9873aa4ab037404881a6a4a71b4c90952518c4a0b92885c4b708ba10ba864d10b096d0d8e19d8363219213b2927c3db1fc13fe627f8ff8888f188c223524d8452098a925c6512477056c91d5249835e11fc25d50a997e6083c5b84dcf9b9e170271dc1352151324e71d8000990718bc6494c039906300a90ed21d1c55491e11b8262a48b004c005807aa487158c23183baa1cf15148de43b788c60eda3c2c0070f0a1042640c2a119010fee06481ad228641143aa90e707f549060d2819f00ee05228dcc62523710fee3a987c10eaa1dec37c86b9036246ec2ce80c909de0fec0788551013215e46a291d0a47f39fc077523d82b205f26fac6c91be948ee0d7847f1b963cc422c5239884e061a0c4c0bd0311414e2839052a46f0f7c7ef4edf8eaa1dec2ce80c91dbe03243aa87530df21f0407891bb012e48d62b583ea98df09dc63752338bde0a626e2c6b11b8948c626a85989c5b10cc848842e9b47177c0858e2c82db05b420e8470832309746d140ef81de064407a522f8d6a056c2428736a45b03247dd522b88f60e7c7a54f5781923d5c83d4f4b89763cc422d47479d1a05643a3469b8d360c2a017cf4b005d397672e8e3ea3ff1b248ff522983da031c2cf8df31db603ca913c2f7244b18943234cfb99f62f12911c8e911ca009267dccfb07a234ba8a8c6ad22a20b8a910c1d703a6091a8d4c3e723520fba641c1db17be0a8464146e987a2305a04fc03303ca1ba404f521f89ce13642cc44e589ca135c2cc51a383ae468a90ecd5f1a75486e7b287170ded486631282e0a42f3c740c14513808a144c1aa521589f2401486652138a3214f28f7c60d23dd)) (q (ReplayFast.packedGroup 6 0x8e4a188a108f213a4011833d067e25243ef88bb1c4a0a5c76a89410ff20cbc42247f9830249a23efc2e91b1d1eae0db81830ebb06840a545c188f23b8a2dfc451093b1d741a240cd819a206c25a429d9bea09ca066c29d0fbe0332249c6b51f410d666c580b8819b033424e8339067a0fa42e883590b8212721acc0cd093a04a414e8493122e16fc93a893b06b20ce419d8d0919d116fe19c833d0b7d124e06688410939033624e8129053a03343fc84930b821c4413a84791c4a12bc258849711822564425894d0c3a1ac40ad86510f521eac385874b0f9611646f788170bee06b44648644902f1ac45dd817d1bde00c41528da28b830a74226847906720cec1c884af0962125c48f883b0b82244a3fcc12908f2255425784b1092e2574427894f0b830cbc3f144cd843a091a249c129099a124c4458533093a0a7419c833b067a0fa440b91051276034c3fc87c50b811fe619d833d220a24ec19c877b1ce21fe448b45c18ad61c442e086b1095e256240bc56b0a66208c06384790b8612bc25884970f8a2564425894d03563d02249c129099a1c44299829d081a124c49d86b9102e208c06485c71caa1f14032877b226a39c448b481781b2135c26f81bf020201e42a547118b3a167c49d840d11151336299849d053a033413a847906720cf4266871122323972388c6b708f20cec19e8e25095e12c424b880b10521ffc40f812f0c3a06bc328815b10a6205c20384050182166c38848538d6e167442944cd92221332209c1af08251276094829d019a09d419c833f125e11344878e25116e18744908339067612744778930893b24bc49a86b304ea389445b849d110a12dc40d81b7113a09dc71988ce910b11e419c833d067e3b544678fbd0bee10ba14ecb7b0539214e3d4879f2491210619d8339067a0e442dfc5d107d1104e2ce85be853b0a7442280cd08f20ce419f8df50172104c4908948882709d440d88a10826389445d44138d6a0cf419f827705d2234c8598ed50e9e25043e58651054a19e214ec0cd08f2129c258849b128624944a0881b11420a7405c91ff117609dc46981670376060a14ec33d170624dc1cf8d8f053a2fc2066cb7b019a104c42284b306720cfc21789490bee206c450849b128206dc6fa926901720e8c45d4413819a1f7c2098841096212cc49a4841908212bc4294413819a104c3ef8479110a23b4425488588f206dc258849b125e24ac70981830d6619442fb81670cf2233c7b387d89037184c70944138946129c252884106720cf47d784128fbf332c5d083c5087513960ad8bac8827139467640cd96f60cf406684130d8e128c252848f124a25244a087df126e0e7c74d8ba3128a02747a3881a8fbf10347439275110a206c77c8944899b135c26f9008882703345bd8ccb174210ec1e284a3094a123c49a892b1c2617dc309889d1bea070c05c9269116e0e8e17487de819b2dec23c833d067e03341d1894312823b5424c88d31292194c7cf86b30e8a1f6470985f70cf10e8e06688ff1742113419f8ccb00fe10ec01a83c5068a1d6c3b3877f07461334669810b082510ee19c833b067e10ea47fc33906760cfc4a68497125e332c5d083c5087732dc21b8cb0819b2dec19d833d02b6033447f8943127637d405c81ad24ea255435c83250876030420348ff819a2dec23c87e311fe24dc5c1c33b067a38c4882881a91ff033447f87e2922301e489a48ff9706113419c833b067a23fc060840712221fe440b4ba186760cfc5d08437174d23fe35d81af02b60c9421dc33b067e1d543a6819911fe10ec6614b8388f238c2066cb7b08f22e0c25780cd11db3b8c3f147f980f20e4a197c6bb035e12ec3cc8e130f9617dc48540cd82b60cbc19c833b12861fe44ac86510fc606b46658d150e161d2c7a0817d08b20fd4018810b17de32c4066875b11d934563aa8e968e23066438887a90f1a34525c1c45302ee2e0c25b4ccb86760cf419f8cbf086e332a5c1c339067e2486305842e8fc737d405c47df88f240ec48587df0fc61cf43ab8f5f2166250c25388449217194435a8678920f01fc1e2803309fe15546b68ffd0eb523fe21f86de91ef059c18a48ed89fe3c22474c1cb006601fc77d48e189fe3eda464c301017121fe6b0846e90f70ce419f842a906f00b427c900503c120462a883c30ae912d626b801103d112762cf859d10fe103449044958d521a320b0c47b02c102e647088ff092a02e448580230032007c19c8011067a2324476887b244623a424e8837035e204224ec49d003e0ce425a80b3235123a605c890b00320044011801f092a232443d9223093a23dc47088ff067211e423f91a9016620da408d26f1021127624e902691930cec19e910490f702e4485887b11ee1264813487b91c223b447f80b91216124c43d847b073e3b640b087750ee623243c6879711d220dc78a821d1d8923a66cc86972491238624a80b91cce242a24ac49304e602e448580190022008c00f84952446162c19c833d102312bc1f244959022125423c80b912161afc249887b0b1a238447b81611192197c305868c91c302e48374495877e02e4485902711ee49d447088ed170623fa220c0c7036603c205cc0b9092a23fc220883708f211f47d44811a4ea23b205cc0b90ad6110441b8339067a349c25888e9120e20440588cec920f) (ReplayFast.packedGroup 6 0x135c1d391c9234235fa05dc1a50b5647dc01080db033e068c7d69197007a060a010c5ab0d8a036c0d2819f0042188c6f691f7235e17b41b284df0cc2162c05d91971f5919868d08fac89bf069401091af06ca16ac3628ded0bda47dc311812906020b9c06d80df033e030440584df0b1624b440988e510c6243403585c18d763e822c5c0110d8a16ac35782ff0b1619848e485590aca091a2c5c0111da6175a26fc011033e037c06d8021101616ac0d291f70d8a37b42f691af06ca1f7420082f905fe063431186af0252068c67684df0b16170476944df99da174426f458b896e162a405c0bf007a3eb23eec6c510161f742eb480b9fbe3eb23eec0111da6162400783548b171f7411d857f062a19aa154c0110cc6199c8e4402182520aa42d586c501c6037c01084df0c6a18ec2a485410fae0db420283bb0b16200e25786928ff3216c406806b11951f8e3fe882b00d620e226fc58d0bad00862d586c50042411c008802102520aa42d582ff0346370431d85410a8a135c1d3866109be198c8e48e0903b20c52028c51b00a11c465bc866586f60e0467444df874e19ac2f885d109bd19860d2819f1cd2052226fc0e51fe2091c1ec83dd0851008609482a90b56038c06f80211b8215242a0836d080a158c1dd4021802204a415485ab0d8a037c0d185d70b1215fc11d83bb09be1aa48de831b0041137e00885ab01be1b142eb80db0afe0eec202823b0b120be417f81a5033e068c35784df0cc60c540ec829509da00341af91970291137e357866b0bca18fa154c0110b821f8c3328661239216ac362904700220aa42e084df0fc61aa4332866123920bfc17c86690526039406f864b0b561b1407181fb06020b9c06d81a5033e068c060863f1006117c9068149023614c4032802506be00f42eb856b0e2211e44058d8f102e1fe4562844d1595205e6018b108ff330e440b81ed0ff1205e4bf8f7b14f9202e3ef880b102e267c51f8acf14f602748b04817863e3bac3a88b5915f22b84560873d21dd202e5ab8eeb1619200e17381a5033e0524008806501ca038c06d80df018205b4012803d0e221ffe7918ba48ff3290c7bd896e8fc7004415485c109be16ac36280e301be06940cf81a308ea1abc31084d7176243240129241029214ac20247df835e06b40d5899e8e231f7c38881b3036227ba388c71101e51f7e4b3895f12c225ac4b48d8b12c51c4637a813d0e7a1d4c18f89b5138e27ac4e6801913b9137e0d184de8b830aa40d1843b096a008426fc65d093211d225ac1d903ae19a418e402186020bfc17c80db00421ff441a8833105e214441891a5108510ee20a8dec8043036c18083b109c2039407180df0182135c01043b1835a06ac4074021a2260c0417f84eb03a6139c17c81fb05ce0ec4010809d096a2e545c7843b1752081c094886889af16ac36280e3080a0db42c791c0896b3dec6428908876320244078807104e203439d8818855300442d586c501ca0be407181fb06020bfc17380db01be069406083a50762100409491af096a370435785d70c42187c319856b0b1216341228243047613b481a84df055206bc2e08c2b09ae019434b80210e22209c329880c80430084007889b2446248c46689330e7622d2388c1af0912027407645c190c620047bd887085530764452892d1042027415444d789ae1aec69a87510e9e1cf43e584e9111e22bc4628019128d13a6245867a896b00440d28401235e04a41d883a50b561b1407282f901c607ec18082ff05ce036c06086a90c96198432e86690876175c298856b0b12479426f84b50bee18fa26fc7fd109220d4419882f10a220c492b8842896b12d449688fb12ae06b42468eea896b12d426bc90911ca3dec40744b5835e42fc6428932887700442e891c922264882206c6b92085101e280859887830c046fe43a38d7a44f21acc51b0216014219fc7911db637ca19ec6c920e50cee32f84af0f290ce611c8f84819b2f2c5de8cf307962ed205cccb3199e32ec1e08ce0804715ac775401f8ef61d2c1cf917b1d3d006617590e0802321ec5bd84e9067a008c066833b0672245c40d88a91bea02e400887f90966126c70988c112b225342fb83a3087612d41b982a117dd004606684e9003237d405c83391096025c00f801124ee12bc24b8959245e253200cc019067317043f1401989d20cf4066801909ae0ce426f80110676245c2a5833f00f62dda19fc339067603f45bb433d89d22dec01180cd0fbe0d644aa809706720cec19e886b1222208c19f884b035637d41c88393017214cc0328e5512761034203888b1c4e03048dc80eb1182458c378433f8e220cf419f817f0ff237d446080b90c3a1ae40d882ed064e1d443a6873d0f4a3d7c325827520360c644a6865711b10d663ef80cd0ffe206c456886f1222007c0088803126202fc2598df506b22572401c09708f212bc258849712ba213c4a786b31bea056c05c82ef1e511ffe066809708f20ce419d88030726019403c880b1a8612c43ff480b819a37d405c809708f212bc24b8e31105248bc40f4803819a244404b8479003e004405f87f91bea02e40da8d8f1b960b9c3d1814d0eae01946a188030f42202a3efc339067623ba274c4a70946033400f8011214202fa011c7e30252250c40d88a1019a11e4011832f0fbe22ea197c2f92439)))) (q (q (ReplayFast.packedGroup 6 0x3ba446b81731295129e07a8267094d1e1e0e981d516e5129e0ec81d3094e2eac3c381d903a637d444a82bb8c260aea3c3c4a7100e1e1c40a480783a60754299916d041608445e9478783aa07640e98bdb1c36019407a84ad19320bb44048e551171129e0ea91b905ce205407a84a7095a074c0ea82650f0e312c40d883b10860bfc403484385fe225241dc29b100e231c13b88b2903707640e981d5185e2f8c1038c8a900f076435c881b1072203440390b5101120e60648fa09037076446888b9216a227a3c3c2e701ea12b4299863b0f0e0bfc40d81b1208a450c20688d11172227c34f869d04ee33c240dc1d903a6420c44a481581ea099440d4787837a03d42568821102a1e1c407482d869a0e42414c1b522a5209623c818a903706f407a84ad03a60754412893d12a6240c0648bf31872081410185c0900b44fc3e3903c8d3706d472f45c98362450a0dec5c903ae075407a86a704c6067c75981bc8b9317240de44a783b2075c18a831703461aac8d1432389220ef20dec0f504d206f426c84e71e5a16620dec2672442444c25381bd030e068c191467f83624662256c0e50b6e468a191d1a30d4e3992135c2e50d4a12f20c9c59d228103d607a88891f5e064a07ac0f5105a064c6fa887903a6075c35d8323111e09ac35f858d10ee091c04b914708f211fc348865d110d0c8e6fa88790d7603d441681ad03b2075c245832310ee05cc18b88870c9648bc77580970ad64882191cdf510f203d441681ad0646025c8a340f5832612b444480f508f23bb2256c0f508f2064c104887d090e11ec44788870d7e163432e8690841302f42c7922081eb20a443b81931bea21e41388805036236044448323012e37d443c81b10d7612ec3ce813d03a607546c780f504122152191c1931bea21e4910856b0b1a223c3298eea832707640e981930d360c8c416881b095a0b0443944ad8cfe37d443c8839095a363c444483983b2074c6718bf5054631ea33fc1d903a619fa40dc69b064620b440d8eaf1111206e0c9869b064620b48e9887d08f211ec44387db8cba1e52191c19303b2074c160869b1bea21e40d6888d0d7221cc3ed83230eaa1e7c79688891b961a6c796888908f2122423f887d110e064c34d865d0b2e1a2a34dc1931bea21e4447869b105a06b440d887310721d343a2883b110e05cc43b8f9f05ef0a9417b483b9bea21e40d688390e9e1f2c3aa874b0ea21cf43ed81d502b61214328884108b20a9420791b91bda21d47af88828d37064c0ec81d30d3619fe173867f0fb737d43ed88788d37223c4468df510f240f434d882910ee194c6fa88790d721d3c3e5867b08f23a7441d8888903715340c9c88d0326184c44785f71bea21e40ec81d510e6206c44486c71d3a20b40d688390e9a1d3c3a287cb1082221c0b9848f10ee130c7cf8277033a494443a4841890a242a40dcdf510f2223c43985f7036a206c416882910ee194c41c874f0f9637bc23c883b88fa121c443887d02d202f474a48399bea21e40ec81d51b9a0b9c1748e1b10e920a60ec81d711ed206e6fa88791d82223a3edc2ef10a9064e40d882d111a1f6c6fa887903b2074c0eb8e1f053a064c12385970d121a1443e882309862222411c4891dc5206e40d829c903f165c05e92209037074c0eb80b1048e1a2470c47db911a206c44487db036e20b23edc1d903ae066c8e188771bea21e435c8159037e20147188bad08fe3a3443e88870eaa19743ed90c30ef63b44440481b9bea0714139469b83a6075c2b58571048e02f443e467f857621ca2a6c1d903a60b0225ac65d223d105e34d82ce85ef07640e98c8117f50b366208bfb040a2dd20b9c173096909ae0ec81d71c3d064e35c8097016a099c43e882d10ee064c0ac87371cce1234447419390fa222441688770912451a0afc5b104c505763118ded0cfe2d448c18b55026e057436486391616052c0db8ec1140905763098aab0c1e17dc3118ded0cfe2d448c18b550d66105c09b844906ae249c32382e706020be45298b0b15b634ec0da83230eaa1e7c37c877b05ee2d4c0ae90d506ca2d3c7b78ed7140a2a146bf826b00ca33f44d5415d8e9e1f2c3a687450ea21cf439c89290a9a361457b82770ca60c2c0ae815f055e33c433b819309f2077430c81f105990bde58586b3036a0c8c3a987c10eaa1dec311813708920d5c40d8b311ea22d3c83d82f71356099c542481b802206d449385391b2a39842068a85169e166c072826306ca354c357467f8d8e419c8d642f781a609241ab87171dae1df439887571b2634d456d8b0b05ee1bda33ec67f0d2e19f240cc0112302377a40bc5b721ed202e01c84fb1fb51f76008860b0d52369483c4787836a16742064711969627ec2428b4289bf146427982070a7d02ee01c80ba89af218c436857110e1036e310853081771e1c1a440218022036c07180df034a068c36285ab004202ec27585ed0bca17bc08d8025034a49046bf8661085d02ee01080bb09ae137a332caa11b1e2a3a330c04100f5192635a86490641137e09485ab0d8a0c0417f819f0346137c2eb82450305137e00885ab01b6038c31a8dc10a9215042a2836d080a158c8d891c90cba47b4007835509be162e388866506e62df226fc8611132245448688df1b16247226bc011017600842d586c501b6069482385490a82) (q (ReplayFast.packedGroup 6 0x55217ecdf512121acc329885d01ea09240e981d503ae0bf4123856b1f6a1f843a58ebf11e605a424d8c3b17ea482410382730ba2337a17ec0f5012e02c444b880e8373034c05081b911ba21444ab8ee31cfa1d34438847905fa025c0c542fd8d7603d40ec81d503ae07bc69b8b9517322e6c0f6824d060e231430b87a483df1aec07a80b11d9a209a0dcc0d30d6a0bdc3a787cb03de06e404b82fd017a02c4190854d8e6e03d222dc1d303aa367a190c47908fa121c79a892685fb025c07a8849090e20f405a8f0d0ff906e606986b505ee1d3c3e581ef0ea61f0407a81d303ae091c2b581b91092121c41e858f1f7e21320dcc6b505ee1d3c3e5882503dd062607a8249105621a4243818910c606e4104827285ef07640ea83211cfa0b9c17e886883df1ad406980a101ea074c0eb81ef0cf615ac12380971dc62124058873683df194c77188d682ab3eac13940d3814237d407a81c901a6116c2a6819502b2055c0aa88c710b61fdc46b8e9709161d343a78daf0f960bdc34e864f04aa094c0f681ef044e22c439488450db6047c44942f78d6a07640e982f70cf115366fa80a101a6116c2a687550fc23a5c47d87930e0e1e647b7454d9bea0284069845b0e1615343a2874d0fb23a5c3c9c1d303ae231c47d86530d663e5442b84e88a9b1e7c6fa80a101a6116c2a68f6f11f5153638581d903a6075c74b874f0f96153446b848b1f2a025c123856b206e0bde2fb82c111260ab417b8bdc8a9b3a5c3a787cb1f3e03d432986b503a6075c0b9848b091a24b42a686770ad6091c04b80b50e6f3c34410454d82e6122c0ea854d114a09dc8dc88be8a9b17dc2a6445b81a637d40508faf08b603d41248ea304e5116e7d78df508f2116c329873702e6217239bc47902ee37d407a81d309b207540eb84c309221b2c2b5924f10de30dc5f88c5b120623cc12682070e0b1ac443046cb81ea09240e981d72006091a261d0a1109d116e23c8df501ea074c0ea88c711b6216c0d6859f1d1a1d543a58d3d11aa1244466921f0ae230fc5fc820722750c8e2e8824685bb1b2c736817284d7074c0ea81d7048e17442c78c2b10c505ce74b874f0f961ad40ac81d303ae3ed442b873681a7028446e80d31bea24240b98ee312ad05ce069817302fa09c40ac8df51212074c26c84e703ae256c35c8e8d0e6e1d5404b874b048e16647a2914512a105f607a8df504923ebc1394173803a139c09589571992335419183b8825737d4771890881a705646fa8909035a11e40b988c50256255c23f848912a224cc0be80d3127d05f61d28cc8825707640ea84bf033a09aa069c0f501a616940ec81d51e0e3d6c3be812b0eae212c16e41739bea24240d6887101ea07540f682ed186e0c7c3a68daf1cb224fc0b9845b12a211fc0be445b874a24cc244817d8386255a0b9c47902fa25441d28933091205ca0bec47908fe05ce25f8956814337d40ec81d702e60c5c18a88650c961a8c0a9819b02ce1c144848871118a254442882ed035a02840be84c308b505f63c987571a6a450c4ab8bb112b5028607a870510e2219446281ed1bea242417681d903ae0c540b3885102a60c0c0e980a1048e025c0be44c388f211fc261895682fb06b40e981d503ae0c7c6128bcf187e1d546f284f90e161c9c6aa817c81430c0c382887110ca23140ec81d7062a059c428839d01ea07b46fa81d303aa09146128bcf172a379437284d909ce00cc0508599126609c404e8826814303d412481d503ae0efc2c7827301d23fdc050807f184d1c166fa80f5105e1c140f68846905f07640eb831502ce0c5c325886502e6074c45988bd105e20c2382c1d503a62f3c0ec8c2d1bea211c1508704908f07640eb831502ce0c5c325817303a62174433882b105f06b4242922f10ae3baa382cdf502e607640eb83170c960c540b381d303361a8c3828835105e211c176886b0c9217dc160486b88f211f426188488e0b00440ea81d3179e075c61281d9062a068c18b86ab0c9605cc1818df509d6136427384e10e0a30fc4358c3b10de23cc43988e5236230dc1cf840911d521ce1ed83df186e30d46f28dc703e521be0d68eea90d707640eb831503360c5c351817310d51c160ec81d7062a066c18b86a302e61c14435c47909161214261894a8e0b074c6fa817303b2075c18a856b048e025c0a9870511e61ad439b470583a637d40ec81d7062e0c542b58247012e068c35580f5245e21ac3828daf0f16396469e88eb073a1022435c09702a605f41d880fd1bd121960ec81d503ae0c5c18a86a91b1921866e78f6c837702f40dd8f1a831311e423e848710ce218c0b4818890af15ac828485583a607540eb8c25040a2f5a429c599048d213e0e984d909ce075c2cc9113048d212e173831e85fb0bb470d88be857707640e982fd0575211617881d903aa386a421c85705da224241dc137235d129e35b859d1ca63e620dec34d07d903d625380f5037a099c400481b83b207540eb8c7918ba206c61c41bd837a129c07a826510b906f60de81b3094e03d425686bb10863b8c73e883b10c9210e134886c90771d4c3e087550ef61be423c859d245a3b3c8cc8edf19fa41ec2e383d300ca0d5c2998399121906f625381bd10d1206e18282c9860e0b241658dd8894f03d413484a6902b1b148e046178c2e0b92403c6b51f6a) (ReplayFast.packedGroup 6 0x75c0408e1f025623340ac883c825707640eb80811c3e07bc35d819503a6063c07491131d963b8c123809d07a6163409541ef918e056441a418f831e003c07a81d903a607540f78159060a20d43fe8bdd185a09c4126884d1056080c103840c83df07640eb80811c3e20cc41188c6838b07540e98bcf03b230b4040866d0392075c1df8597048e30fc05a855309f21fc42bc8109006e1ecc36a412b836a04ac07a417d895e3c42095c84d0b3e454a075c1d52371003e6fa80f50492074c0ea81d701d620d442e88fb035e003c139817d120623942cf8489207e397c299856b179a091c07e8b6a801f217404080f503a6075c00786bf04e216344078247012e3c0c47585ab2382465c46f806b16d503ae07580f503a607540eb8c2517ae0714424886902b206b41018207063e1d343a987450f8204ac18689530d2e36520e2c1d703a62f5c0ec8c5103aa309407a8249025609cc0be818910aa080c1038b6918aa318407e863b1732319401981b985463f2a0c4c82b1046218a0bec173010104ae0eb81d317ae076462880810cda16ec138858d048e318c88984f9077e131c3db87b90ec61c8c09582a103bd04ae0eb81d317ae07546128017001e21541038b6918c201ec8ea837121323162075c1d903ae020470f88d703b2075c0408e1f106604ac46380f5049209cc0ec81d70102387c42d80f5101a031c41981af03a61afc2c68247012e3c0c46885ab02fa093c0f688b103121d5437c885501d506260ec81d51a6a0b9c70d417d81ea2034063872f0df203ac8e087f8825707640eb80811c3e231c07a827111b6216c09588cd02e7165c365412b8b3e06bc2448dcb207e363c3cb820b04a1034e73e919d104102861748c6e810302846fa80f502fa0204069885d10e2216c13886cb0ca621b42b58ec910e237d442e830710d206240da8eea81a702040be80d3014237d4095817304e203d4365856b0372231c481859f0d6207142428dd11ed9071607483bf11e6071447d848b035e43a43868fe700621bbc3b841c5838a124425f41b98d9615ac1df81b921423a5c3a787cb0e9a1d140d686b5066a03d40e488d712a6201c3298f9f1dde167c89d84850cee17842aa8fe70a6e14d436e41b99d2e1d4c3e0874f0f961ad41df81d709d2122c328865311b623540c987d5092e317a0b9cdf5025602040be80f5121209c4365895b0ad63b22095c08102fa04ac428815589623862095c17d010202d4069839d014237d413886cb0ad604ac0dc832102aa231c46a88d70ca206d417e8eea82ab06e413886cb0ad6136427081550a6640247a1847902e61ad489482f682e703d448188f30b3e1c120aac653037209c4365856b02e605540f78f3d1dd5055607a890311f623cc46f859f0d62055429c886083df03d435a81b505ee254c48a87530b3e14e43e0913e82e707540e98079185504ae6fa82710d9615ac07a8835109a0c1c2cf8829109102060be80a11bea03d412481d303aa075c13982090b1e091c04b81ef010220d442887fd0d6a031c0d883250eaa1be407580650fc615246154081814203d41248df504e605f410481ef03a6075c2c78247012e16ec1df80d30762020441380c7025605cc075885508b63f9c6a284c682e737d448481d903a604f43a9831f05ce0bbc15c88ae8257020407a82491bea09cc7d7895708fe04aa040cdf5014203d4124827302fa08240f781d303aa0204407817300ca01ac615854911bd05ce07a880f018e231c0ac83b103a609240eb82730b1e091c04b80eb0de61c1c3e5923d0f2611e479240819bea0ec405080f5049209cc0be820903de074c0eb858f048e025c1df80d31d2e48bc3aa86f902e6203406380eb10aa15540408fe71a92089a0b9ce970e9a1d143aa86f9245e37d41d8833501ea07240b982dd1f3e3bbc24580811fce2084084876d018e03ac03480670da907be6fa885d10e2216c415817305ba122c434417d81a602846fa80f502fa07bc42e887110b6219c43186b5090205cc415826b100206c47c483cb1d9909ae0e984d909ce075c13880b110a507be0f780f5049237d4139826b09ae034a135cdf501ea24cc47288130d6a46747668755012e1be413580650f2107be06980a11bea07bc4728271098507be069827109b2139c2cc81ee82fb034c6fa81d309b2139c0eb817d10ba2424472854d04e2240c2cc8571048e03f43c3454d9bea239442e80f5049209cc26bc1d303aa30e45f98207040a335c5b885d11fbe33641e18cb482fb034c05084d909ce05f42cc84c309ae3362261cdf501ea092413981d303ae13642738599048e02c426181ef12662334496883d091605ca0f7c1d303aa336461c8bf3079608145d280fd16e105f613881d303ae07bc1239113211205f20f7c0a101a609c40f785d103a62fcc0ea84ab99ae081c61c41ef83a6075c438885b10c6200435a919d0e9e1f2c0f782470ad63ed41e48ba483df200407a80971d9905f60e981d704e2091c04b911302fa07bc4ab417d812e03d435a854d1dc6121c766881281a705f4069432183a6136427381d7016209c4190417d82fa0c1e0e984d909ce075c138830701620c8612384ab0b310c1e1388ea509850bf646e847d11a906e60b4849f2411034e06980a11bea06e44848835118e23ec17e815581ea092423c847d090e23cc47281690412))) (q (q (ReplayFast.packedGroup 6 0x171a0a9c1530c960c7236ac6b5228d1b2e2438ee28d33197485346919fde35d233ec0bd19d519ee0db875d1d2919e635b85c68cef01940a64675818e15ca2d2c4850b4909562b7859f036614dc06387550e9a1be46d780f301e2374c12a8029070a083403e85190dcd195613c814880c3018484046278a8e150c135461b813a3672127c195032e093a30bc1b71bc6060a2ffc0e3004917c624d8f348b4b056c72790af2165168e0ad81af1e9515ce0d98e468887110c7b28627052915561348ff08a9b1ac42b88f6c8a6f121c93345358a4e469a008c0110bfd1476008925a89db004488e44eb8022439a274c0112419139e00891d689af00448fe44c380224792260c01123d912d600891de894300448f944918022485a22dc0111e39105e0088da4876300448c04321802246f2184c01123990c1e00891c8860b004476942fd802239ca17bc01120fd0ba6008907685bb004484342cb80223e8a06ac01101a90b260088f90858f00447c142bb80222ee2055c01101550a8e0088732850b004470e427f80221f4a13ec0111b8504e6008813884f300446a0402580220092135c01109d909468598ee70cf9007e240859d0ae21ac4328801f0fc219d2127c7510e9a1cf43a28416849b17c422f841e849700446ad85652419089e01b8fce844300dc0dc421f8e5a3652104c5ab1029074608485e103a107d603c8fdc83df12c474241c9806a0d12040c4d5010107160d88326831f1ad48ce41898cba33ba096c12d04f105ce0648ea882c30bcc1424123826637ea076c089241d03ae1eb921081a71aec8bb40cf8022092407a8e2881974184219409f836603b2040c4dd21d500760e7872a801f004427584e109b203ac2738081013e1afc007858d1b3646c400e8189013d0076075809f001e020407a81d3003a139c0eb83b91d5a09c42c6826f048e025c065812301a6204c06788e481a7034c07a816108f63b8c475412381ea23cc40e80cf8d763b32065c081001e139c075801d07723ab40658123019e3abc4a54123801e02047578938819f0e7c664409f819e003c04f80b102e6048c42c417383aa30e40e98bf3001e033c05881d303ae091c2b5809f038a080c103812301ea22cc461859f1009048e007808103b2075431282e5096634da04fc0d301ea063c10f80cf01d2003c0bb808103b2074c0ea80b1024607b46168bcf172a09dc04f84fd0c163102091c00f019e02c40e981d7048e15ac16281c501ea2174436859f02460ba40b9418f838a033c069800f010203d40ec81d503ae309462881ed05960b1c42e886d207a063c2cf86b90e9a3ab43d2865710cd071613680cf819e02041e0800e81d7003c40f808081a707640eb80811c3e034c40681c504de03ac46341c583ae07640408e1f0392025c07a80d3101a031c46d8fbb038907260ec81d70102387c069880d01ea074c123856b0b1a236c2cf919f038b37d446340d383b2075c0408e1f001e034c0ec81d70102387c13688c7001e3cf4771418f802202040e981d7001e02c4123859709d6136427384e1193e46c42509208831316ac0078081096606dc7aa818682e70b9c0ec81d30572210a095c1b10de204f46d787531be61a6419340cb819624b2075c081001e07640eb8e1f01d604f43a9885b025634d4069412b83b2075417382ed1c3622c2075c1d7010203d40e9858d048e025c77b40d39d5e235a065cf2d0101003e07a8249001e034c065827281a7034c007c0811cce003a069c081001e1b040e981d70b1a091c7589112819f03d4124827281970204260800e809f0bb46c7400f83b2075c0408e1f03a603ac027800f116220c406588b30d76033c35f858d048e025c8a3847908fe1a4432e88bc819f22cc040882302e622d2065c1d903ae020470f88b1106205640f780f504da09bc40488c30d6e216477884bb24922eb423c88bd096a22d2007c04f03de003c0ec81d70102387c07a81d303aa04ac41980d30196231c136826f101a236c42d922903da452c3d640cb83b2075c0408e1f01ea032c0f6885a819707640eb80811c3e03d44118189119a031c06780cb0389034e0ec81d70102387c419804f001e03d40e981d50d32167c2d2824d11b62344137858d04e2231c12380d3012e444c3aa83bf0e161f548368c37074a2352095c1d5025630e20c4ce7d1b620952095c00f01ea088402781ef010219b40ec81d30392093412581f5031e2f7411382090d7639f43a681890256056418483bf0b2e1fcc3d28c7f0c3213e46b941899cfa1d343a280f503ea07b4040830b0caa093c2cb8188849f1aec0ec81d317ba020433681c903ae091c63f809709f220ac3fa9147091235ca113c0f503da07bc137886d0d6e206a104c0f503da21720c7c0f503da092c126830504ee0b2435d818f04de21720f7c1b5036606bc41a826d0ff9063e35d86b712060aec455404f81d622fc00780f503b2075c0408e1f11ae087c424818f03de08843fd866d03a607240ea824510d207b46168bcf187e09fc13e827709f222940278b6501fa444c4108e41077e23ec6b982ed0b463332027c4f901ea07b40e48213005a079438c871d0d9e133c3d980cf009e168c30d85731b261cc428e41ef81ea07545ca81ed10d1063e04080f503a6075c04b82470ad6165c2c6892d12a602742cf882104da3b1c47d412b83b2) (ReplayFast.packedGroup 6 0x306c5ea8c1d181e2f9428d832789ea15440e842a9839a346c6988bc7192213f408488e8839b00dc27c81e50e3e1eec27c8d231f9a32220e5c051021600dc0e584371a2e13e40f287190efe3f4420885df190d072e028803702160ccc0d484f903ca23a438c87ad1739014660680510351041e0e68be1020e072a0e7c30f048d073660682ad19a1072e66e81cb055a0d620e5c2ad181d041e66d82ad020d06a65e183370352344460484fd021623a20d4c07f066e10dc0838d2f039600cc08585df0f09041606c8e03028a04ac7ef83d507c2108491b8427020a2edc68b8d191a26329427a82ab0062368a082c0d9020a380a092c5ef0529041e60b805180a23012082c33501b2015c8dc8fdf02560f842108427002a012437f81cd020a34346918bc5086e042c03f80310d9e1b5c37e86d9024a3f44208829b191e176414a410581b2015c7ef838f025606a407f81c10a0a05148dc81cd066a1bfc1f08421246e109c029801500920efc0e78c47194e34846838bbf0556154427a851b00fe00c415482730b7615d43d887b50ece133c36787bb0742176c2ee8105020e17f41fa83f30ce10aa615c826904c608a42a5823709ba304414c87fc839f177c1c780ff028a07047ef812b07aa0f8491b84270a0a0ae406c805700a6005400b8049077e0734193855109ea073c28a854b237246342dd85d51bbe15d419087b50ad21eec11b82a90bf648cc8414327866a2f0c65682ab021601fc0189011200d073e0e685df066a0ae42a884f50a3e133c2dd87c90a9609cc8dc84dd04c608a42fd8299046e420a0e6c1cb039a073c5e98237185104ae06c807102550ae62e790dc82fb158c1de412b81b2015402986ff057217542e7812b028a46bc0be842d0c6a11b419387fa88db0e3c09581450082398a193c46d0d5d05f631d812b8572173c2ea85d1071e46b406c805700aa005400b86ff1fbe141441d91b90a82052c0e081b704d205f419384c11bbe03a4321812b0bce0a643098e6917561bac18e8c491952080c60943278b9e174435486310c3e0c842168521083e0eac2b4412b8dfe20ec2e785d51bbe03a432185e70532184c7348bab0dd6262c5528ab514ea2a740958a8882fb05f413e4173a2ce0c9a095c12b02e514862b3823907d50ae61c791ad01b2015c02a8053002a1bfc28280410a9645a441d91b909ba148434c827304c608a411b829917560ae45f986eb1872080c64c46eb9442286c2268a228a43148426e863b0602051431e842d04e6482c20f846d1cc51a660e0814a814701fc0bd803101461bac000451f8aa20cd427a85df0fe50aa60748231064103a615486ae81b303a406c4471831a420a089cbc11d1e36da074c1131fbe0e3c330882708e220c473485250a2a03a437f923708420f841ea851f1819014608583350aa230645c98bd300fe00c42ef84f500a1147e1ac833518162e446048c0717a2177c27a8031203a15440e68ee486b30cd460c8b93182e30445e985df09ea01fc018855106b1044e40f80d980820e3c41384710dfe20ec7ef86611062137426d80d90d7a10b405a869881b314948dc86ff1076138426e81bf0226050c21688250a3e03647c6880e8a3f050c37f883b037e147c6bd87368a3f147c27084dd108e045c20e83151085211e06a8025083e029c25083ad0129044e0df8112908b2a542268a8e906b0c043648642903f01041c788270a4a46e47ef866108e220c426e881f092e20d40a181bf09c203ec422882b034d211628f88439bb6370241ac1bf029604c414a87fd98f232643fe8cda8e6f03ec0d346998b2e1a6439b83ea82274634216814b0226107c0d08279075a11d2238c831104e149428f84e109ba0e3c3308041037e3f7c2128427237218ec305814b034204c413c8d5b052a11c47958dda90670a9c1508c7088e30eb423848318c260e3c3308041104e138429284dd037e0bfc8dc8fc3231a09e4098822f05320af2417c48b08fa27e2415c16f105305ac0124827871e19842829008904b063421648218a0a0e3c8f580411025207e2578fde903b02441dd481b8a02493a095c2ed03da04aa40ac19f1c99204e8f091968abb38242ae83e8901f107c06784a1034d203609b814a9013033c131405f80be38da2fac1190bea4052403c4ff1c292016064859d1e2d20061568f2084ff09fc20347fd89fa00dc7ed41df89f2077a3fdc5ed1a011fe619086428e1b283c38647f789e20d223fac0571d691fce2678d668fe3137426a854a8fc71c6c36990008fb3095c12347d587c24232370c02d040a1b823dbc4fb0f6d1f4e6db842e8f8700b41028fec8a7f407c29f47b980ae40ba3dbc2a51c5d0c7618e848b08fa2752381c0390e061d623d6c77f1fa11e4e292854a8e6f1cdc1de479188fa26fa3c3c03919251dc613182728edb081c7dc47378036107a399cd6300721c0a398c43f03311cbe01b87c28e5b443c4f3472b961611f4588472394b211f4529470d8e16282c23e8a048e1711fc2458b548e0b1b6c55846f3863a2b02011c0230bad0b9617182e505e20a5a218c463086116be35686a70b6616bc222c4450c851bbe2e991dc8b2316042c883208dcf023c36ec14522c918462438d8e888b1844301826a8887110c09d84448db74394556848115710c764eb8485157109563a987c10d62167c7608fbf04aa)) (q (ReplayFast.packedGroup 6 0x305247fc2a118f123ee6728c4c91ef089c5f948f39dba32d2477c0cf02bd14665f98519187123ae42980ca8bc317845f144db89b637fc0af466b8cd61042474c8eb11d2363c0648a928b4b275c55c8a990b4a2b02476c6510b4523ae4748fa1153215cc54d48e99302363c4c348e581020a62457c583115d1a6634c818291bf1a9c131436f8b6e0dba46ed0211a9d236e0ad845691b30d7c1d3826a833b06840ce44618866118421748d78c2610ca46acff90e2d234e363922481b707e406d453f89e614fa468d25d118d233e7478bc088bb10bc2198e2d08ba4122466d1071197045408881a688c3118420f45638d7220e22afc55f0ac63702374cbfd0dd22e4a320c6bd0c8120ce44385eb1065232601f8e0f1cf6144432248c78c164802260c55f0981133e2af85b3099d231624b8f709187108c8d448c191322fda45fcbeb110e498226fc4df09e6407a45ec2bb22a122ee81c8fe90b66375a2f1d1cb0bc5104e4d98a1f144a104c511441b883610ba45cc4d11ff5225e31c8896916f164c1fa48b5891227fa459c8a9080d22c634e8eea8d1f1af41fa46298d7a1a3a23ac4b7094211d404a8628915f164c43948ad8e2e0e42455c30f1ffe0a62164c6250591157626d84d309c61572454c4db09a6152a452d0cb019518fe35486a30c7d228621784330196107c24c840690e71af4439489f85ee102a44ec50b07ae3f7244dc4e3246122661508c7c912f18cc92e84e8833b06740c140e98d8a03a22d1c47f0b450b9609a82e48923003c248427f8ab209fa385c4890e151536240854c8103138c04048219042005a159c5eb056522561c691f8827704ec6004893801e09aa448c55b22051a6e2ce869a8aaf06bc85f4185836e061216fc55722f90b2616f82c88e5f353c38b45198a321cba447c589001e0c141428530911b35940fc90d087ab0efc1ea428382d60a0a445c1b71c22042a3dac00f0f6922267f1842e8dcf022c373449b885e10cc24d841e910f03647d943bd87d20ef4442c49707dd0b86588848b13cd04e617082df027113ae25b8461085d004600886428507003c141831a888b150436284eb0889220e1b98ca29103006c0b79058889704dc225428384620a0c18c47b5850a1ed235fc3b10d7d21f6047823490f710ac7c69068849b09342194879890e12244f945b18b621aba43bc321230521d661c8bf3040a2dc2439c3210db21a0435745db8bb60a6200ec01d04d51a660b4869890e305bc3c046998d5e059c34c486f99b22e941e88cb490b7084410a8b608417216c5f48bcf04162fda42dc85b0422080c61e486590ca21b60b582ca86f72dc41bd8cc08baf33041b98cb48b53175c2d385a909d121ae3288648909b1b142e7863501d110c635785ed08622132417c6a30d56175a19ac03d066a0092388c711105e27fc23f8b4690d3293c525848b136d216e618820719391bbe23d8489137d161e243885a8afb161c2be85d30ba20c841fa86810ddd219e18d816b024a0c5a432c17102de19aa431c42707212076250881c8a7713c482a853a90c3120c23f8b3290bb298c24189c090b712344e041ed948a07b453f444b8896383413548598a163f7242bc00f00221a32345c60b0d152156352902890a73e342174851812212841de484f87b242320f6c1ed15a521362b1866a909709e40a54849a13e2ff22f0c5e1183118be5c5820f182d0506317814105c60ac4641484399ce32ec3db8c7e90632ccc59b89f50916209e5998ee315f50936126842e8d7f1afc346481f8bca17bc16041d18a320dfc0e8480f8a42388a3fec1a50fe7067c0a547c98aee05223dac56904d5106e20d84b68cc7199c33186268f630d3421747ad8a4a017c199478589f613fc8a48c228f0717942f6842e8eff1ab435386428e6b148c70645db8d5e36142ed46fd97160e0467c433584f20cd236cc3210c7d1b5e24591208d9f19a48514699a4ba19aa1d4c3a9081119c6030836c8c5b017c0fd462b8a421aba314d0c90049178e29682008887063422145dd8ab2176e331826a8b633c2c315826a8acf122c4e8455197ce0dfc5ef45218c5a18a4135451f8986128423a451b849203d42da85b1099f13a461044c18ac61aba236c4270c89104631986390d5d0fce5b883f319ad0fd6190864087e70df466043d58af633b21d1c3590d520e8a16dc5ef05b6497413543598c1a0cde35e868c866b05ac0d343338402116c09c81a6864f068c0cf818683031aa4351864082ff06040bf81a6855306dc3c04283851e09aa113c2ad19b500be279802f200107462789030839f05140a190f4839b40cc32285090641072e22d81a68353014c85e412b875e0252087c4c302f9042e13c8d68820f116c0c34105846215a206cc2a705563062028c4e90ff100766c883bc802f036402b8055002a005c00980490dfe3f7c282812b084e48dc21083e1092e12c41ea8105033605d40288de1046e0a6c00e82b10295007618183171aa2198c1358515020e34846918c8909ea178400e8333064e31a42a981d0803b340c00e8c66820f042c0838c75197e154482b84f5198d041e0878107191e13d42ef801d18a5043e0838c768217331464681078bc6043c14187350f063f42028c6ff039e041c0e581cd00a2042c0d48d04821713e40858226839b301c0e68d0e83970c0c19981cb0552) (ReplayFast.packedGroup 6 0x248a070c5b701ca038246ac59f21a5231603b887780e60092341c1b3130119960d990c48bbb177418d451f91723f8428f44839c16053403b82fc88ef232c1484327a1b6120a119c129008e091411983270a16062c0ce83df1fba35fa193c0470486091423b832701d6028a2fac7ff22010c9e23b8047046608ec007850b0b2e160c1aa800d0bea21dc3ca87f10d2a1974139841f064e06948d745f5885a11de0238233048623dc17f800f0a160b9c23c83df084219947ee8355001217d40759179096e448c45c855908ee0dac1bd45f5808e142c2c18683118a21da18ec31d156d0c9e3c985cb04c508ce11d8245008e142c19380eb069a448c2cc88b90ab208cc0c58313084209cc0af8dc111aa0a5e17c8dfe8467011c2858327069a16641a882ff0476090c14b842d0dc22f0408c85f5046609ca14bc50b0b32156444d80eb219212dc81a82970dc331e466d822117e5104e47b8412864f0c9c139441397e62dc466d86e118710c9e00783270fba18a2193c2ff008e090c2cb850b0b06003c1908eb70b6e23dc12f8479048a15ac61085331fbe37a479788750825028e47b8ba519aa028c66440bf864e02fa44bc897138626d433f89ba8cc3015c33043c985ee1022018c031006e2e4a051c3c901451b8627e86e0914b44c44524945a02a137480c492b81be102a484c2ad19790ea601280df0751241e4858bec9207003c80684e6896b12d47b1448396ae120c5ad48d1852217cc18d48c58b96370244bc95f12ea25f44bd89731d3625da315ccdb054a31e22f6c4f31e0235d2214c0a9077702dc0124369815202dc0db865485c321e417043638966062a189c1a3033e060a16fc18d085d07fe81a8f2b077503fe4d9809d12d9038618986ae808f37d407f81ff06e2011c34a858a808f07fc1b8824501fe08ec1218b7705be011c8ac8272808f248c28d826301c20da409d804710110b7e5bb827f85f234ea0ffc00f01fe18ac0ff824310ea21ea0ffc2df0c7a140431d87930726189c38b81ff06c60d742f6827f085118ae07f823b048609142b582f922b20e6c139862b1a761c5666b8b7117e61c5466048919b1e28621b1cd3b06c638aa2ffc4b11e1d037e06f85fe90bb2e341028c4e8ddf1bbc42e46a78d4e14c2276c52d09d91a5628089108c57248c34a427f8a4636d4280825f1c5618ac20483db04fd18ae69d81ff0c5521ee65a8ff517e50c4e0d38313121d219649182728f8f2024139476d84262dc234acc2b125519ae34a827288d311a48a145b18d4a16c22d2c6db1581155e32f91c488d70a540988148822f045c23540ff81fe05147cd4535813a03ba293c59d1b8911a63e385c281ff0be417f80fe88bf240c5fe40ff81fe05140a1800f08be11a407d863b0c7218cc300860b19ee225c17481a724ba14d429388650cd511a607f845f001e08ec1228df504e623a42c2863b028a050c1b88cf708d234ec21189230a5737b481c445f81fe0dc40a2814304860914238843308be03ec03a8071092214ac280854b0e6a1fc44548853114114ae1b8800f19ee14ac1749079096e0efc484445f81fe0dc42198479085e103c1218471028a019411d824505ce49144488df504e61a542ab863d0c6a14042a590dd211e1fc475b845f0d3216922abc37108f2103c0328cf70a56426c81c9079082a22e425885a481ff0bfc121887b04da03fc03a824500e2124403c82671f8215ac17388c50bee18ec31c860b0aae234407f80fb04860efc3b64557951e2a844e7855715491db630089290eda2fca462c47108662a3c8da8aa090f70bfc43d48c391e62fca44cc077004a2314461811a90f721ec44c88e98c72234244cc243127d21ee2c28597028a050c007823b04860914234849707b623a443d476d8eda2262474c3010c7609cc28d866b060631745d28cb517e6241c664487b848a003c0a181450b2e161423483db092e12c423c806504860b9c2178471081e37d42d2c2730b4a353c06988e888d310cc1f3842b0c7218cc274830104e649549058469235203947c0836510f5250e01b803917d91db61508c730eda30b2468c63311a111c6238842e8b631aa435685b092833e0469d89228d2b248c69d8694927f32d45f988f71e4124f672b8d3b07210d1e1a385749277268c24589629263195c2d14617802a3f4a263cf051262131a0a3c1470c2d24862908df8828f02dc0548279028d205640a8262898f3c1449041df898e35dc0ef45a9801e16a249cc6c5001e03a465c43c3996a33241e18cd8926f154c80543478ebe0d1a0f7c0bd03dd1e462458790926b17442bf81cc926709a438b4931846209aa497d193240d24b612082c2876b0ed425b492b92e228d4523867f149924a64658294924f1294349424b83ae092a338c5230ce104ae012812b04d5038e20580e31d69249662b8dc9173d248e2db80e504c5248677e826a91df12c4219449d8ba233b2119c23311dd113e24e844e923f189c2b085651ab5235646a83988bfb068c13145f991960a62264c5fd099217e2397c72f1c5524768dd8da720f5245e6558b6f04262faa48ac47d1f3a15cc3cb81950f16393a489ce2b072d2446291854a822b045418d490f91960a5a486c295031a307a485c2a118e519ae31c85e50cd5118e37c8cfc88bb032c22e417d87de0fa4231817c921332d47e4890386fe))))) (q (q (q (ReplayFast.packedGroup 6 0x152a03cc7851b7101d600785dc80e301e43708071037e01d40588490814b335c3b68bf280f301e407e80a482470c3c23b40fb89ea15e43af8d62815f2e340dc8b6c814b01e4052800f015e06fc32a40a38c16200a047c08f01270fd40aa408f9562159c5564079811e06fc79f800f01f601d404781bf04da01e40a58279014604c409b86130125029e1bf8cb48127093415e822f11c901e604781bf101a03ec049807900ea003c047823b037e052c0988123014609c417e855b014e231c300884707b610aa053c6450fe22282049c08f01f6232412380fb00f201d4007808f014606fc0a5813104f2024c89988bb19da428405385d7106105be1908fa481f7023c0df8184811f45640a1808f037e1cda047c12905fe456404781d301464194217816f022e01c403a84a1034610cc0df8e690a1a44cc25b86bd03e9023e8ac80fb028606fc0d382710146011c133915901f6091c00781bf011e05bc43e82cb21fe1594208885283eb10bc61091b70ff5076641389f510c22cc20a7c7dd066d02ce7538263124643f2053c60b049a0cda051c0a3016609c40a78079014e19120a7c1d9037e028c0a781330262003c15141d9837e028c0c2d137029d028e0c280fd030a01d403880a3037e12420c2c0a3016245620aac9db09122b02080ca9b1b1e2afa051c1bf01463aec36d40f786a209e206ac8d108d5028e05180b585fe3782051c0790146050c05980b505e20b0407b885901f603f40df80d481ef02cc16082f1028606fc1ef83e101f603561238267034e232c17940b584da09c403c80a7014602cc05a84af1fba216426884d30c7e215a05ac0a3001e050c17c80b501f60ba485084b6816b09c403c80a708f202cc1ef84a307c2003c03881bf048e03ec13381a703f6023c16588cb2106457c35340a78a0a0552051c075028602cc0df842d01460bc400780a70832035416580f7016a0b0207bc8711fc5029e059842d014e0b04059842d037e02d407d8f8c816b01e428980b5001e01d40df80d50596069c048824307d5029e0ec83351b6d028e059842d02860be48d6800f0146142c1a98693066a0c9c0c240a3816610b417c8de10286003c8d6807900ea01c40df827103ea055431f8795066a029c07b8419059603543c08091014503de0c68de1210601e418e8184814f03dc053916502023e340ba4185831a37840c24335837e107471082ca830b338c5fa822118f5040607b90f5066902ce2878427020205340fa8185016619ea0c2c2710a1e04040a6807902aa07d475281bf029604d409881a100ea109c21286130c1623246f8910708e6003c13c80a719aa2eac2fa415592222082080c4270e0a04040c281010e0a143c0aa8fdc820306fc309860105f20404395905d0e1a1cb647f8bf28e5704040a18705084e46b42128ded05f2184c305800f0e560c7466a472b884e10947d38f6b0e5505be0b7886c863b1bcc388844d06391cae21281bf1c42405c1654101801e1c140df8ebb0e5604020c2c18501663ec2395c1bf1f62010c05386548e1b03ec494470580f21b8675d81bf0db705240988133001e0a8c080468589721cb424486848daf25cc4bd857112f9046e0d2811b01bd1216242848b14c51a9e50c8ee314451a1e65e82a518e51a0e36b90fa88873d9422145a58ca22c92241c72b090e120a23ac4750b49161e03986548a3f1a9435344838e5611ec59444758e0a1b6c23d8abc888f1a0c54c40518b0e01444e24327864e1c345038a110902283218ac3151e5620a21fac487091a275a1f3ca911b1e2ab2028c48914d5008e02880230b1e251a011cdf507ea0914121805107ce174c2c685cd0ba209a4319860105f2111c213802323b23f04447402383163ebc1cc84110e2e192c61587ff136a257c4dc89c50362161c011444785f20dc41cd893d22be21ea1fac3e711d201421f3c051001e08cc2e985890afe174436c405180a2090c30982c2842332645f981138422335a04ac917012a2e241088b62812b08541078c1480a3025408985950b0a003c36483210c8e150c028419f8ffa098a04ac1130b1e09cc2ca8585048a08ec00783f5029a01dc0398095069a18042748627057637c41f3882d0a5e2364490826310a204540d280dd113102560a6807300ee16542c282450476108c1ed82fd0296066c0cf8095004a046c2f5851d0c4e0aec431852f04c50fd612183710c8a05341c7893e822737d400789350226182c08992010ab209cc28491231ab63f8412182450ad6003c1fa867b029a01dc039851f1a9e32643ff8bf319ae084444b41cd8ba207321fac1130a12448c13992010ab2356c7f088b90476108c2138d4f20260e6c2238d5f034a136a089c00f0226174c2c4857f0ba20fd2089c00f0226160c2c986bd0ff1044e121823b113611d4322918d0a8e3f84216843307121b8408a8f65022511d6122823b001e19148c6881b029a1eac24187fd00ee01cc23a468593de11ec4f644ed8c0a1a0434284ec86eb160c34388b6805f0dd401745b18b624352385cfeb12050c9e385832685e7023c45540db8b6a036a164c2f305911a4610686908f5b07543d6433383aa0cca017c213005d0b6e0ec82da911b223437b48578d7a215a083c073020d0ea62db836187520d844954947869a011a372c07d1faa1b941124115852a045414948dd91ba) (q (ReplayFast.packedGroup 6 0x293c5228487149516260db85d30b9a09142c685890afe003c19086990c021992353c1cf22491a862e78938849b09341199123082119ae0388996839706dc0e542e1826a35a2145c2e1161904e6006828b027119962c4857f0d8a174400786d885af010416b43c991b20f2232fc00f1115158e5488aaf154e158c4c1464b85fe0af2324c2ff1cf5159e27184448aab17542e785d1001e159c935840b007a068c12384930aa9038e2d58f8101c516f62de80c51d950e2628283888c7f097c75a462d80e2144a2eec40b002d0816102833189fe00ec0f087210ec60cc22dcc0bd218116ce8478646896b0f2c6b7442da48e09ca048c08d01221b7220fc70319690ba61b8919119ed0b5e02c838b00f505be16b862c829f182c0a7402b806e00ac5b14155801e160c280816f001e165c2c188c705d2003428085dd0c6a1af415c87f102aa1abc216865d096a107a144c4dd051208022d6c2d30565155e04680df07710ac61588bc089db1c8401b82ad2299135e00786da898f13dc40844a983aa13b20c8c05b0321105e1c68416849b1624126449f836a01c43324471853611c21a3c4f7068d124e00784c683ff35440ff44558a4624ba201c1db10650eee0d98f9d1e620da6328847d08a906ee24f81ba867b12a48c74339832a2eb204fc097013d00468478010863303cc6df86788613183c2a38644834b16cc20481a50fe616cc6eb84090602353c0108272856f37c45ff8568851f141c3c942839b22135a13ec05700f509e60388556816702cc246848713f502ce45a8b4a80bb3a9c491805d016508fe362864283eb0dc47fa418780e209ca0b3c0710045058e007836881cf01c48fa40bb89de1eba045c0710046007c0db926901ba0bfc7eb808b06e205dc0078e11010a039c08a8427016e195415b80730c12009408188ff01762ff208ac1b7001e3cbc68e88c51bd1039e042847901ba18cc2fb830105fe022c0db926900e2460c74e85ff0be2039a042c1b7001e061c0c58de9010a058c01e887681cf1a9c07480e7088e2a6454b8a9d221a2a6a073cee301ce2b044358ab881d307d455640dd801e06dc0a5814d00ee384413c408b811618ec06e87aa81cf0bb47718a8681bb003c0db808b0c76052c0a68077015209e2045c00f01160da4789808b811606dc9348e5701ba003c0db807710961dfc19e807104e608ac13140dd801e01dc039845b036e4592045c0710ffa0c0404580e504e5022e0db81a31d76380c038800f00ee007c93487fd23aa0bfc180863b1d3a022c31e8e0f0c6a0b9c03280c10a86151c073826104fa471421984792106040406e8a99130e124c56040dd9b1e15cc4c0408b81ba09ca00fc1b700e2003c0b39269003e0454045814924ca052c701863501d208fc2a386630a8601dc6e08283019e009406f86e70b72220211fc071036e059c731803d1c6503a6007854901d216ac2d6924501cd046e03b854a822b06dc17f8114803f06dc00f81158296022e0db800f1c66384405b8278803f007c03881b70dda050c9328167001e38cc7088e35016e061c18c82f30c7e108c08d401f836e1bb40b38e03001e007c1478e331c220eea00fc1b702ce060c00f863f0671007e0db816724721bb4832807124d20bfc14a830f060206346f680230c1218e42fb8183012e061c23c83710036040c13a814324ca022c0608e0300ca0b9c0bb8f69047e045481a864b24860c24863826904ba007c20180ef0dea1cf432f80bb22b5007e33586491342265c4ce801f133119ae07786f50e7a124c3358f5f16422c24589801f163919ae5638ac9159a007c568465f945a3d7c5304403936226444d189af135a1ae430e8f5f0b3a1a82184cd7d0cd508fe188822908220bcc20183908117059c00786bd0cbe3c540c1808b047e1a347bb841106120bca240c70514d6120452a470588f61c8a376c1b7001e0da471946e197fe21ca26fc033040e137a36dc82b17911a9634191748bf3080426e85f883fb1aa4352852d03f90e8e01183358c1a0cd41d14695801e1f72266c09709991a466f88bff0bc5049e67b909b0705000e001812685570aac399404d809a1a421c4c5230712152a2fac071071a46422eec5d10d2916c602b90628b5f13cc1098d7506fa1f8a2bcc4f30fc642b22b3c5cf125501ee038807a8ab7163c0234557a3b220821efc3df10b1125691f85c8820f2a2c7bf8a968163041c24a802301620d8a083c00f2312143c1b180bd016e109c6ac8e05036e041c6bf44e1955a1384557451384721dc219ac00f0669143612e87ac89c341044c144d9846e1f1a24ac3e306c512467028d7e890b14143c9447380661bb4825441d860e18fa20cc4d509a2417a20bc07107eb00fc8c843eb831a3e9c7b543db85fe184c8c6439f873e39da1bac6b10ae246ea1b2cdeb0eaa1be43bd8d1f01e10d562d7840a86a71a9424a4351a31a0cda19ac417066d004635e85910b02004218ec31d138229ac52f841509090c7618e848b08fe298420a8a66863b26f44e284150f210c3e006801500f50bce02980e685b30d942d841fd85b207f2174c50506a90b2e35e91170aae0cda160cd2d055a3052151c3e3008d09362858046845f2c0c4fe8b45245e2d320aac8a902aa14042e588b306423ada0facee3152106fe8a78bfc830b1a241ba40fb8aa603ea0aac4e109b2) (ReplayFast.packedGroup 6 0x3c7348605088a159c7a491b905321902104c2ff20e106a635e85910d5d05d63ff80c281db3dd411485fc80831c5c294840a802f082416b81a9008201c40768661016a005c1ef40ed8442109c020818b04fa0d3466c86bf174a33541e980c2808303f41108427084a143c10481a9002e09f4020800f04720b5c0e783e3069a0f6405e8661061e01ec0a280531c0637d423986ab01da05d46f382850ebe09ca239c2390a1e144c42a882f0a6203b43da8de702e90f8e1048221084e3ec404286a687bf30e45f98cd719822e941bc84de844301c410482d7016a06a400b82210cc2335c47b8cc106f21462110c209016a0dc40d48017001e2fcc66d88f70442146463c82d30bf108260d480170c8a1094104838b0a5508260d480170c8a41c47e38cc119ae0de428b41a984fa06a41c580711f02082414e41a9808206a4007827905ae133c40941a9808206a213ec04102ce227413e81a9835201ea13ec01702ce21641df83df113a0f8c020824319ae33245f984f308e609f48af4473974a1ffc23946bf884e1ffa28bccd717e6330464c8211054e00dc28b45f980e605140fd825d0dba12f42fc45198a32335a320c6130579181603891ce8bd300fc0a645c1829a003c3d5803d0215028650d8a351456028451845a791820dfc483457d82da21fa031c063205d132609a909c897b01cc03b882a890b2e1c1c28d248903170c6df853488df127c3ef89ee88ab237412b89408303182c0c042bb801e0aec3b6436b801e212c0e0827281f31af40c440ed88de34fc07640bf8902294c1b58a66810703e404180be880b1b0434484bc83c701142b640df81be0e3c8f840df83c6213c021850523d610142048455001e037a0f1c7d507c6005c120848519b60a6c66a8cd917e62dc4339802d03c61c7c3dd84c8827733643398cd481bf04ec06f4485848209e443a8525090a09a4842892c880b47ac202456d85fe383a18cc1b3063114be50c8a2512da395450f443d887a080c5f18bfd1016306221ecc2f1886202c627433380e2141c01f807b0f2643740298df508590b7616e860511350c9e31884c10e550a0e28380b50db5099e29780630665095613380ec83ef003c0b086410afa0d4a0b0c00f0ba21afa061c16105ce170450487e3097201c417c82ff060226e44ef89d113ce1e84061875114061cf400c90ef087a27243b889e282c326e46fa89e702c2277c1768c9882c31f8c6fa89e7137201c44b3816105de2744718847920e247c40c7c61304f210ca0b0d1b902c2170450487e3097237d44f3807112ce20f469a8d8f0b4e11e44fa8309243a282c1938255139207e40fb82831bc601dc25041618b8228243f184b91bea279c0618a03137201c44b38a010b3a10f44ef91b902c2063c0f589d113920bbc666443d8b822824500859d0fc6259c0d9812f0c3a0bb43d0840d0e6a1d4410690b6831f092403887e312ce06cc2e08a090d6e26e4500880513ea008c0648df513ce46e412b816113a20cbc1778a0b195a1cd462b81830ada01a43724161826a18942e08a090b3a1f8c25c89e70186280c03889670d6e47bc0b08a0b13c6063c32987550e9a1dec3d2843d20f5170613785c11402279c13885e90b4e1eb44fa45a78fc611342d38a028bd3170450085ab13ce1f8c17387d713ea11343c28a028b8309c44b387e313ce26e42f489f50a92170403287f31a6a1d346d7814d05f2277c8df87c68fe70b9c17691b30c4a277a2e0c0c90fc6170417382ef20e227422f4c0c900d6170422685e914051f8e0948a068faf09c43d6c02304111cd64b38a090d7220e450045e985ce169e00781370c4637b43d686c50c8640cc2f483070e6a15142d387d7101a1abc0e184c3140e0c9c77147c98a660e623e3c26913911eb65048129018720ec1ab807112ce04dc41f87ad140247dc4fa87c705ce0bfc17c85c91372274406189de8f8f1f1c3d1875700e2259c35c919c8f8f01c44b38a070c4638fc7708fa5064d1eb635c907b0efa1d5c8ce47858c4620f47d786c5140e1abc6c78ee1064e0ec48c2477184520b1449181eb1a763e5c41d8a028ebb066c3ae41d3807e0bfc0e9888a8bb7070409a906a861b1e5c3ce8745027a3bcc186436b890e298a164c1f7059105fe00782850bb504fe1b590f1027e05fa3b6c2f705e5152e281908f0a951dae00a923286c709141b1475f849203d415d47439cae1f2202fc05f040118a609a81ca8303060431447378e5a286a399cc2b0d3105fe0bf8fea8e57140c2f2826a8c3f174416ec61f0d02003c16e461fa43e22e430f46818d02356a30fc2dd0a06187c135470d8ed63f9234fc4ef1a8d19361bf87f68c3f15646ad458781fa1c2a13dc27b0c9a1d0a2a7c70d188510063d5836d816e197a167c0770215086e12f8dc084330db4200878083e320bc6bc40138d56490c20440098012004c2c341dd8b92437c83d4197806e408a0c1c1b12335059617f80dc822b3cbc0b28114825b37a40db81630305030e3a987c10ea21cf4392806b0a721ae42e18fa10b8e086c10c84f9032e030c34f854f03ba0b3c096827b03e108fe3f8861f047d1c8e3588f9286170564185470d972e0f4462647058046091a376c05920c5075e0eb891e835f122c0d78f6f1b5a48f2373c1c324d10d960d8859d01920d942e446db870624442c54699a2aa))) (q (q (ReplayFast.packedGroup 6 0x80c2a78e5703aa0cbc20d41ed88063f7c009807100ae0dc43f28ced19fe07b407f8bae84cf3f7c06c801319da151c2a18e09048d074e03b85570db903667ef80130fca33b400785071cd200fc324807303a600943fe81ed113e0edc06c41ed8c060cd488540d986b20ed43134057804645aa009c1ed0a06004c2fa8071001e3f7c03285330c76184c3008e69063209ac02b826714aa295c4b980d914a1015e300860b0c2618c431b863b0a06003c7ef8e25026a0b8c45e852500ae1fd412e85e309d218a433384c3096e4452133c26705d632846518beb00760dcc2278437194e06345d5426784ce263a135c7fd113d099e56f8add01b22b620f6c1ed05fe07b4038800f1fbe1ff417e8273093a24b41ed85070666090c0e9877f02aa01cc131852504ce0a24135918d221615a21edc2c303d90bf60f682c303da004c0078fdf048208dc0aa81c10cbe39040a5910b05f907b600985f500e201942998e6907b6101c7c088f7155a2abc4c18a710b3e07b2203caa71cd223da1edce691fbe01c4299843308f223dc270431980ca2ab4557898301b22a9c7c087fd081629c42cd81ed818e0c6206cc0c90b3a0c62009c1ed00ee004c01f8fdf0ffa1d7420383db01b210f45568a9f089a2aa431182a9026e44b4219443d83da0f6c01f82c287b701dc31b854b07b6003c0f680771152140c86e863722fe112c3c991b90fe200fc006829517562ab4554844d153d101e0f6807700261fc401f800d1fbe182c35e80d90c86463431287ef05860a5421e8a1c85bb22a42038f3705ba1af4310864283db0b9c03b8013888246e401f8fdf0026133c6508c33117e140c266917f110607b2267c013099a039a009d1b90fe200fc01e800d001601c40328c9901ce0bfc31d83010c7a18d412c825b052a1abc84181550026158a266d1b90fe209e44a084cd0c76140c3fe90dd04c5133601f800d00e2019445f82ff06020a548418562888300fc13c8e570f260be428188be86c70d34267424d849a37d4520424d849a0d8c2ff89c286c70d8c53684cd1d8229a2126c36314da01c44bd84cd14d206cc52b81750f3a1e8c09e8757049a270c04e84411d2e2902220c07112f609942208a16849b1334534836314da295c6fa8a41036e1844173824c86c713345348df514821aec285860b00e225ec3ca86930cba165c1b18a6514ae13944e144ad82ce12b2285c4cd14d212bc25989c3093229940ad8df51386295c038897b14821aec5d644cd8a1613322b2c533073513362668e9d138513369018f2d14da36ec2b284cd14c91596038897b14ae0274520922f14d913360388a571b7629044bd84cd1466422c13944cd813a1b52129cdaf099a094a071c71701c5158672b86908abb05643298dd88ab313e46994555812a1e4c5ed4545891a186a1e4c3c9113d14c687685348a53085410682d084fb305c76e8cf8817f06ac04e827c80a3014405f851986c6462a05fc0511d3a01441df85f1017d014628c850b00a1146679684790fb61bba28bc3010465142e23c91ac89bf3a5c8578ea0899f125c8fd44ad895e1f7434543398d660ce47bd4267866a0a3a0cec19d012e01c474e899f036e17c459284ad1602133c5958a3f00d603bc37887731c2202f405b8b0d073e2c5c13988dd01ca099c7c044cf9d3a28fc74e84ad160201c44cf806b033a17c45928097017a02dc1348b0d14f603bc37887731db22c5c2d5919716e112b60ce84ad0a9212a2256ce9d033a059454c808b048223da0f8c60b1af20ec40f844739b0e34e42a6419d9d3a11cc54c819d036e3f0a239c1b705363cbc189819d1bd249a423983e2813f030404f8312827704ec66d44a98d8a09142d4902a893b08dc16143c7878e4742249c7d30c950026007800888ef0dc43308d3b19ed11ce7c3847687c718ac7e3872c834313541f141058cce041207ec0fd0d4d05be0d0816e888b18842d9414f801e053a218c549004103e630580f88273006c09c41238346048a212c0390fd9000e033800287cf06cc48a412786e2049a18ac00f0629048e0cd8122875312b41d441d583aa137410083e389c617ac40743df9162454a1ecce5b1f310c8e2439108849b38442e041758d6644aa075c09b1b4502c60588271004603aa0aac18b02e903ae2858d590162162406187ff084e1992058c2430a1615ac03880231fba02c4459859901d615646fa82731a9e0554126809482ab25cc52b8a370cfe2942058c50b00e2008c122800f016205542c180c306461b0c3ff86890db10c8e05880c30b0601c401181550a163f741228243001e08ec2b58273064612a4119868e8647248c3ff8c2b08f2129452b8a3714aa1a6c528428589fa13e4697427d8ae21c8a125c017046b03f43538c9901fa44949228235054e0dc4479423581fa449492280230e160f0a110c5610aca37020ebc60103ad043e4c08a9b152e2a7448a8a9881d308a4123402180e2491418782790a8a150400785d101d20b9c32486350c760c0417f82b91bbe206435081292106043c31a800f1032213431d85450c9209e42a086c50aaa008444a84311bd9043e261810f02fa127423a83e6804300848f140e980e21d742e8924504f215142a086c50b8237d4110827d057209a4094849304963bfc11a8ff1110e0b0c346855d093a023c074427d86460886038875d061e) (ReplayFast.packedGroup 6 0x2d40068e2500361d0c209401b86e2011c05a800d1c4a0e6469d8412801b094c038926904ae143c2f5826b00460bfc15980b5119a3f5c235800d00360c3c15d841106220d34041824684d7095c2f5814b0c26132212bc257029605343fe86450efe04dc44a85dc84af49a412982ff1049094e1a0847904a60b9c17f8301016a109c09488f704ad097e27e855884af00ac12ac891144501067c08040823706dc15486708017006c005811a84a7080c2364225877e092a107cd0b0e2e31320f2c34102a213dc27880211a55075e89c85c2828f184c47740f588a645c43c8847f138902be0f48887144d02562778c16805732d401580b5008f005c0a6402b996a005c0eb8249196a00ac0578bdb012a094c12b8047004209ac4438bf304be03d462b820f16d503d627a824901ea154c0f287190e421c9c38087d1044a0014142820f1702051c12a42858fce2dba12fc26b16be083c49240af815e2fca0dcc02111ed02be05281d7196a21d4292825f04ae141412480f504d21e4c31e8dc10cc60a8c0108023005602bc84182850056079439087010e321c9c0dc8c8d18a61f9c2a98005044906e601581b919b50a8e169876b20310a2663582071851094e04a802104c1075e0eb825302990a1e8548c9884d718bc65640478a0a1744023426198322e341078cae84a7075c65a80b504a6098443a42679bea061a130ccb5016a00840158df7058a0b4c66d87ed18f1094e05a80a483af005c65a41c585a63f020d4c8ad0b61060e1c2804c80fb01f47a6909482ff39dc3bc8e3e825707e4143812a82fb08a4367415f8d7a06a208dc22b1011042e06381c50306094c3a640258c763262010c63b0a0601c400780210bd209040f4814d0ffa08dc15a84311bea180c712833304e6189c72b815e804301c4007863b0a060094010814d0ffa1d7413c803d0b6201ec8c8830f248a398c08582b923723fac0e083bf0a2617542f2863b0a0618c42a0817f1756175c46140218c76140c010814d0a4617d4218811a8043009431d8503029a05f4010879282fb18ec0a6827902fa310c5cb8c4518662f4c27f8373054e1e1c0bd8e391892108c623417d8c7605340f5802500e218ec2818279057249140eb84311ab6004c0be823b1bea067c13941d78ffa102a012c371001e18ec281814d00e60e3c1c680770a86152431b8013077e075c2b08e3b0c7e486416d832707d20f940568423004a040c20f826100720d143b0878917e60a9c64d8bb3192d09865f682a71929075e31d814d0a92004c31886370a8601dc1c787fd00e2003c0eb84e924ba057c26083e9015a0daa128cf2117e508ce064859d1b523aaa0b0c5cf02c2003c1d88d5a840709e40a6415384ea054a0d4c77f0c8646340d48e1683ab12243df41a5826e47da0b7c6b3090e1c220aac6970d3a171a058c2f91282039a023c02302ce1552011c0b1008e008c0e18071097e36ec213823281633ebc011c167004605540ea825100e2011c33080a502aa011c03880b104660a8c21387ff0316008c330825100c226da058c071004605540238661065209940b781488047008c0aa8017008d008e0aa81d504a230ac0d2820302aa094403880230546011c21380b10ffe062c0288485136d080e0d2815503aa0944615824d00e215ac02380b10466014413288f705f6288c50988d512d9069e4af8979091625f20d2c15503aa0944615824d00e20b9c2b58167040606945258971034e291c0d9859d04ca37ac51a41a584a205540ea81a507e5075605a8046834b0d5c0b3815504a201c42b58c2b049a080c0ea81a4840709440b38c2b0ab60f5c0aa80711a9e069c0eac25100c1069e126856b149625c450a85970b3e293c869847d04e621a40dd8a48834b292c4b88a470d6e24720aac2450b1e01c401181d510b2069492c8154834b01c4011825103aa49142c78859028a050c2e685d304d21624121826f0afe163400782e70ad612dc3c1830504c217dc21181a7034a490c20841a7a48a0bcc29581a719ee119c101852d22bd098692284eb1c5a398c0d381a521e509462e880710c76145a10ccacf0c3a2c7a101ca35149e26dc4348250830b0d440c0c6bd03023cdc2e586210d02190a0c0c00f030a06020f8c401231607c430583c1046507c600784b30b1207c20fdc229124507b676080c283ab1744137858f0b1a07b412181d5238e1c520eac12905ce07520f6c2690b1a163c13782e704860be4020812903ab1ccc030cb71070a335a02dc061043101060fd805b0081074e38b8d3b1d4e22346af40d98d921fe202bc64905f213446ff40138252074c6fa80d909a6015c01e80131fbe01c413985f51f02365c1e140d980ae00f4038823904e603642d8830f21ba202206cc07104e6015c0388fdf0026090406c80a9007a08e4007807306da06dc22d86dd0a1a09841e1855f0fd503663858235037d015e03881d31fbe004c67687e503aa0364187801b24860054006800f00ca14cc0f68f81102e37046ad8057059e442c19a86bd1cd2178c44386e90a9e080c8c3852e83db039c1b541d580e20e3444a88a9248a42446f641d380e2008c7ef804705b9036600980711fbe33b43f280d90fe222a49229243077220ec7c082730d92152c22e40d981b2099c7ef80130fca33b4271846509aa1ba4038800f00e6074c06e805703da)) (q (ReplayFast.packedGroup 6 0xc3c0008f631eca1aa435687e9053203b414e4001806600940018031000208e401b4025800600c40528001012a00ac1a081db046a23dc9314003812a00ac01980a904d200cc052809500560d0407b806d000634bc10788008007025401580a5006623dc03681f30e3a1ecc1a085bb098e000c43a88011266162a001c2690066029404a8025000634a41308d1910ba07f404483dd2486377a000c003004200d41208177012a00ac47b800100d900d604a802b006a02a60718bf2800307cc390870100010256012800301ee042c137803304d200842e785d511ee025409d82e701fa091c0578e3d0152095207ec09701be0582057c003004200cc47b80af04e22e9407f803301ee091c04a8003027617542e780a9903e071204ac003004200cc057810b077e09bc13488f7012a025c0b082c3015203f465a887b07022dc2054c003004200cc07b80af02160efc137826911ee025404b81610586173c01280a919aa0f0c9218dc082c309c45098a19144e3c344b6410b82c2000a057c00301ee02bc05281bf0372173c2ea810b01be207c12381c5801e0884183410b84de09a40dc82e7015e02940df88f7000603dc13c802504e216ec50e896d142628646c78a23067a289c5b886b517e6336408585a1106d06fe001826b01be37820dcc0af0277080c00140af996a238407b81b9196a000c2dd8bf304d608f401c8284812b00d407b8cb501c61ba2012c003037e008404a8025196a010c0018505005611e407b813b0d26037c05741bf804a00ac65a809508f2000c07b80b50c7623dc09d869301be289a052c021000500960368033014a000c7e488f7054e00920dcc033182d029607b805100560f3466c4095974a0aa407b84790006008409d803517e6025407b85bb01c600ac0ef8cd8812b00d40dc8002806f000c01880f704f209c45ec8037077e1c2c0df403781ee305c65a80390b7624da001c00319ad00be04b87be800709a401b8ba5005e02941e980f70066025403680e30056412c65a803100062e1c2108b85084e13b45c64003870a01b401b80e30056000c01740a580da00dc5d280e3005603dc0198095038a412c38d86d30e3a1ecc018802f0b7648546b584cb16d60e1429e403783a203dc019809500da00dc05281e10e361b4c2dd8205242615e461c871719810816299806083a3005c299806d014a09c465a8ff5035300f417440a58a6601b40158207068202940d48c38814b14cc01980a4838b08e4036802f01ee00cc04a85bb174a00c4071802b20961c7438d87b30da612d40e2853d099614542ba83bf03a208140018b80840b15ec2d589330322102a0e8c02f00da2e94071802b01ee00cc04a904b0b761c6c36980312426000c5b341c58a6600c4030406d80662fca017c03301ee00bc60b4033848200d2017c02f005613cc07b85bb00da2e94134803100662e2c1c2904d0b5e074438d406d8a6612a2017c03b09e614cc07b85bb06fe00bc62688fb209e484a017c0e3068214cc0178269035100be07b85bb171624cc0178d0a80072e942dd90cd0e361b4c27c853d0996485439086e30066071487c806d013a000a0e2c0350372038c0158ba5219a1c6c36984f904d216ec0e2871719ae484c61c41c5806216ec6608cd70b5e2dc2071c031006a038c0528ba506620ad2071c20501c60712102c1c5068200c401a826901ee2e94102820f07a242aa107cb7f0e2e2dca102c341006203dc5d283310df907160108341006200d413480f7174a2e346978cfb038a0ddc38b8205189d0746929820e81c717dc01a80e3038b23dc76e40e3838a0d04018803501ee2e941e88da101c62dcc7fa40e381ee1f941df826901c607f41db8dde838b00c40a6415f9f922fca018c431006a2fcc07b803519ae0254151803104d216ec0e281d1209a1c6c369815f06fe0de465a82d71a15057e2bc815e83a300ac47d837f1f820b4c4038c8c838b071407b803519ae0254018885504d216ec5d283bf07a232d401582d7209a1c6c36982b903a214f215cc5151d72425a0e8c3711fba1b1485841c5806a335c151803104d216ec15c872d038a005c8af8c3903a232d215cc017196a0dfc76e409589e60252151c0f710aa40ca0afd213041d00d62dd8ba504d60ad41518017196a00d41e8815f046e005c15c8cb482bf005c138837102bd0ae61a384cb0aa614ec63542a38546053215ac0f719b10a8e07b8cd9174a02d465a83d1006a16ec15142a980a20f3c015426b84d603dc2dd8ba519b202d465a83d10ada009c151c237050b24dc62e426b886205320f8c071061d057e1fa8cf6828f0d04015401180e2003c4d38b490366051c551801113fa007c0f881b715e62d34771847d24d22d1456a843b0e762cfa008cb4902ee208c7718b3508f2122c8b78b4d0cba1af43458615004600442c086e0828f003c17f826b166a051c4fe8b491dc611e42458b4d0c1a057a0a3c26b166a06dc006814684d72d24038882313fa07c43658b4c84af027479341cda0f639d404d856f0f5d052673f8cfc81ef15fc011800f0399020e42c814c808f0a544868616803725944ca89a909be2692006c01b05ae20ec006401b9f5a003600d8047016a0bfc0068253235a0d04015872d0dd5006e00b814900123eb4023800d1c4a003c00d863b073234ec073836f001603da00dc371008e) (ReplayFast.packedGroup 6 0x1e4c01841a780461912041c0f70046020c0d38167116619120d3c0830046160c2c986bd0571020e0b380230106142407b802100462ffc0b3823f1fc222e41228243196a06b41168cf70486008401181a6845b2e945ff91950c46191c364822d1e7620c2116c1270ffa10220d6c0f71fc222e40118bff034e049c1898408834f084443d40419a7601020a8c8cf0af905262f38667112500561488293002a4092014c065049a0c9477187550ea611e437c877b0f8205242ce8193005219e42b581a704c214cc1c2813b069a02f41f683f7072d052602889bb037e2942014cee300a211e47678f991cee064c04b8029073a15ac03f8a4f037a296203fc07f08fa1c341e340cb849a032c0d689c1137626d40698e828197032c52180fd14ba052474640cb8196063451c8a3f0192122c2b940cb9d1a3b043aa8a5b08c6043202cc021000b09e40008013000a032c02c81510536420c22188a480b3001444a80591bd9054613c8cb5000a008c0a8800100260efc06580391ada1d6c3688fc91832212460282ab045a10d41ad8bd2855709e465a80050002004c0658849114a30643db8be2845b032c13c8cb50f72395c5f182c50849032e2838648800b09e465a82c90002004c1df8fc904f232d4116800500720b240008013077e14cc60c82ab05aa040c6c4844f0bb210d4065422d8002001400983bf04f222fa002cc9904f232d402983710002004c1df816702a20d0c3ad87270ffa1dfc164822d1a5e37d43818187000a09248498273205a31b2116c279196a014c1b8800100260efc0b3815106861d843dd82c90bf609e465a822d00a509ce000827285930a6c7348886845b17dc2ef85d9040a151c173918d0efe0e341b880010026059c41d82d91cf600fc3fe8267045a098c2b484db075e0b2216cc8870bb2000400983bf06823b7460885e10232032a16ac03905aa17dc0008013077e0d047e4837100a6000400980030bc10b5627d80011b1217ec1b887cd00a61d8c6b683bf00261f3c60a40ed80022e1c0098d24814b06c4076407180e20292007c00f1189006e038801a835301c40d4412b801e04aa06cc00f01b1069e03881a6859f003c25641a1801e0682163c07108ed043e038810e857701c423742b9801e1fe215ac00f097904fe038813e8553003c21442a380e21c1214ec00f0c510a6600782ce8397003c0e54289801e0f22142c0710ac509ce038842c84e3003c20e426f80e21362136c00f06a909ae03883a284d3003c16c426180e21b5a12ac071088d09460078360847f003c457423d80e224ea00ec00f003908d6007881c845f003c3314223801e203a107c00f0a410816007862683fb003c32a41e980e21f7a0efc00f0a39075e00784e883a3003c27341c9801e12820e2c00f0641070600782f6837f003c16340ab801e02aa0ddc071131506e60388980836b01c44c341ad80e2257a0c6c07112dd05e6038899282df01c44cc416180e226520afc071135104ee0388970824b01c44d0411780e22622086c07112f1042e038898281ff01c44b040fd80e225f207ac071131903c6038896281db01c44b440e380e2266a063c071133d02be03889a2815301c44c2407b80e2267202dc0b50735015607a8a670f22298a029c03f00f6014c05486dd00b607a426a8de11f8e0154038830f07ea46bc23040a99192016e1048333048210c202cc38d0a461bfc02c8071004609e483181451bea0be42188e5700260fa41f7805b096209cc0fd811680db01c403640a5846e219204ac3710db502260bc8730809717ac13682f5220e0c3c23540119bea2c0c04a8b4900222d140258b3508f63b8a025c0110112012c04b80bd045d012e04490d7012a2d240088b45169a11f458181b5009627f426f8ee9073a48d2044c09516922c0c00880891e6645bc7714089812a2d2458186bb0022025c05e89fd22de451c19d8af2809701c40088b4501122d34328809516921acc23c89a70366012c59a84b7015248ac7a58b3b073a353c54080c702de0f1405240a980222d1404a8b4903663e743ce813d032a03cc032812c809702545a4847900963b8c581404b81122d344d383bf096227f40088b4502b602545a481b31232246c7ce87970f3a1e8c3c5813d04ca44bc1268a810056031c38780f101e6012c0868099013639bc0e44089811212cc4fe84af166a02745d282410152182c47b40a9896627f42578b35013a2e941208251014b00ac126409580222d1474e89fd235a11e425184a5166a2d3404a8dbb160502560d6922f09be0f2c7744011a3b600445a48095169a022459a83390be227f2008cb4900222c0c04a8b4d092e3ce40dd89fc812b0044581865d093237540119186811301c44d3406d81ee0a7201bc39d09bd00d60d881d68067292c51a88691dc500c603880010eba1ff4322823f0efe098c13981c10f0223aa001c071061e32d41df80010006416c2f580390062008c31d82b30b5a182416a82f505ca35b413983030eb6092411487270066305c1118bd88067238447d8223051100c664c8003077e32d482d8bf3054e3f22001c071061e0efc00080030fe200c441d80ca806332d420b88951bda057c14d888705f20632001c8a50102000c32286ed00e20fd4187800100460fa48ae802504e60be401180e90531009619582fb05ea0492001c071026e)))) (q (q (q (ReplayFast.packedGroup 6 0x21602f84790109028e02f800705f20532050ca370c3a0bac87782d115ca07ac0fd405f8cd62bec02f806b146d017e0508001012229dc5878b0d15f619ac04a8b110d6606cc51b8539100a01b45838f8100be03945c48de3023502860008b0f161a2bec3358095051628dc035853901da12dc21d844d161102160428b0d00620a2c07c868481230924088405f82222c34587800715f6014c009866b1f02353c1ce8095162228dc16b85390056117c2268fc916120b0406b8ded081e0eea003ca3706e22c3458780650cd6238c47380910eba017c00782990206030c0508d430ae6026c04c80c5000e1d941a2802a814302dc586409180ee01cc5878065161a19ac0a180a1028605145868b0f0d6e019433581b311c6239c0618091020602fc06d86dd1eb205ac585868515ca49246a185730cea195c04d8099018a403c1864091812201dc5878b0d001e028c36e80cf0221028e032866b02e21a142b98675019229dc6a78b0681232c3c586866b073a028c06d8091001d036e0618143028a2c3458786b700ca02fc36e8f5902d62c2c4988ae4817f2c3433580c1034615cc05bc4790516355c34240a3828601dc03980650143072c060857308f2021202fca3700ee01cc0098b0f00ca19ac58681b30eba1ff4088802b04560d041c883571eae2c1c6a78941053a030c35b866b073a0ecc58586850b4619d4328865714ee2c4478f8ae48083017c23c81b90142273402083f100022a6c06480a3152202dc04e848f15321adc3df40a380be128c54c80a1139a000454d81b90082125c54b84af153a194491d840f08f216740d580c90d6e0ff41ab885f086e2a5202fd1ad0066028c02f80bf153900be0bf839d005e06f202fc05f235a028c1a68a990142273402080330372000454d848b02fe0e741f240a3953206e405089cd0356000454d80410b3a03245478095153a122c88d904106fa15ca02fc1b9014227340d5804107e2000454d8a91016e027406d805f01462a7206dc0a1139a06e4548809d0082000454d80c915321adc0ea40bf8d2a1a2a020ca93000201048d680bf24060106088804101422732020c00100823e0205fc48f1e5a02dc54881b915362a7405089cd013a3be405f8a6f151608a44918a19174a353c4a082410b0e07fc16982868143036c25c80a081b73a7454c40b7952206e454d8a9715260e7c3b987bd016e0dd454e40b783722a5c54d8a9115260e7c3b9879720ea2a643be86fb1d5e04fc4e640a38192149a050c0a1151e021425980a301422a3c0db8009153206e454e86b3013f11e415480b702c604c40e58065013d028e0508115151d028654c806d06e206dc406884480bf1264703404183722a6c06d809d15220d5c54c86b704aa00c40208a93019216741fe848b08fe0282020c0a3151e0b3c04b8a9901462a3c0188a9d09163dbc3cb878b00820d3475e8885073a041a020c35f01ee061c0fd8041052e01dc6a786250272017a07bc14d030e07ec17c804081b70d5c54c8a9b037202945498095153a122c0d78d4320fa2a2c0328a6f0452248c13f814c814b0f6483d40a3812a2a640dc8371143201ac4228ded081e105406d40a1953a03e454b40958c16025405081f704d60612050c2ff012b043c07b80a31bea182c07b869304a61af40c4815d066e196c32c83530a323e948c1827101ce0be400982cb08aa32d41db8181012a162c14184d10142091c84190a5014a3f220c0c3c303b10576305892701ef008c07b8180829f472c35788670462071209fc1ab04ad049e0b381ee822300040c3410f82ce053a080c02319b1036e12a810e81b3186413d40d788760572053c36507f5029601883d4814304fc1b3406d836e0dc4000806d0c7600343f880591afe4814098849a80db00040db806d001a06a4096406d86e2000417f8e9d014a0284173806d031611e4080853919ad029602982411e2502861b882ff036e02841a0802b00d902861b88383196a07c40d48e3306fe0b0406888c080eb16dc2da812680db335c28c8001036e003474e807500d9020e13b824e80eb06dc0068e9d006216e2036c2e7014e1a6202fc3ff04a100c60b380230062053202ec1e9093e029415d403382ce017c02e850101ee1e4c018803300461dfc11d88a901b220540c3405f80ba00cc07b802302ce035c3108f3680bb069c019cdf50066165c20280828067008402f850901ee08ec0118df100ba00cc121816700620c5c2aa80610141017e0118bff1be2017c36384450bca077a02fc1290105017607b802300ba020c44d861f11a5017601980230a121614111403380ea0174019806d052a137401181c300bd01d60b3803300da008c14a80310522378c26a84dd00e90176019806d052a17cc148805d02ce135426e80230062378c03ac23b00e9017607b805d0386061c11d8f750346237c262405f9bfe378c02f405d838e0172036c0230222059c0a680231c1600c2019c1670dce00ca02ec0230d9a0cb2019c08301ee008c2c28595041e00cc3c98df88067069c04180f7004600842f5823b1be22ffc8e5922703be00cc37b851f00ba061a019c1f9030d00c607b8df5030e01b4018802100462ffc2008df50106165c11d8243033e0b1c108803280db00c401080830b2a161401191b9034201b40e980db03bd00c60418595047603dc01181a704f2) (ReplayFast.packedGroup 6 0x6d46fa8041036205c435c803914460bb454391b903d600fc53983250eaa1be401a82150a72015467e8aa115663a4c305808b00a500d66fa8041036a06c40b886b9064a1d4c3e080350b8d015601c82e70a661912029cac113ae01040da81b102e21ae4192874f0f961d543a58ab90de61944420912f245e2eec07540359bea288c0298745036a05c401c804105da2a1c8dc81eb007e29cc71282750c4a0b9c34e859d1566015402b8139051a01dc038803480ef03941d48289069e01dc2a3839a80e300e46fa8041144606d40b882ed150e46e40f580530d3a1674559874500aa275c712827500ae2a84035809515823a5c3a887550e4a1be410b80ef1ae21c643b383a109be3d4c55c405793ae0c2c5464055807237d402082ed150e0b9c1704053836a05c402081b10e9a3a2a01fc6b90b3e0cfc6f98215043d00e601c8de1048205c40da8a23193200c40158ba5046e0c0402086b90b921d543a9877b0f82014c1e88aad07d20e7473b803e80a705c464c91bb007f02c4559403982e206d4511803f193200c41808041036200e42348b8b0426305a01cca23007202540674039805600e41b88edd17e500fe64c83011932002c032803906e205c445188a7036a00c402081110d72172424a88391f42050c03b807304921d3455980c1018a072c3a286dd13ae0ad40e4809d01362a3455c8aad1d863e041d4838b020601f413e4039993205c40da8aa1007e288c29c805300160c04020811100da1ae40d88495107210344eb8173012e2acc34e81eb007207ec10e87471519014e5b8803f954206d40358a228073008c123400b8016014a012c1690cf9002e005905b1bea389400b893d0016419401f87fd1f8a144408882730c0e1d7a005c2370482005c01f816700720094324856d09a637d40888c2100ae002c03883bc804b00fc00b803900e6009402a82bd119101561209131085e0204452911105623f8c90d81e70eba1ff40958140804b005c039803f056a0c5418d91310d56463417f8945004a069a01cc241022a01cc11b803f010610cc05381a3007240d426b831b010a12da01cc0830c92134c12080a70112030417f82e702ce019401c8ced0216015418080068073020c32484d30482029c01c8089811a38b201cc08305fe10bc5e08687086611e4173824102ce0dc404480cd1bea00e40038d8f0b7d022604182ff085e2f043438241046e059c1b882a5011219b4676884301f63142044c08305fe10bc5e086870c92134412080a7032210cc0a182e70026045401f816706e202cc0448835032201c480940b38d5a37d40d380391f1633b425c85be814f192426a84d300e610bc17f814502860b9c01f86dd1f1a0ad411a8461121e188c044c1671a9620d4676806507c606ba041c0130c89012e09d801100ca0b9c0a28495146a0bec025873680ab06c4740831e80a3013c0948b4a809f057c02780650022020c33a8a8300aa0142041c04f00a6015425c84790106022438880a7154a0fac5d540a7831e0822044c08308f2013c25c8031036e35a433d80bd001a04c409981d101722cda041c04f00ca015456b80110d6e057c173830105fe02245828aa5003e34d47d0808315e9013e02a8ad7009e11e40a6849101130bfc5528479097227fc38880b308762cdc5a0812f02be00441738301160a34d40538751167a1cf474890ef15e9013e02a8ad71bea013a02ac2f9029a46e42d884b90062014c2ed91b90fb20442028cad704ca013e527804f160900de34e81550d3e1712014c095038603740148129006e017452180fd138a043423c805100aa2964184843b14c239f43aa86f90ef6436430081c514ba032483d80891f3107163fe8288821b00a452181291dc600de04a8a6a8053037409481c30d6219b408689b5038a00dc1f889b5138201740148000821b0374094805d03860434760818d017628e40e3c1c70672001a0e3c1c30d6204447498d4f147a0e7447640bb9ede1e743e0813d09161ac42ce80c91efa41041fe8cfd2376026c05d410d81ba04a402e866d0386043451f81c51d1a00dc3aa83f10b3a48b433f877b039a000201bc66d006e27044dd81111d26015477140379d82296c0888e931a9e00dc53141c5825203740e281ed14a9071606e812900ba070c028857107bd032e50c8ec11365000600080ca80530004014401180020042038c00100e10036000800c8163000405840138002004a0e1c0010499039e00080e6837300041c441af80020a120d6c001051d022e000808a8357000431641a7800209ba0d0c0010f25067e00087f0833b00048bf40d38002034a0c5c00122ad062600089d8830f000458c41258002049208bc001022d061600089f083030004568417180022afa0b5c0011655058e0008aee82bb0004593413f80022b0a08dc0011201043e0008904820f000459040f980022aba07bc001165d03b60008aba81b7029c21f81dc81af0004133401585a60052067c001158215c455f40c3891214c205fc0c501e502de5b8821319ad028e0ce89ee814300048458186812332d400b8b6e810b1a8c722400782520004003405f86ae1f22003c05f000e2c3c3358b0d010a2c1c0648a3700560d041cd83930a660d5c6d5408580be001c0488a77161a2c3c35b866b0366069458491f10082028c563812f010a12ec3cd873d0141)) (q (ReplayFast.packedGroup 6 0x15407b81951cf1019e0d9887900cd02960d980d310f212ec3ce813d00ca14d4033c18513e615c429b869d1c9500be17f91f1002641c2012c025092e10ec00c807b03660254069812900620034033818513e627ac22689e506c60d344f488d70b3a00bc00e80a5073a39dc11987770efa1dcc39c86fb0f7a33f48dd8e99041a08543378673055e42ec13a8e2513b9029600e818506c627a42ce843b13d627cc24b80d3037a3a3c0b68151012e090405689e1001e3894253885b0ca63d844ee4067887601ec04a801902520034052803106c63d4c053848b01521134035810715d219d403340a99ede122c0d980d300222b8c77880679c86019a053cb23089a0142052c497087606cc0698031014e03dc5918b1b089a0324027802f01520e740de8e8f012e2bc40528159087e1c4a054c0f71cee1df437d817b1f31029e24b843b03663dbc3cb879d0ee604f4053811b021e0a04083818702c6113467e8e8f21c60044032839d07560d341fc82050729029e7b7879d027a122c24b843b03663bc40418b1314f2113457e834d11ae00747218ae70cd205f47478fa721c63d741f581190756003c8dc82051225020e0188f9902fe025c051407b812a00640948031024a02bc053807b015205840588083004a0d8c24b834d00ba03c411e816f11ae167400e8ddd1c8614cc0bc81110cd205f47d38f5d07d6046400789132371020e053807b012a001c2f880828163029c21d807a81531134054841501c5029e00c80a701e202c40b0844d01c606dc036880c8163029c0788127014e03c404a80af000e04940b2801d003e06dc0bc926908e603d2054c44d0151029e00c8095015e04a40f48f9d0ca2034c2d1839d024a48ec207879f011a05bc2ce80a7015337b407140a788721ea2051c39d219e00aa04fc019024a06cc7ce87970f163dfc00f8162812738042b883d1015e023e03580ee810703c4057812519ea006203ec0311109006609480c700322c04006816b011e07a404a8b2d0d6246ac53d8805162e14e40358083000e23f447c8031007200740158e931a9e07945929173073a056c7508e510f1e026c04c813d1ada015c034c11d1cdd0066094809f0032007401cc61323e2001410440198126023c094800d00fa00e456782eb003100e601c808f0252024c58b81e902d6031c018800d0c4a32647118df904ea07ac0518533042a191467e86f11b5e1d143b98e591f3e39dc53d8aed073a07e41148068814705ac2ce81e9018e1dbc3e286f90cee33f203ec039011e04a40498b1703d205ac063800d01463d946b2835704ea01f483d8f570a66085410987770c8a1ce42fb82ae814700e4094800d159e0bac64c4039825205ac0498b17011e031c00682e705f200643118ded1076103c1ab907b0eea1e348978ee11649006656780c702d600e43588b17019216740f488fd11f22c7c10c812f0aba036457680a300321d0439f873d0ef606643e087a702b6055c8dd85c70c9e15bc7a74019825e05ac3588b170b3a00647af852914f609d46a6817d0b49028e09780c7162e03240b5859d19fa48a437a86f114f61cf436f87a50452054c7af40938252024c04fc0951659024e094808f01260074063816b0072001c1a68371023e16fc65a40398d6215c42468038812708248f882ff0ffa151c0ce826c811f04a40514009822a002404f4035a08241ec01a8cfc811b353c08840898ca244bc6f7840f0bee1ec2042c1b30185020e2b8848080ff4934088407d8b3a41ec6d3876e80e3124c00e4029817a01c2006c07d147601fc006844d1469003603f807d147606340e1802905ce0be417f8a29003a020c4da81b7003e022c0068a2f21de1d043cf8d831c7d020e0c6807f010628e404a81c71485020e03f81c3031a06cc35b80c90176015452182cf000d01f603e807f825228fa03ec83b06ae37b409b8435031a070c25c86b7036601f41ae8a39019216747ab83fd00ca35fc04a831c80fb070c6f6840f026e188c03e809500ca290c6bf8f73136a492c51e407d831a025452181c300fa37b420783e7082a28f203eca35089a28ea03bcf81022101c625881bc80d30adc0eb405f857e0a7c00e40418c96007201fc8870586007201cc5450f8a1f84744403580ca017a00ec129003a00e407f8095037600d46fa8ec1008100e604a801d037600d46fa8041007e17fc2f8810b015215c47c7401d81ae099401f804100e200d40d986b7007205dc760847f012a01dc0478abd003a013c4028e9315690076038803508fe00fc7608abd02ee023c23c8e93156a10ec55b80db1d260b9c1768309151204d471291b902a207e41d583ad0296066c00e4039812a01c401c910100e217fc23a4039808200fc0388479006a1adc2f8809300ee276c047803905ce0bb44e58e25237205440fc839d07560e940eb89d30c8a14cc1194039807e01c401a81b30b921d543a986f90ef61f0474989d3007233f47cc819300d201fa03bc0350196289a038c03504ca38c402040679c7e1e643e587070f2e1d140d986b7247a3ed43a48f9f0136042484a8fd90e51015e03380be80ab02740ea4053873a0fa201fc03f1bea010201fc0351cfa1d543cf803f012a04fa01fc11703663e747b7817501da062401280f8805f032435b802e807303fc0c48e7713a500d604a8035155a00c40678cd8806b) (ReplayFast.packedGroup 6 0x540a48515028e0062012c0011d76098a00cc00116e2335c03085ec802f00140098245012e000c00e800d000e097c00081db16e2335c00c925f00c23fcc03785bd0385004e6fa8003000a003400081db002600cc08882470fb208a40688103084e12ac5b88cd70002076c5ae904d0e421c040c18121187605ec5ca40138006001400681db0026008c08887d9003a00045b88cd7055a01840268c408027000c014801c80070bfc0014005800a004c00b80d70056009400b81db004200fa015c013002e0074010800103b60ab416640058026005c06b802b000a009620c8015043608bc0d040058026005c010800116e2076c0198079004a0dc40024025802e004c01582f9004200040cf80470b160092015c01d004200a60ed88868027005c01080d70002076c009802305f60bc46f48ebb1112422c1148f75048e1aa435581ab1b6615dc22484928027005c0108012802f005c00cc001016d005e0ed800300461824000801916e2335c1c1802d1fe614fc02485150402005a00cc2f90005005e00081db16e230ac002cff50009004e0ed82c2800b1f0c61a4003829a000600b8013003a00a40018005003200040fa890a800317ac0a1814500ca039c180860b011618e431980e11c8a000200cc003000a0dc400c4025803a3fd44844005802e004c00e800303b60014012809711ee00840d4804a804b004c00e82a706da089401240199fea0062002c013006621bc00240198026242400e4005805207c40ed8943002600cc00e800305f2001401082b30c12078439087630b4e1d64483400580520014009801d03b6000c00c85511f722f7a00cc2f903e20062014c013001e0072012c00300ca0092009c2ff0025000602e8000804b2384048401380b241c2001c0591bea0444009800303b600940198028804b0a6c0328013004a02440f987210ec600ec3268caa80531f6410540259bea001c17782090039004e17f8df50006076c009802502220be4151825902461b72012c01d03b623dc6fa801303e2044400181db004603a40684019a20e0b7a009c01d044e00846fa81110046000c0ed87d903b62304103802e801f0a9c64c4003802600840018025193200f40ed80730286003c1258df50396044412e915e801f00940018c99039e003c0a28013004200ac088802904ba3e346f68019002e10aa017c2a1185900ae132800319320bd47e0802980260084255401383b623dc0098025000632640e7800f003a192c08c87b0802700940018c99039e003c081802303b6092c009817704be23dc0cb401980320f74397402583b601642d8915e8007044c173800306e2004c010802b077e0b9c0ed88871db9000e0ed8013001a0084001805e80330f841c8400d840637d40f1863b001a059c31e8111004a23dc00e80df0032091a012d083003f0bfc00e40198442096c2f78204801b0084006827903720dea006c0111bea0034299803f05ce06e40038147027641145238f8101ad0036022856d040500260c58237035a098a003c01900f606cc04a80250052001c0048b2902ba14dc34e83228013006403d81b3005202540698025090612ec3cb8745005e0074003800901ee0ce40c2801f036e058c9348d8703010026006814700f600a40038019012a034c012848300620024052803509ca27ca01ac5710aca3972004c0d3036e022c00484328063006403d81b3005202540698025090612ec3ce87c1027a1e643e58007001a00ac0188035009e15340084035801a02540128029000e006403d81b301a6120c25d879d027a1f04015803100d6024c047808501ee0f1404f818480632bfc049815c8053009404a8019025200c401480530072183c30986010382007401b8b2915fe00d402b883b04d227b41d381051c862baa01bc053007217dc0068019012a01ec012802907e2015422680570d0600dc2078ded014e39244f54057836e02ac036814a80ab014c01c85f70052006404a804f1c9217fc4f24053825200a4012801900f606cc04a80d30062003401583410b721a0c25d87970f3a1e2c09e805500a62bf4041801080a700ac1a0806b011e33f404b8b1b00a6027202acaff02ba201458a4039801a051c1f88029077e009400c807b03660254069800d086610bc23c84b1081e12ec3cd87970f3a1da43c5813d0f82015c02a883b06ae00dc57f815d11e223d44f6806b011e14e4700809901360e1c01c834b00d2007201bc1b301a612ec3ce87c1027a1e5c3c58037009e44bc4f2403780d6023c0798195006d01560538035225e279422689ea806b2bfc2268b1c8053009400c807b03660254094834d00aa00a40ae8e3f0f2e1e743b9813d006a2c540d28077011a0d7c1d3803903ae2294315801c805304a404a8025069a00a402ac4790d4a022c2194029803201ec0d9809501a6003425d87970f3a1dcc3c5813d005203dc778803514fa2c6c072808d024e47a41ce83a713e6075c02a88da8053006403d81b3012a034c25d879d027a1e5c3c58129006200340338029030e3e6467e809700ca06fc0c280a31d4100a60d984bb0f3a04f43cc87cb0f2e1e2c3b98035013a0e74014808913d102767508f7f13d2007c5734067803201dc046835f073a0e9c1b481d700ab103c3d840379c9e116422b803701ed009603d8019012a034c01280070be221e40338339013a))) (q (q (ReplayFast.packedGroup 3 0x1d7c06b40159eea035a008c2f100390016001800b029a0006000800500162fca002c301025a000c08880171d7604a40028b7700ea0be469d8272800b0174088800704820054173801122861d543a5877b05f2025428d82731a76006403e8004803321bc4184017800202d45f94015802a002c001401580b6000a009c11104520c6c355807e801f2224325400397e6000600080030039000600088fe800b014400883e91f020e7400d8e7713ee3a8459c40018006007400780150652000400980050086000c17a8de91d7607f4465808701a90056001801d001e001400680030026005c08885eb0a1e1d7c11c80250822) (ReplayFast.packedGroup 2 0x1c00683710866004c23c868709ee0d243b087891dc6114200ac0050c7618f40079083002700142a3800d010244c400d8017045e0062008c2f908e1003e75d8de9000a18ec0208011001a003c0508015002601c435480631ec500160b38004801f003c00e40098012035a00dc29b2221006614d814e802f)) (q (ReplayFast.packedGroup 1 0x8c0008005000e3aec004400780460004010801f001a0042002c005000e0532002c0590009001e6fa800500b2001400a800f20a6009c080863b0c7a) (ReplayFast.packedGroup 0 0x1800b029a008c0008021003e001400588f6800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25512 : (runProg 6 (evenMask 217) (s25512,get4 s25512 0) p25512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u10 := (R (R (R (R (R Z7121 u30 30) u40 40) u74 74) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104) u108 108)
  have good : Claims4 f s25512 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5157,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,Z7255,Z2016,Z2016⟩,(R u124 (R u106 Z2994 106) 124)⟩,⟨⟨(R u1 Z213 1),Z4338,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,Z5470,Z1259,Z1259⟩,⟨Z2356,(R (R Z7587 u30 30) u94 94),Z2356,Z2356⟩,Z3208⟩,⟨⟨(R Z401 u104 104),Z4541,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5713,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u113 Z2568 113),Z7768,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3418⟩,⟨⟨Z712,Z4815,Z712,Z712⟩,⟨(R u44 Z1833 44),(R (R Z6856 u40 40) u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2787,Z3703⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5229 u84 84),Z1038,Z1038⟩,⟨(R u106 Z2167 106),Z7291,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨(R Z270 u22 22),Z4400,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u10 Z1296 10),Z5547,(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2384,(R (R Z7645 u40 40) u104 104),Z2384,Z2384⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R (R (R u10 Z481 10) u12 12) u42 42),Z4592,(R (R (R u10 Z481 10) u12 12) u42 42),(R (R (R u10 Z481 10) u12 12) u42 42)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),Z5740,(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2622 113),(R (R Z7821 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R (R Z6983 u30 30) u94 94),Z1894,Z1894⟩,(R u63 Z2821 63),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5265 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u44 Z2199 44),(R (R Z7352 u30 30) u94 94),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3119 124)⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨(R (R Z1339 u74 74) u94 94),Z5583,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,(R u124 Z2678 124),Z3578⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5069 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,(R (R Z7018 u40 40) u104 104),Z1929,Z1929⟩,(R Z2881 u24 24),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4214 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),(R Z5302 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2328,(R (R Z7441 u30 30) u94 94),Z2328,Z2328⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z343 79),Z4516,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u95 95),Z5649,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z7728 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3352⟩,⟨⟨(R u15 Z634 15),Z4754,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,(R (R Z6753 u30 30) u94 94),Z1798,Z1798⟩,(R u113 Z2739 113),Z3637⟩,⟨⟨(R Z887 u22 22),Z5127,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1968,Z7218,Z1968,Z1968⟩,(R u49 Z2921 49),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,Z5162,Z978,Z978⟩,⟨(R (R Z2027 u104 104) u111 111),Z7263,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u124 Z3002 124)⟩,⟨⟨(R u65 Z227 65),Z4354,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,Z5520,Z1265,Z1265⟩,⟨Z2363,(R (R Z7612 u40 40) u104 104),Z2363,Z2363⟩,Z3220⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4550,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1467,Z5719,Z1467,Z1467⟩,⟨(R u113 Z2572 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3455⟩,⟨⟨(R Z721 u94 94),Z4823,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1847,(R (R Z6866 u40 40) u104 104),Z1847,Z1847⟩,(R u86 Z2792 86),Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1051 86),(R Z5236 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7300 u40 40) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u86 Z281 86),Z4408,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1303,Z5553,Z1303,Z1303⟩,⟨Z2388,(R (R Z7669 u40 40) u104 104),Z2388,Z2388⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R u10 Z485 10) u12 12) u42 42),Z4603,(R (R (R u10 Z485 10) u12 12) u42 42),(R (R (R u10 Z485 10) u12 12) u42 42)⟩,⟨(R u88 Z1649 88),Z5746,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R (R Z7829 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨Z758,Z4867,Z758,Z758⟩,⟨Z1901,(R (R Z6989 u30 30) u94 94),Z1901,Z1901⟩,(R u127 Z2837 127),Z3774⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨Z1129,(R Z5272 u84 84),Z1129,Z1129⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7379 u40 40) u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u124 (R Z3123 u108 108) 124)⟩,⟨⟨(R u15 Z309 15),Z4472,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,Z5600,Z1355,Z1355⟩,⟨(R u49 Z2511 49),(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4692,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R Z1736 u42 42),Z5783,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u124 Z2690 124),Z3596⟩,⟨⟨Z811,Z5093,Z811,Z811⟩,⟨Z1933,Z7032,Z1933,Z1933⟩,(R (R Z2885 u24 24) u40 40),Z3842⟩⟩,⟨⟨⟨Z153,(R Z4238 u84 84),Z153,Z153⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5307 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2338,Z7462,Z2338,Z2338⟩,(R u127 Z3166 127)⟩,⟨⟨Z353,Z4520,Z353,Z353⟩,⟨Z1395,Z5657,Z1395,Z1395⟩,⟨(R u113 Z2537 113),(R (R Z7734 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),Z4764,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1813,(R (R Z6782 u30 30) u94 94),Z1813,Z1813⟩,Z2750,Z3654⟩,⟨⟨(R Z914 u84 84),Z5140,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1973 u104 104),(R (R Z7227 u30 30) u94 94),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2946 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5189,Z985,Z985⟩,⟨(R Z2107 u42 42),(R (R Z7272 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u124 Z3006 124)⟩,⟨⟨(R u65 Z238 65),Z4370,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,Z5533,Z1282,Z1282⟩,⟨Z2376,Z7621,Z2376,Z2376⟩,(R Z3227 u94 94)⟩,⟨⟨(R u65 Z446 65),Z4560,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,Z5724,Z1491,Z1491⟩,⟨(R u113 Z2576 113),Z7796,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3462⟩,⟨⟨(R u15 Z728 15),Z4837,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6908,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2796,Z3739⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4138,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1058 86),(R Z5248 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z7332 u30 30) u94 94),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u86 Z287 86),Z4422,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1316,Z5558,Z1316,Z1316⟩,⟨(R u106 Z2392 106),(R (R Z7688 u30 30) u94 94),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4612,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5756,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z7842,Z2645,Z2645⟩,Z3543⟩,⟨⟨(R u15 Z766 15),Z4902,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z6997,Z1911,Z1911⟩,(R u127 Z2847 127),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5277 u84 84),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R u44 (R (R Z2268 u12 12) u42 42) 44) u60 60),(R (R Z7412 u30 30) u94 94),(R (R u44 (R (R Z2268 u12 12) u42 42) 44) u60 60),(R (R u44 (R (R Z2268 u12 12) u42 42) 44) u60 60)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z318 15),Z4482,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1366 u31 31),Z5605,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z7711 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4706,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u106 Z1753 106),Z5807,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2706 49),Z3616⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5106,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z7179,Z1943,Z1943⟩,(R u88 Z2898 88),Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4250 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5422,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2343 u111 111),(R (R Z7571 u40 40) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3188⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4533,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1423 76),Z5662,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2544 49),Z7746,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩,⟨⟨(R u79 Z659 79),(R Z4774 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),Z1818,Z1818⟩,Z2767,Z3670⟩,⟨⟨Z925,Z5145,Z925,Z925⟩,⟨Z1977,(R (R Z7240 u30 30) u94 94),Z1977,Z1977⟩,(R u113 Z2955 113),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),(R Z5224 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z7277 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3031 63)⟩,⟨⟨Z249,Z4382,Z249,Z249⟩,⟨Z1287,Z5538,Z1287,Z1287⟩,⟨(R u106 Z2380 106),(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z452 65),Z4577,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5729,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4851,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6935 u30 30) u94 94),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2800,Z3759⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4150,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u44 Z2192 44),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u124 Z3110 124)⟩,⟨⟨Z291,Z4438,Z291,Z291⟩,⟨(R (R Z1335 u74 74) u94 94),Z5577,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2454,(R (R Z7693 u30 30) u94 94),Z2454,Z2454⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),Z4634,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5763,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2666,Z3566⟩,⟨⟨(R u79 Z786 79),(R Z5064 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,Z7012,Z1920,Z1920⟩,Z2855,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4202 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R Z5284 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2318 u47 47),(R (R Z7434 u30 30) u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z334 79),Z4500,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1376,Z5617,Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,(R u113 Z2731 113),Z3620⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5112,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R (R Z7195 u40 40) u104 104),Z1957,Z1957⟩,Z2912,Z3873⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4326,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1238,Z5456,Z1238,Z1238⟩,⟨Z2348,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z2348,Z2348⟩,(R Z3200 u30 30)⟩,⟨⟨(R u88 Z382 88),Z4537,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5704,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u49 Z2548 49),(R (R Z7752 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3397⟩,⟨⟨Z680,(R Z4780 u84 84),Z680,Z680⟩,⟨(R u44 Z1826 44),(R (R Z6841 u40 40) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2778 u22 22),Z3684⟩,⟨⟨Z961,Z5152,Z961,Z961⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z7246 u30 30) u94 94),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R (R Z2988 u42 42) u60 60),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3984 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z5159,Z972,Z972⟩,⟨Z2022,Z7256,Z2022,Z2022⟩,(R u124 Z2995 124)⟩,⟨⟨(R u65 Z221 65),Z4346,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,Z5472,Z1260,Z1260⟩,⟨Z2357,Z7596,Z2357,Z2357⟩,Z3211⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7770,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3420⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4817,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1834,Z6861,Z1834,Z1834⟩,(R u86 Z2788 86),Z3704⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1045 u22 22),(R Z5231 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2168 106),Z7292,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R Z272 u22 22),Z4405,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1297,Z5548,Z1297,Z1297⟩,⟨(R u106 Z2385 106),(R (R Z7653 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R (R u10 Z482 10) u12 12) u42 42),Z4598,(R (R (R u10 Z482 10) u12 12) u42 42),(R (R (R u10 Z482 10) u12 12) u42 42)⟩,⟨(R (R Z1629 u30 30) u31 31),Z5742,(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨(R u113 Z2623 113),(R (R Z7822 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u79 Z748 79),Z4858,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R (R Z6984 u30 30) u94 94),Z1896,Z1896⟩,(R u63 Z2824 63),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4166,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7355 u40 40) u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u124 (R Z3120 u108 108) 124)⟩,⟨⟨(R u15 Z302 15),Z4458,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5585,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7699 u30 30) u94 94),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z599 76),Z4680,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1733 u42 42),Z5779,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u124 Z2681 124),Z3579⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5070 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1930,(R (R Z7020 u40 40) u104 104),Z1930,Z1930⟩,(R (R Z2882 u24 24) u40 40),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4218 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1181 u95 95),(R Z5303 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2329,(R (R Z7442 u30 30) u94 94),Z2329,Z2329⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z344 79),Z4517,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u95 95),Z5653,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7729 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨(R u79 Z645 79),Z4757,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1799,(R (R Z6757 u40 40) u104 104),Z1799,Z1799⟩,(R u113 Z2743 113),Z3639⟩,⟨⟨Z888,Z5129,Z888,Z888⟩,⟨Z1969,(R (R Z7220 u40 40) u104 104),Z1969,Z1969⟩,(R u49 Z2932 49),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5164,Z979,Z979⟩,⟨(R (R Z2028 u104 104) u111 111),Z7264,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u124 (R u106 Z3003 106) 124)⟩,⟨⟨(R u65 Z232 65),Z4356,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z5521,Z1273,Z1273⟩,⟨Z2364,(R (R Z7615 u40 40) u104 104),Z2364,Z2364⟩,Z3224⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4552,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5720,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2573 113),(R (R Z7780 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4825,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1848,(R (R Z6867 u40 40) u104 104),Z1848,Z1848⟩,Z2793,Z3733⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4122 u84 84),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u86 Z1052 86),(R Z5237 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z7304,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,(R u127 Z3061 127)⟩,⟨⟨Z282,Z4410,Z282,Z282⟩,⟨(R u10 Z1304 10),Z5554,(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2389,(R (R Z7670 u40 40) u104 104),Z2389,Z2389⟩,(R u127 Z3254 127)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u88 Z1650 88),Z5747,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),(R (R Z7830 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨(R u15 Z760 15),Z4871,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R (R Z6991 u30 30) u94 94),Z1905,Z1905⟩,(R u127 Z2840 127),Z3792⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4176,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R Z5273 u84 84),Z1141,Z1141⟩,⟨(R Z2241 u111 111),(R (R Z7380 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3124⟩,⟨⟨(R u15 Z314 15),Z4474,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1356,Z5602,Z1356,Z1356⟩,⟨(R u49 Z2514 49),(R (R Z7706 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4694,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R Z1737 u42 42),Z5785,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z2696 u84 84),Z3613⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5102,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z7036,Z1934,Z1934⟩,Z2886,Z3847⟩⟩,⟨⟨⟨Z160,(R Z4240 u84 84),Z160,Z160⟩,⟨(R u88 Z1218 88),(R Z5309 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,(R (R Z7471 u40 40) u104 104),Z2339,Z2339⟩,Z3175⟩,⟨⟨(R Z374 u24 24),Z4522,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,Z5658,Z1396,Z1396⟩,⟨(R u113 Z2538 113),Z7739,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3376⟩,⟨⟨(R u79 Z656 79),Z4767,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1814,(R (R Z6786 u40 40) u104 104),Z1814,Z1814⟩,Z2753,Z3661⟩,⟨⟨Z917,Z5142,Z917,Z917⟩,⟨(R Z1974 u104 104),(R (R Z7231 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2947 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z5208 u84 84),Z986,Z986⟩,⟨(R Z2108 u42 42),(R (R Z7274 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u124 (R u106 Z3007 106) 124)⟩,⟨⟨(R u65 Z239 65),Z4374,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,Z5534,Z1283,Z1283⟩,⟨Z2377,Z7631,Z2377,Z2377⟩,(R Z3228 u94 94)⟩,⟨⟨(R u65 Z447 65),Z4572,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,Z5726,Z1492,Z1492⟩,⟨(R u113 Z2577 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3464⟩,⟨⟨(R u15 Z731 15),Z4838,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6910 u40 40) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u86 Z2797 86),Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z5255 u84 84),Z1064,Z1064⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z7336 u40 40) u104 104),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,(R u124 Z3101 124)⟩,⟨⟨Z288,Z4426,Z288,Z288⟩,⟨Z1318,Z5562,Z1318,Z1318⟩,⟨(R u106 Z2393 106),(R (R Z7689 u30 30) u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4618,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5757,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z7852,Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u15 Z767 15),(R Z5059 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z6999,Z1912,Z1912⟩,(R u127 Z2849 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5280 u84 84),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2295,(R (R Z7416 u40 40) u104 104),Z2295,Z2295⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z320 15),Z4492,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5608,Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨(R u106 Z1755 106),Z5808,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2707 49),Z3617⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5107,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1944,(R (R Z7181 u40 40) u104 104),Z1944,Z1944⟩,(R u88 Z2900 88),Z3861⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4314,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5427,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2344 u111 111),(R (R Z7578 u30 30) u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3194⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4534,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u124 Z1424 124),Z5669,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2545 49),Z7747,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3393⟩,⟨⟨(R u79 Z660 79),(R Z4775 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 Z1820 44),(R (R Z6837 u30 30) u94 94),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2775 u22 22),Z3680⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨Z1989,(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),Z1989,Z1989⟩,(R u113 Z2956 113),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z996 u24 24),(R Z5225 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2115 106),Z7281,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3036 63)⟩,⟨⟨Z258,Z4386,Z258,Z258⟩,⟨Z1288,Z5539,Z1288,Z1288⟩,⟨(R u106 Z2381 106),(R (R Z7637 u30 30) u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z455 u74 74),Z4579,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5731,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2610 49),Z7806,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u79 Z742 79),Z4853,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6960 u30 30) u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2806,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5262 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u44 Z2193 44),(R (R Z7349 u30 30) u94 94),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u124 Z3112 124)⟩,⟨⟨(R u86 Z292 86),Z4448,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1336 u94 94),Z5578,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7695 u30 30) u94 94),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z551 79),Z4636,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5765,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2668 u60 60),Z3572⟩,⟨⟨(R u79 Z787 79),(R Z5065 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1922,Z7014,Z1922,Z1922⟩,Z2859,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4206 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z5288 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2319 u47 47),(R (R Z7436 u30 30) u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z335 79),Z4502,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,Z5620,Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3325⟩,⟨⟨(R u15 Z622 15),Z4726,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z5865,Z1789,Z1789⟩,(R u113 Z2732 113),Z3632⟩,⟨⟨Z864,Z5114,Z864,Z864⟩,⟨Z1958,Z7199,Z1958,Z1958⟩,(R u49 Z2914 49),Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4328,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1239,Z5460,Z1239,Z1239⟩,⟨Z2350,(R (R Z7584 u30 30) u94 94),Z2350,Z2350⟩,(R Z3201 u30 30)⟩,⟨⟨(R u88 Z385 88),Z4538,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u76 Z1432 76),Z5708,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2549 49),(R (R Z7753 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3399⟩,⟨⟨(R u10 Z689 10),(R Z4781 u84 84),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u44 Z1827 44),Z6846,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2779 u22 22),Z3686⟩,⟨⟨(R Z964 u84 84),Z5153,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7247 u30 30) u94 94),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R (R Z2989 u42 42) u60 60),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3990,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5160,Z973,Z973⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7258 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u106 Z2997 106)⟩,⟨⟨(R u65 Z225 65),Z4348,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,Z5476,Z1262,Z1262⟩,⟨Z2358,Z7604,Z2358,Z2358⟩,Z3214⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4543,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1464,Z5716,Z1464,Z1464⟩,⟨(R u113 Z2570 113),Z7774,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3451⟩,⟨⟨(R Z719 u74 74),Z4821,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u44 Z1838 44),(R (R Z6863 u40 40) u104 104),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u86 Z2789 86),Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R Z5232 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2170 106),(R (R Z7296 u30 30) u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u86 Z276 86),Z4406,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u10 Z1298 10),Z5550,(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u106 Z2386 106),(R (R Z7660 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R u10 Z483 10) u12 12) u42 42),Z4600,(R (R (R u10 Z483 10) u12 12) u42 42),(R (R (R u10 Z483 10) u12 12) u42 42)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z5743,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2624 113),(R (R Z7827 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),Z4863,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z1899,Z1899⟩,(R u63 Z2826 63),Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4168,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5268 u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7363 u40 40) u104 104),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u124 (R Z3121 u108 108) 124)⟩,⟨⟨(R u15 Z305 15),Z4466,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z7703 u30 30) u94 94),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u76 Z608 76),Z4684,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1734 u42 42),Z5780,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u124 Z2684 124),Z3589⟩,⟨⟨(R u79 Z793 79),(R Z5072 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,(R (R Z7021 u40 40) u104 104),Z1931,Z1931⟩,(R (R Z2883 u24 24) u40 40),Z3831⟩⟩,⟨⟨⟨Z141,(R Z4222 u84 84),Z141,Z141⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5304 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2330,(R (R Z7443 u30 30) u94 94),Z2330,Z2330⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z346 79),Z4518,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1393 u95 95),Z5654,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7730 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩,⟨⟨(R u79 Z646 79),Z4758,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R (R Z6768 u30 30) u94 94),Z1808,Z1808⟩,(R u113 Z2744 113),Z3641⟩,⟨⟨(R Z889 u22 22),Z5138,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1971 u104 104),Z7221,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2940 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5183,Z980,Z980⟩,⟨(R Z2029 u111 111),(R (R Z7265 u40 40) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 Z3004 124)⟩,⟨⟨(R u65 Z233 65),Z4358,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z5528,Z1274,Z1274⟩,⟨Z2368,(R (R Z7616 u40 40) u104 104),Z2368,Z2368⟩,(R Z3225 u94 94)⟩,⟨⟨(R u1 Z421 1),Z4554,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5721,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2574 113),(R (R Z7781 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3458⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4827,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1854,(R (R Z6868 u40 40) u104 104),Z1854,Z1854⟩,(R u86 Z2794 86),Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1053 86),(R Z5246 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z7321 u30 30) u94 94),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u86 Z283 86),Z4412,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u10 Z1308 10),Z5555,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2390,(R (R Z7671 u40 40) u104 104),Z2390,Z2390⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z524 15),Z4606,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5749,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z7831 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u15 Z761 15),Z4882,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,Z6993,Z1906,Z1906⟩,(R u127 Z2841 127),Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R Z5274 u84 84),Z1142,Z1142⟩,⟨(R u44 Z2247 44),(R (R Z7381 u40 40) u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z315 15),Z4478,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1362 u31 31),Z5603,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2518 49),(R (R Z7708 u30 30) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4696,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u106 Z1749 106),Z5787,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2700,Z3614⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5104,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,Z7173,Z1941,Z1941⟩,(R u88 Z2889 88),Z3848⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4242 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5311 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2340,(R (R Z7473 u40 40) u104 104),Z2340,Z2340⟩,Z3177⟩,⟨⟨(R Z375 u40 40),Z4524,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1399,Z5659,Z1399,Z1399⟩,⟨(R u113 Z2540 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R Z4770 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1815,(R (R Z6811 u40 40) u104 104),Z1815,Z1815⟩,Z2755,Z3665⟩,⟨⟨Z922,Z5143,Z922,Z922⟩,⟨Z1975,(R (R Z7238 u30 30) u94 94),Z1975,Z1975⟩,(R u113 Z2952 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R Z5212 u84 84),Z990,Z990⟩,⟨(R u106 Z2110 106),(R (R Z7275 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u106 Z3008 106)⟩,⟨⟨Z244,Z4378,Z244,Z244⟩,⟨Z1285,Z5536,Z1285,Z1285⟩,⟨Z2378,(R (R Z7633 u30 30) u94 94),Z2378,Z2378⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z449 65),Z4574,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5727,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2594,(R (R Z7799 u40 40) u104 104),Z2594,Z2594⟩,Z3465⟩,⟨⟨(R u15 Z732 15),Z4849,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1867 u104 104),(R (R Z6921 u30 30) u94 94),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u86 Z2798 86),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5258 u84 84),Z1075,Z1075⟩,⟨Z2189,(R (R Z7343 u30 30) u94 94),Z2189,Z2189⟩,(R u124 Z3106 124)⟩,⟨⟨(R u86 Z289 86),Z4434,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1323,Z5565,Z1323,Z1323⟩,⟨Z2394,(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),Z2394,Z2394⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4620,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5758,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2654,Z3560⟩,⟨⟨(R u15 Z768 15),(R Z5062 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1917,Z7000,Z1917,Z1917⟩,(R u127 Z2850 127),Z3814⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4194 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5281 u84 84),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2316 u47 47),(R (R Z7423 u30 30) u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u79 Z328 79),Z4494,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1371,Z5614,Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3321⟩,⟨⟨(R u15 Z619 15),Z4712,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1761,Z5810,Z1761,Z1761⟩,(R u49 Z2719 49),Z3618⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5110,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1955,Z7182,Z1955,Z1955⟩,(R u88 Z2903 88),Z3866⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4318,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1235,Z5430,Z1235,Z1235⟩,⟨(R Z2345 u111 111),(R (R Z7579 u30 30) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3198⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4535,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u76 Z1426 76),Z5671,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2546 49),(R (R Z7750 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3394⟩,⟨⟨Z669,(R Z4776 u84 84),Z669,Z669⟩,⟨Z1821,(R (R Z6838 u30 30) u94 94),Z1821,Z1821⟩,(R Z2776 u22 22),Z3682⟩,⟨⟨Z935,Z5148,Z935,Z935⟩,⟨Z1990,(R (R Z7244 u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2958 113),(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5226 u84 84),Z1023,Z1023⟩,⟨(R u106 Z2116 106),Z7282,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3037 63)⟩,⟨⟨Z262,Z4388,Z262,Z262⟩,⟨Z1290,Z5541,Z1290,Z1290⟩,⟨Z2382,(R (R Z7640 u30 30) u94 94),Z2382,Z2382⟩,(R u63 Z3238 63)⟩,⟨⟨(R u10 Z465 10),Z4586,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R Z1499 u95 95),Z5738,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2619,Z7813,Z2619,Z2619⟩,Z3491⟩,⟨⟨(R u79 Z743 79),Z4854,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z6964 u40 40) u104 104),Z1871,Z1871⟩,(R u63 Z2814 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1108 86),(R Z5263 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u44 Z2197 44),(R (R Z7350 u30 30) u94 94),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3115 124)⟩,⟨⟨(R u86 Z293 86),Z4450,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5580,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z7696 u30 30) u94 94),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z555 79),Z4638,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5767,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2670,Z3575⟩,⟨⟨(R u79 Z788 79),(R Z5067 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z7015,Z1923,Z1923⟩,Z2870,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4210 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R Z5291 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),Z2326,Z2326⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z340 79),Z4510,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),Z5621,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7722 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3326⟩,⟨⟨(R u15 Z630 15),Z4728,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,Z6714,Z1796,Z1796⟩,(R u113 Z2733 113),Z3633⟩,⟨⟨Z878,Z5116,Z878,Z878⟩,⟨Z1959,(R (R Z7216 u30 30) u94 94),Z1959,Z1959⟩,(R u49 Z2917 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4334,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,Z5463,Z1247,Z1247⟩,⟨Z2351,(R (R Z7585 u30 30) u94 94),Z2351,Z2351⟩,(R Z3202 u30 30)⟩,⟨⟨(R u88 Z391 88),Z4539,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u124 Z1433 124),Z5709,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2550 49),Z7764,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3412⟩,⟨⟨(R Z695 u30 30),(R Z4783 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1828,(R (R Z6849 u40 40) u104 104),Z1828,Z1828⟩,Z2781,Z3688⟩,⟨⟨(R Z965 u84 84),Z5154,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7250 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R (R Z2991 u42 42) u60 60),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3994,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z5161,Z974,Z974⟩,⟨(R (R Z2025 u104 104) u111 111),Z7259,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u106 Z3001 106)⟩,⟨⟨(R u65 Z226 65),Z4350,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,Z5517,Z1264,Z1264⟩,⟨Z2362,Z7611,Z2362,Z2362⟩,Z3217⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4544,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1465,Z5717,Z1465,Z1465⟩,⟨(R u113 Z2571 113),(R (R Z7776 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3452⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4822,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1841 u40 40),(R (R Z6865 u40 40) u104 104),(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2790,Z3726⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨(R Z1048 u22 22),(R Z5234 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2179 106),Z7299,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3056 127)⟩,⟨⟨Z277,Z4407,Z277,Z277⟩,⟨(R u10 Z1302 10),Z5551,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u106 Z2387 106),(R (R Z7667 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z4602,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨(R (R Z1631 u24 24) u31 31),Z5744,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2632 113),(R (R Z7828 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4865,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1900,(R (R Z6986 u30 30) u94 94),Z1900,Z1900⟩,(R u127 Z2834 127),Z3773⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4170,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5269 u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7377 u40 40) u104 104),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u124 (R Z3122 u108 108) 124)⟩,⟨⟨(R u15 Z308 15),Z4470,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5599,Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R (R Z7704 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4690,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1735,Z5782,Z1735,Z1735⟩,(R u124 Z2687 124),Z3591⟩,⟨⟨(R u79 Z794 79),Z5091,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,Z7025,Z1932,Z1932⟩,(R (R Z2884 u24 24) u40 40),Z3832⟩⟩,⟨⟨⟨Z147,(R Z4234 u84 84),Z147,Z147⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5306 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2331,Z7455,Z2331,Z2331⟩,(R u127 Z3165 127)⟩,⟨⟨Z349,Z4519,Z349,Z349⟩,⟨Z1394,Z5655,Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R (R Z7732 u30 30) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3373⟩,⟨⟨(R u79 Z647 79),Z4759,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1812,(R (R Z6772 u40 40) u104 104),Z1812,Z1812⟩,(R u113 Z2745 113),Z3642⟩,⟨⟨(R u86 Z908 86),Z5139,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1972 u104 104),Z7224,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2943 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z5186,Z984,Z984⟩,⟨Z2083,Z7266,Z2083,Z2083⟩,(R u124 (R u106 Z3005 106) 124)⟩,⟨⟨(R u65 Z237 65),Z4366,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z5532,Z1280,Z1280⟩,⟨(R u106 Z2375 106),(R (R Z7617 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u1 Z426 1),Z4556,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z5722,Z1490,Z1490⟩,⟨(R u113 Z2575 113),Z7785,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),Z4829,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1860,(R (R Z6906 u30 30) u94 94),Z1860,Z1860⟩,(R u86 Z2795 86),Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),(R Z5247 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z7325 u40 40) u104 104),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u86 Z285 86),Z4418,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1310 u30 30),Z5556,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2391 106),(R (R Z7672 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z531 15),Z4608,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R (R Z7832 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨(R u15 Z762 15),Z4893,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1907,(R (R Z6994 u40 40) u104 104),Z1907,Z1907⟩,(R u127 Z2846 127),Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5276 u84 84),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R u44 (R (R Z2266 u12 12) u42 42) 44) u60 60),(R (R Z7382 u40 40) u104 104),(R (R u44 (R (R Z2266 u12 12) u42 42) 44) u60 60),(R (R u44 (R (R Z2266 u12 12) u42 42) 44) u60 60)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z317 15),Z4480,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1364 u31 31),Z5604,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z7710 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4700,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1751,Z5791,Z1751,Z1751⟩,(R u49 Z2701 49),Z3615⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5105,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,(R (R Z7177 u30 30) u94 94),Z1942,Z1942⟩,(R u88 Z2892 88),Z3849⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4244 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5420,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2342 u111 111),(R (R Z7567 u30 30) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3185⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4532,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1405,Z5660,Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z7744,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R Z4773 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R Z6822 u40 40) u104 104),Z1817,Z1817⟩,Z2764,Z3668⟩,⟨⟨Z923,Z5144,Z923,Z923⟩,⟨(R Z1976 u104 104),(R (R Z7239 u30 30) u94 94),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2953 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z993 u24 24),(R Z5219 u84 84),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z7276 u40 40) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3018⟩,⟨⟨Z247,Z4380,Z247,Z247⟩,⟨Z1286,Z5537,Z1286,Z1286⟩,⟨(R u106 Z2379 106),(R (R Z7634 u30 30) u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),Z4576,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5728,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2597 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R u15 Z735 15),Z4850,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u108 108),(R (R Z6925 u40 40) u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u86 Z2799 86),Z3758⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4148,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5259 u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u44 Z2191 44),(R (R Z7345 u30 30) u94 94),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3108 124)⟩,⟨⟨(R u86 Z290 86),Z4436,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1329,Z5576,Z1329,Z1329⟩,⟨Z2398,(R (R Z7691 u30 30) u94 94),Z2398,Z2398⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4628,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5760,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2660,Z3561⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5063 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1918,(R (R Z7009 u40 40) u104 104),Z1918,Z1918⟩,(R u127 Z2852 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4198 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R Z5282 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2317 u47 47),(R (R Z7427 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z331 79),Z4498,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1375,Z5616,Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3323⟩,⟨⟨(R u15 Z620 15),Z4718,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,(R u113 Z2727 113),Z3619⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5111,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,(R (R Z7191 u30 30) u94 94),Z1956,Z1956⟩,(R Z2906 u104 104),Z3868⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4322,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1236,Z5455,Z1236,Z1236⟩,⟨(R Z2347 u111 111),(R (R Z7580 u30 30) u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z3199 u30 30)⟩,⟨⟨Z380,Z4536,Z380,Z380⟩,⟨(R u124 Z1427 124),Z5675,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2547 49),(R (R Z7751 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨Z671,(R Z4779 u84 84),Z671,Z671⟩,⟨Z1822,Z6839,Z1822,Z1822⟩,(R Z2777 u22 22),Z3683⟩,⟨⟨Z960,Z5149,Z960,Z960⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z7245 u30 30) u94 94),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z2965,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R Z5227 u84 84),Z1037,Z1037⟩,⟨Z2135,Z7290,Z2135,Z2135⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R Z268 u22 22),Z4390,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,Z5542,Z1292,Z1292⟩,⟨Z2383,(R (R Z7642 u30 30) u94 94),Z2383,Z2383⟩,(R u63 Z3241 63)⟩,⟨⟨(R u10 Z476 10),Z4588,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),Z5739,(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2621 113),Z7817,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R u79 Z744 79),Z4855,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R (R Z6975 u40 40) u104 104),Z1873,Z1873⟩,(R u63 Z2815 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4155,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1112 86),(R Z5264 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2198 44),(R (R Z7351 u30 30) u94 94),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R Z3118 u108 108) 124)⟩,⟨⟨Z295,Z4454,Z295,Z295⟩,⟨(R Z1338 u74 74),Z5581,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z7697 u30 30) u94 94),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),Z4646,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5776,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2671 u60 60),Z3577⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5068 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1924,(R (R Z7016 u40 40) u104 104),Z1924,Z1924⟩,(R Z2880 u40 40),Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4212 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R Z5299 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2327,(R (R Z7440 u30 30) u94 94),Z2327,Z2327⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z341 79),Z4514,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u95 95),Z5622,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z7727 u30 30) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3327⟩,⟨⟨(R u15 Z632 15),(R Z4751 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1797,(R (R Z6724 u40 40) u104 104),Z1797,Z1797⟩,(R u113 Z2738 113),Z3635⟩,⟨⟨(R Z886 u22 22),Z5118,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1967,Z7217,Z1967,Z1967⟩,(R u49 Z2920 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4336,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,Z5464,Z1248,Z1248⟩,⟨Z2352,(R (R Z7586 u30 30) u94 94),Z2352,Z2352⟩,(R Z3203 u30 30)⟩,⟨⟨(R u88 Z396 88),Z4540,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5712,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R u49 Z2551 49),Z7766,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3417⟩,⟨⟨Z706,Z4802,Z706,Z706⟩,⟨(R u44 Z1832 44),Z6854,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u86 Z2783 86),Z3697⟩,⟨⟨(R Z966 u84 84),Z5156,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z7254,Z2015,Z2015⟩,(R u124 Z2992 124),Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25512 ok25512)
