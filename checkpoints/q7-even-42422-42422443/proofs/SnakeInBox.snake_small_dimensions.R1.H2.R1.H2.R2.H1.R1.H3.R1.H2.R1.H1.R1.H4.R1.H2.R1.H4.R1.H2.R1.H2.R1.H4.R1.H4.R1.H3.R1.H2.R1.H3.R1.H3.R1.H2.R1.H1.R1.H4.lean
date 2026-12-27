import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 9002983993249698086980) (lf 57349)) (node (lf 1053937981793255562) (lf 918820090991345692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 112158239785036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908754148) (lf 972892974139195400) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476885643) (lf 131954482479148) (lf 11476885643) (lf 11476885643)) (node (lf 3959791645) (lf 112155286831148) (lf 3959791645) (lf 3959791645)) (node (lf 123709890977997) (lf 1004400582834143244) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 7969939272735994298380) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 119857706909760) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 117653516058676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 1062972119015325738) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 129749620146212) (lf 3227941) (lf 3227941))) (node (node (lf 8117288054694580748428) (lf 900799095143497744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61028197556239) (lf 918844280247222336) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 1004423677276291154) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3391835) (lf 107763548586026) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 918841536031588368) (lf 972886378143219782) (lf 1597575)) (node (lf 11142328850567594819598) (lf 7896125283639350624284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101272279) (lf 1008923970718318676) (lf 15101272279) (lf 15101272279)) (node (lf 13872528070710259515480) (lf 801717702841630732) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86321394720901) (lf 1080971124630487086) (lf 86321394720901) (lf 86321394720901)) (node (lf 516151) (lf 112155823800364) (lf 516151) (lf 516151)) (node (lf 794719) (lf 122605478903828) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 990873288056274964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312389) (lf 1080973874818842696) (lf 10537312389) (lf 10537312389)) (node (lf 14497161414) (lf 1008918473160097844) (lf 14497161414) (lf 14497161414)) (node (lf 16577781959) (lf 909834883244310596) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 13153894436) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 918813493921579024) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 1135019264605519936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 972854491231649800) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 7748515314347014651954) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 89620667170844) (lf 1098989367538286666) (lf 4630683653)) (node (lf 133053390676130) (lf 8265105201110486532124) (lf 133053390676130) (lf 133053390676130)) (node (lf 120410684874907) (lf 9298240000213807661152) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 7748398199865981878284) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 113262784528438) (lf 5301985295) (lf 5301985295)) (node (lf 97926681115943860034904130) (lf 1080983764853276716) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 107764957872164) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 107762072190996) (lf 3187075) (lf 3187075))) (node (node (lf 1777825) (lf 113262784872526) (lf 1777825) (lf 1777825)) (node (lf 8634058124478159274122) (lf 1135024762163740724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 14966931530) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 16375513124) (lf 3211591) (lf 3211591))) (node (node (lf 6510092321) (lf 8265069165716397735952) (lf 6510092321) (lf 6510092321)) (node (lf 51132995625029) (lf 1135039055815114816) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 111055640756232) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 11946229810) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188959098322862084) (lf 4496719916) (lf 134156257230956) (lf 1188959098322862084)) (node (lf 11437512784544503480342) (lf 123151745187884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398229021) (lf 778248) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 882782499758440460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1224996691971784716) (lf 1008913531397734458) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 98531217821735768226848834) (lf 4295409716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 1564710) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 134150351650836) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 1080987068958376032) (lf 1286173) (lf 1286173)) (node (lf 112713566560397) (lf 8053588022) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 14764703807) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162451) (lf 13153894438) (lf 3162451) (lf 3162451))) (node (node (lf 10773348927598900822020) (lf 85765531271196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1761367) (lf 963880279473832008) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 1098976173398310920) (lf 66528306159701) (lf 66528306159701)) (node (lf 3424633) (lf 8117477227315245695044) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 117660831105059) (lf 1062957271447568452) (lf 155655)) (node (lf 24741897609229) (lf 1080949679992602652) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 8265123241897275113548) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 1098997064119549960) (lf 8121147495) (lf 8121147495))) (node (node (lf 42332338626571) (lf 138551552344108) (lf 42332338626571) (lf 42332338626571)) (node (lf 4362510365) (lf 123151745286188) (lf 4362510365) (lf 4362510365)) (node (lf 121510733389981) (lf 12818939916) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105595) (lf 8707836057283482812428) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 131952334995520) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 8053588020) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 882803389875388466) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 945849385739436068) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489035404) (lf 1080943082922672144) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 131405532717255) (lf 981894675969933376) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1099000919121363032) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 9002920928561263624234) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335443) (lf 981891930814890000) (lf 115462277578826) (lf 1335443)) (node (lf 131403384971407) (lf 918820093944234012) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 1080983764853276756) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 945832893064970252) (lf 2056315) (lf 2056315))) (node (node (lf 702640716170477700) (lf 10939269172) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1441222253865320480) (lf 1080976068271767596) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1843423) (lf 909832138022010900) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 801722100888158228) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 112163272949836) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233317385855918146) (lf 113255335444532) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642341) (lf 13154115652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 107759119400996) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 1008885487811166224) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 117653516222528) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 81366276538376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260771) (lf 9002893911361545863218) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221666949) (lf 927848736091652124) (lf 14093713490) (lf 13221666949)) (node (lf 3557187605) (lf 1134992876326813724) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 122604941836296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 7231925394598193938444) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 123158389325878) (lf 13892722831) (lf 13892722831)) (node (lf 97926681115943859833552900) (lf 1135030259721961516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909216) (lf 1564708) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 882786897804951572) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 123158389325908) (lf 3959644179) (lf 3959644179)) (node (lf 42336231399437) (lf 1080987063388209204) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 990902981514461258) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 990910671452045348) (lf 3342663) (lf 3342663))) (node (node (lf 1319057) (lf 9298167898639304491024) (lf 1319057) (lf 1319057)) (node (lf 46734814781461) (lf 8043699260418551283784) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 120952453365768) (lf 7718199347) (lf 7718199347)) (node (lf 3441009) (lf 945853785262669874) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188989885118226436) (lf 10939269164) (lf 8707854110164899299410) (lf 1188989885118226436)) (node (lf 855786745484361882) (lf 4295409708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555767837) (lf 12818645000) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 111060070252556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805715085) (lf 1135009371618508858) (lf 10805715085) (lf 10805715085)) (node (lf 98531217821735768159698950) (lf 102258876825652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 860285396771553322) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 8707809040083765051412) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 1135039060579942512) (lf 51129237020685) (lf 51129237020685)) (node (lf 130306960629957) (lf 900822184887844922) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630434348) (lf 852031) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3293523) (lf 1098987168514752550) (lf 3293523) (lf 3293523))) (node (node (lf 56628540137479) (lf 85767544537116) (lf 56628540137479) (lf 56628540137479)) (node (lf 103367511432038939215052822) (lf 8855446071655795523656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306045013) (lf 972885277557686280) (lf 66528306045013) (lf 66528306045013)) (node (lf 3539321) (lf 118760409858116) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 89619861700624) (lf 115462009143366) (lf 1106053)) (node (lf 59926403964941) (lf 7600959364060951412764) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332287332425) (lf 963883575726997582) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880279) (lf 7231790286609372577804) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217674757) (lf 107214061174830) (lf 42334217674757) (lf 42334217674757)) (node (lf 8389140509) (lf 918844280247222316) (lf 8389140509) (lf 8389140509)) (node (lf 139103322218653) (lf 1004421473555382284) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 1062926485121990668) (lf 2105535) (lf 2105535))) (node (node (lf 46732801187861) (lf 138551552344128) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333745221) (lf 109956800512052) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 12819251250) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 1098971775351734308) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 900799095143563280) (lf 778273) (lf 778273)) (node (lf 1071978770998050958) (lf 1135017065582231616) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 666609712007053320) (lf 7584210991) (lf 7584210991)) (node (lf 3342685) (lf 11409358890) (lf 3342685) (lf 3342685)))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 129755928952906) (lf 872488965)) (node (lf 16174669969) (lf 8043708243428550230044) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357961290) (lf 1135030259721961556) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332411) (lf 1062926485121433612) (lf 8255332411) (lf 8255332411))) (node (node (lf 918820095354028164) (lf 13086916660) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 614467) (lf 123151745450028) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1004418175557320724) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 1098959680723795988) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642899) (lf 1080976073842098252) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 117653516222516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 1004421477313478724) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 13288128548) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 900799095949033488) (lf 1826967) (lf 1826967)) (node (lf 981902380672499858) (lf 8053751872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 945837291111350280) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211625) (lf 9002902918560800620594) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1543577607) (lf 1008895937198424092) (lf 14496366680) (lf 1543577607)) (node (lf 64324987412501) (lf 102258474123308) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 14965587976) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067573) (lf 801717706465624076) (lf 8658067573) (lf 8658067573))) (node (node (lf 13892706439) (lf 107214866481210) (lf 13892706439) (lf 13892706439)) (node (lf 125907840311429) (lf 95661807009838) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 122609640030244) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 891794097059708948) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 1008923977362178134) (lf 12550643867) (lf 12550643867)) (node (lf 59929625468997) (lf 1135039055815114804) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 1098999263142838308) (lf 3342667) (lf 3342667))) (node (node (lf 319523) (lf 85766202294300) (lf 319523) (lf 319523)) (node (lf 51133264076821) (lf 9298077857433082495048) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 311304) (lf 16443662515) (lf 16443662515)) (node (lf 3539313) (lf 1062947375842918450) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2885902347) (lf 109964249595948) (lf 9003002018643323879512) (lf 2885902347)) (node (lf 9224227823600260169882) (lf 900822184887795756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 134155384815624) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975708) (lf 8707773006888699510796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1812111379) (lf 112161125400640) (lf 1812111379) (lf 1812111379)) (node (lf 118210990497927) (lf 1008908577555300404) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 909832139498405930) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 9002983966861419020308) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 702640711002193936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1062970472097464516) (lf 981886979388473402) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 15838576703) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424599) (lf 14496235558) (lf 3424599) (lf 3424599))) (node (node (lf 32438747504683) (lf 85769960456220) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415303) (lf 9298239987019668127816) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582258228) (lf 972886377069330440) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3391869) (lf 134153572876356) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 878304191582781456) (lf 129755660517446) (lf 1597573)) (node (lf 7315234829) (lf 8855337961075482624028) (lf 7315234829) (lf 7315234829)) (node (lf 103972048137830297584173128) (lf 8265123242996786741326) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926621122665) (lf 8117234002149041668108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000834017453136196747268) (lf 107214061338670) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8388976669) (lf 1008916274136809516) (lf 8388976669) (lf 8388976669)) (node (lf 1135030266232520860) (lf 1062954524816015372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 882786895388770324) (lf 2056383) (lf 2056383))) (node (node (lf 10182981059645083369476) (lf 109964249694280) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 119310502125765) (lf 1135017065582231604) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 990896933328093234) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 945853783786012708) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 79172890689552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618231379) (lf 981896874993221696) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 882782497342062600) (lf 16175194347) (lf 16175194347)) (node (lf 3440993) (lf 8707836073776157229098) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 107212853116956) (lf 9002983996548232970314) (lf 1409392645)) (node (lf 63225878470707) (lf 1008892084881096732) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 1008923972329013334) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 9395552268) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 107214866432054) (lf 1140973575) (lf 1140973575)) (node (lf 1663171) (lf 1008923970718318636) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 1099000914557960212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 97866467393556) (lf 17249050849) (lf 17249050849))) (node (node (lf 1777815) (lf 963883583041880142) (lf 1777815) (lf 1777815)) (node (lf 8634058124478226456770) (lf 8053751860) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 13289119814) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 14496235556) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 918813494458548240) (lf 4362346525) (lf 4362346525)) (node (lf 51133264076883) (lf 1135024762163740736) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200706664) (lf 93461307228168) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342697) (lf 9002920932959310135346) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355901063) (lf 1134996726765027356) (lf 129757136912476) (lf 13355901063)) (node (lf 64324987297813) (lf 113254932578348) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294605) (lf 122608700391432) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389566557) (lf 107761535320076) (lf 8389566557) (lf 8389566557))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 1026930679425286276) (lf 1135002771930906670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 129757338239012) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 118757188632596) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 12249124504285601153036) (lf 112155286831158) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662957) (lf 14496235583) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440975) (lf 882803388063301670) (lf 3440975) (lf 3440975))) (node (node (lf 1466531) (lf 1008892084880769052) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1008916274136907848) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 11945787400) (lf 16846315699) (lf 16846315699)) (node (lf 3309941) (lf 7969885260326791331908) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11476770955) (lf 13086916652) (lf 1099008059235991656) (lf 11476770955)) (node (lf 8389140539) (lf 1080966172666970156) (lf 8389140539) (lf 8389140539)) (node (lf 105181121531399715726983244) (lf 122604942032908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056887) (lf 120955675049996) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 113262784528448) (lf 5570453523) (lf 5570453523)) (node (lf 8486466157489772093634) (lf 109955995140148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 945860936517435434) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 9003074038853966594068) (lf 3473695) (lf 3473695))) (node (node (lf 121506840682645) (lf 8264843985735028801552) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854107422429315212) (lf 1135009369000771642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 16375513183) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211609) (lf 16375513126) (lf 3211609) (lf 3211609))) (node (node (lf 102816082649227) (lf 837755296893321244) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 963882476215369804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754148) (lf 14764703752) (lf 138554908754148) (lf 138554908754148)) (node (lf 3383707) (lf 8707809066472044118084) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 990899677141106756) (lf 90117)) (node (lf 1053944578863022218) (lf 85767544635420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 1135019264605585484) (lf 1777753) (lf 1777753)) (node (lf 16913440996) (lf 115455700910088) (lf 16913440996) (lf 16913440996))) (node (node (lf 13624369291) (lf 10939727916) (lf 13624369291) (lf 13624369291)) (node (lf 8389091373) (lf 5637668908) (lf 8389091373) (lf 8389091373)) (node (lf 139103322218715) (lf 882810539720867852) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 8117513225325939146764) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 119859854393408) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 119852807749684) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1098983323848310826) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 134148203528228) (lf 3260709) (lf 3260709))) (node (node (lf 990879889489084564) (lf 918813493921415184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12322848423038629232654) (lf 927851479636181056) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135039063399416012) (lf 115461539561554) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3440987) (lf 8707746001783609655338) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 927848735286345744) (lf 990900776652734534) (lf 1204363)) (node (lf 11745452175) (lf 8043699236229295472668) (lf 11745452175) (lf 11745452175)) (node (lf 14564384969) (lf 117655797940308) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164312) (lf 882782497342259212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112709673787525) (lf 107214061633582) (lf 112709673787525) (lf 112709673787525)) (node (lf 516143) (lf 963882476215304236) (lf 516143) (lf 516143)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 81370840072212) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 109964249989192) (lf 85771907383428) (lf 85771907383428)) (node (lf 14497161412) (lf 1080976068271767604) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018630) (lf 1004413780731969604) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522871) (lf 945863679390810148) (lf 3522871) (lf 3522871))) (node (node (lf 1826977) (lf 927820693310537744) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 113255335444544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 990868890009567240) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 7969876243231931924530) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 107212853215260) (lf 9003074068540780544074) (lf 4630814725)) (node (lf 133052920774802) (lf 8265123215508996046876) (lf 133052920774802) (lf 133052920774802)) (node (lf 138003407790235) (lf 1135030259722158176) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 8117333081340843999244) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 13086916662) (lf 9731956875) (lf 9731956875)) (node (lf 97926090784102505085681668) (lf 1135026961187029036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764448) (lf 122608700391460) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 7748515297854340235284) (lf 3219847) (lf 3219847))) (node (node (lf 118757994446996) (lf 1135020368882270286) (lf 118757994446996) (lf 118757994446996)) (node (lf 1679437) (lf 1008926169741606964) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 945866985240674378) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 990907372917112868) (lf 3227975) (lf 3227975))) (node (node (lf 1319069) (lf 981863889644453904) (lf 1319069) (lf 1319069)) (node (lf 64327672045651) (lf 138546787582016) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 294920) (lf 8255348851) (lf 8255348851)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 13086670892) (lf 972892975212986450) (lf 9740205138888510980100)) (node (lf 1531963) (lf 131948911951916) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1826824) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 8707745985290935238668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1224996691971784712) (lf 1080966176089964602) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 98530627489893313900199942) (lf 109955995058228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 1826854) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7969939277134040809492) (lf 3457297) (lf 3457297))) (node (node (lf 1946378261) (lf 123158389522528) (lf 1946378261) (lf 1946378261)) (node (lf 130306960629963) (lf 138546787123254) (lf 130306960629963) (lf 130306960629963)) (node (lf 110016824881924623630630988) (lf 14765514844) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195219) (lf 945863679390810150) (lf 3195219) (lf 3195219))) (node (node (lf 88255274414894044026257412) (lf 837755296490618908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103367511432038939215151174) (lf 9298122893429356281928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867109) (lf 891820483057057800) (lf 68727597867109) (lf 68727597867109)) (node (lf 3449251) (lf 8707773037675025088580) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 119859854393379) (lf 1098986069003403332) (lf 155659)) (node (lf 59926403964965) (lf 85769960554524) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348809) (lf 8855446073854818779212) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 129749620686856) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957921293) (lf 95668450787374) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389140533) (lf 131948912050220) (lf 8389140533) (lf 8389140533)) (node (lf 139103053766813) (lf 9396019212) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 9002983962463372509196) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 131954482479168) (lf 14161436819) (lf 14161436819)) (node (lf 57730333745223) (lf 138546787123252) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1004410480989077554) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 972870983906312228) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 79172890624016) (lf 270363) (lf 270363)) (node (lf 113813078204559) (lf 1008916274136809536) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 1062970471157170268) (lf 7584211051) (lf 7584211051)) (node (lf 3244381) (lf 115460130095146) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1597587) (lf 1008913528579162128) (lf 118760812511306) (lf 1597587)) (node (lf 1071961176664260750) (lf 9298077833243826683932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 119854821228628) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 972854491231846412) (lf 8389615731) (lf 8389615731))) (node (node (lf 7526974222789667537028) (lf 109964249595956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1597507) (lf 112158239719468) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 12819005460) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 882786895388786708) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237139) (lf 963882483530252364) (lf 1237139) (lf 1237139)) (node (lf 99739700883462732043010058) (lf 1008919572671742004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 14966882372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 1062957271447273508) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 1080943082922835984) (lf 1826971) (lf 1826971)) (node (lf 120410953375891) (lf 119852807913536) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 801722100888010760) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 7453376416366379712562) (lf 3309923) (lf 3309923)))) (node (node (node (lf 107762072780933) (lf 107212853379100) (lf 129756465823826) (lf 107762072780933)) (node (lf 7852171315) (lf 95661001654316) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029609626) (lf 105013292728328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 7453286323483111211020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222795) (lf 131954482479158) (lf 11745222795) (lf 11745222795)) (node (lf 125907840344261) (lf 131949449314348) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 778276) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 8707745989688981749780) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 131954482479188) (lf 6107389979) (lf 6107389979)) (node (lf 59929625469003) (lf 123153356161076) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 111063493050442) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 1062968266563715108) (lf 3162443) (lf 3162443))) (node (node (lf 1843361) (lf 85765396987932) (lf 1843361) (lf 1843361)) (node (lf 64327135158293) (lf 8265060189303468556360) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 6979616776) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 8117540267814424346674) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 4496818220) (lf 9003002015344788996178) (lf 1138699)) (node (lf 1126004372998078634) (lf 109955995058220) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057741) (lf 6980100104) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527069) (lf 7748542315054057996300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87970662170764) (lf 1135014320964337722) (lf 87970662170764) (lf 87970662170764)) (node (lf 118211393167559) (lf 900822184887795764) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 9002956945263654748180) (lf 3195157) (lf 3195157))) (node (node (lf 6241361941) (lf 138551552344184) (lf 6241361941) (lf 6241361941)) (node (lf 121509793800333) (lf 927843783054721082) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 1564776) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342675) (lf 13556596774) (lf 3342675) (lf 3342675))) (node (node (lf 10847144907794593103878) (lf 981870486713958428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748167) (lf 1008916275747618888) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 1098986069003108360) (lf 66528305913909) (lf 66528305913909)) (node (lf 3187075) (lf 120959433146436) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 878297594512916496) (lf 118760544075846) (lf 1138821)) (node (lf 3020201997) (lf 900805693018800156) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769429) (lf 981897974504915022) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217805837) (lf 900827139535339566) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557138461) (lf 109956800512044) (lf 3557138461) (lf 3557138461)) (node (lf 139103053652125) (lf 1004423672578670604) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 1098955282677825548) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 918844288233209928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 48933166948361) (lf 963880277192015924) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 11946156082) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 882803388063301668) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 918813493921480720) (lf 221207) (lf 221207)) (node (lf 1071978770998018190) (lf 927853678659469376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 76968229961736) (lf 7449960527) (lf 7449960527)) (node (lf 3318163) (lf 129753781469226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 89620667007004) (lf 134153975529546) (lf 1409359877)) (node (lf 1974417) (lf 8265069172313467502620) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357961242) (lf 138546787582036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 1098955282677268492) (lf 8255266875) (lf 8255266875))) (node (node (lf 918820095555379332) (lf 119859854393396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 680003) (lf 131948912214060) (lf 680003) (lf 680003)) (node (lf 12987084341976450695256) (lf 990896931314827284) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657969217) (lf 93468420816916) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 112163273244748) (lf 14429642887) (lf 14429642887)) (node (lf 120410416455883) (lf 119852807913524) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 107764958167108) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178821) (lf 1062958370958917668) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 8265042144118633463824) (lf 1564815) (lf 1564815)) (node (lf 1089988771729391762) (lf 138546787287104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657386792662171752) (lf 972858889278226440) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3228009) (lf 111062620389426) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 129756868477016) (lf 2617319431)) (node (lf 3557072917) (lf 4295393324) (lf 3557072917) (lf 3557072917)) (node (lf 53332555817037) (lf 105014769303560) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067565) (lf 8707664920497642422284) (lf 8658067565) (lf 8658067565))) (node (node (lf 13892968591) (lf 900827140340645946) (lf 13892968591) (lf 13892968591)) (node (lf 1026932878649893058) (lf 95663149187118) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942183) (lf 122610042732580) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 111060607123476) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 14698127515) (lf 14698127515)) (node (lf 51132458639373) (lf 138546787582004) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 14094426194) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 129749620686884) (lf 3391821) (lf 3391821))) (node (node (lf 352291) (lf 900805692213264412) (lf 352291) (lf 352291)) (node (lf 64327403610181) (lf 8265069196502723313736) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 11408850952) (lf 16577880275) (lf 16577880275)) (node (lf 3178869) (lf 1098976173398753330) (lf 3178869) (lf 3178869)))) (node (node (node (lf 5033517067) (lf 112161125400620) (lf 1098997064119681112) (lf 5033517067)) (node (lf 4362559541) (lf 102260219002924) (lf 4362559541) (lf 4362559541)) (node (lf 51132995575837) (lf 860268902083624972) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606910172) (lf 9002920912068589207564) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3422724115) (lf 112155286855744) (lf 3422724115) (lf 3422724115)) (node (lf 127008023109831) (lf 1080966172666970164) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 12819185706) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990873288862040084) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 7379400270195359711248) (lf 121506572230805) (lf 121506572230805)) (node (lf 990904631520952460) (lf 1008908577555349562) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639757) (lf 15838576735) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473751) (lf 14764703782) (lf 3473751) (lf 3473751))) (node (node (lf 90068884532267570048622626) (lf 1134992876326256668) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 119311441649815) (lf 1135017065582624840) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434528969722038816768052) (lf 13556596744) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3416479) (lf 7969939303522319876164) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 89619861864464) (lf 134153707094086) (lf 1138823)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438565960) (lf 8855419053356566134862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528306077785) (lf 8707529812508821061644) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86321394720907) (lf 963877534318641198) (lf 86321394720907) (lf 86321394720907)) (node (lf 11658900732827557789724) (lf 1080973869248479276) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 9298167940976811278492) (lf 1062972117002059788) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023663) (lf 9932406804) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 963880284506996808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 118760746303684) (lf 112155823800372) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274535) (lf 1004423675128807474) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 972875381952888868) (lf 3227955) (lf 3227955))) (node (node (lf 1319067) (lf 1134986279256490000) (lf 1319067) (lf 1319067)) (node (lf 63227757764691) (lf 1008918473160097856) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194343) (lf 891789696731021320) (lf 16175194343) (lf 16175194343)) (node (lf 3473761) (lf 8707854088174666743850) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 107212853133340) (lf 8707854105766852788298) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 85769960718364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 9298167937122211463254) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 1062926485121449996) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 13086752822) (lf 3154255887) (lf 3154255887)) (node (lf 1728707) (lf 1080981565829988396) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450662432) (lf 14965588004) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248952545) (lf 7969795161945964691476) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319061) (lf 981897981551394894) (lf 1319061) (lf 1319061)) (node (lf 8043708269824413548682) (lf 138546787287092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 13288333382) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 14764703780) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 8265060158517142978576) (lf 6509830173) (lf 6509830173)) (node (lf 48933972369477) (lf 1135026961187029056) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194349) (lf 97859890610184) (lf 16175194349) (lf 16175194349)) (node (lf 3178861) (lf 115460666966066) (lf 3178861) (lf 3178861)))) (node (node (node (lf 108861718642823) (lf 1135014318951071772) (lf 134155183489116) (lf 108861718642823)) (node (lf 30239992635415) (lf 5637570604) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 111063492804616) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389501021) (lf 7748515293456293724172) (lf 8389501021) (lf 8389501021))) (node (node (lf 18143082815497) (lf 107214866645050) (lf 18143082815497) (lf 18143082815497)) (node (lf 1026932878448541828) (lf 918829986595995694) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 134155384815652) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 120956211920916) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 12249124504285601103884) (lf 113254932676662) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 14497079384) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 11945787430) (lf 3457359) (lf 3457359))) (node (node (lf 10773132750418740527108) (lf 1080949679992438812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 51132995510293) (lf 109959216529480) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 972875381952888840) (lf 16309182643) (lf 16309182643)) (node (lf 3342709) (lf 111063828348996) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13624254603) (lf 119859854393388) (lf 13624254603) (lf 13624254603)) (node (lf 3959857197) (lf 102262634922028) (lf 3959857197) (lf 3959857197)) (node (lf 105180088500219139439820828) (lf 122604942049292) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056879) (lf 9396092940) (lf 1056879) (lf 1056879))) (node (node (lf 10134659219) (lf 10939433024) (lf 10134659219) (lf 10134659219)) (node (lf 7896134315035445444742) (lf 112155286831156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852597349) (lf 990896932791222314) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 93461307244580) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682637) (lf 702640714760290320) (lf 121506840682637) (lf 121506840682637)) (node (lf 1062970472097415308) (lf 9298059835337991585850) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 16376389748) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277145) (lf 1098993765584617510) (lf 3277145) (lf 3277145))) (node (node (lf 129205167055019) (lf 7379535384781250838556) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191327264458147414166) (lf 981896874993287244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754148) (lf 851976) (lf 138554908754148) (lf 138554908754148)) (node (lf 3408255) (lf 9002956971651933814852) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 13086752803) (lf 8707854102468317904964) (lf 155653)) (node (lf 8633913991695749628042) (lf 963856087936139292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1098993765584617480) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 13087211564) (lf 13624500363) (lf 13624500363)) (node (lf 8389091357) (lf 117653516058668) (lf 8389091357) (lf 8389091357)) (node (lf 123709890977949) (lf 1004410478438940684) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 9002956940865608237068) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 123156241842240) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964805) (lf 123151745286196) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1099000916034355242) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 882798990016725028) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084556) (lf 79170474704912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12322920488879339945998) (lf 109956800512064) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598604) (lf 1062964973599031378) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473755) (lf 108863060230186) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 107212048072720) (lf 1062958370959196230) (lf 1335435)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 1135024762163740756) (lf 15101272265) (lf 15101272265)) (node (lf 13872528070710259417176) (lf 891789696731217932) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 112710479126669) (lf 1135014320159031342) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564859) (lf 981896874993221676) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 860285395295158292) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1062930883167944724) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 112158239719476) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 13153894463) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 972885277557686308) (lf 3244349) (lf 3244349))) (node (node (lf 1269911) (lf 79170474868752) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 963883575726948416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 76972793364488) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 882803390479368242) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 118761349382226) (lf 10000375941)) (node (lf 1089973376418857106) (lf 9298140883638609985564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 1135039055815180400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 765688909446594572) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 117660831105078) (lf 9731956871) (lf 9731956871)) (node (lf 97926681079912863791333380) (lf 1080987063388209196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 122609103093796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 7969876226739257507860) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 117660831105108) (lf 1269787) (lf 1269787)) (node (lf 51132458688581) (lf 119854821228596) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 1004418179181199434) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 115455700910116) (lf 3260743) (lf 3260743))) (node (node (lf 10805813393) (lf 8265123208911926280208) (lf 10805813393) (lf 10805813393)) (node (lf 51132995624981) (lf 918844280784126024) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 115454224138248) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 134152364916786) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188989884648439812) (lf 102265520603180) (lf 8707836095766389784658) (lf 1188989884648439812)) (node (lf 3959840811) (lf 8053489708) (lf 3959840811) (lf 3959840811)) (node (lf 53332555767885) (lf 122610042732552) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719085) (lf 9002893890470824935436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1224996691971768328) (lf 1080971125435793466) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 98531217785703672605851654) (lf 112155286749236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 122610042732582) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8117513229723985657876) (lf 3490065) (lf 3490065))) (node (node (lf 2214830101) (lf 1135030264486920288) (lf 2214830101) (lf 2214830101)) (node (lf 121509793849485) (lf 119852807913526) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630956) (lf 14764728412) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227987) (lf 1098986069003108390) (lf 3227987) (lf 3227987))) (node (node (lf 30239724199943) (lf 85766202359836) (lf 30239724199943) (lf 30239724199943)) (node (lf 103366625961301253300994070) (lf 8265123239698251857992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867093) (lf 13153894408) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473785) (lf 9002920942854914785348) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 138551552344099) (lf 9003074065242245660740) (lf 548875)) (node (lf 3020251149) (lf 1134992876326354972) (lf 3020251149) (lf 3020251149)) (node (lf 66526963769431) (lf 1008918474770874444) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 134148204068872) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 107214061092910) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444829) (lf 8053588012) (lf 4362444829) (lf 4362444829)) (node (lf 139103322218701) (lf 14966423564) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105583) (lf 8707854071681992327180) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 13087211584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964745) (lf 918844280247222324) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 909832140035276850) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 990885382684229668) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 837748699420852240) (lf 270359) (lf 270359)) (node (lf 1071978770998051014) (lf 1080973869248479296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 134153237332072) (lf 7584211047) (lf 7584211047)) (node (lf 3277149) (lf 118758665027626) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7158066364012550996100) (lf 1080971122617221136) (lf 120959835799626) (lf 7158066364012550996100)) (node (lf 1433745) (lf 927827290783072284) (lf 1433745) (lf 1433745)) (node (lf 67626072694859) (lf 1135026961187029076) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 990868890009763852) (lf 8389615707) (lf 8389615707))) (node (node (lf 918813498284261508) (lf 112163272884276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 565315) (lf 117653516222508) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 9932890132) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 9932423188) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237127) (lf 981896882039767116) (lf 1237127) (lf 1237127)) (node (lf 99740291179273090748661770) (lf 113257751363636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044900) (lf 945863680263340100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 1098986069003108388) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 79172890787856) (lf 1237135) (lf 1237135)) (node (lf 133605092909203) (lf 123151745450048) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 882786895388639240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342691) (lf 108863597101106) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 134154512400466) (lf 1105927)) (node (lf 29140480991253) (lf 95661806960684) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 122605478772744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615733) (lf 97865930522636) (lf 8389615733) (lf 8389615733))) (node (node (lf 13892706443) (lf 138551552344118) (lf 13892706443) (lf 13892706443)) (node (lf 112713432342661) (lf 1135039055815114796) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 1826852) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 9002893894868871446548) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 13087211604) (lf 10537361555) (lf 10537361555)) (node (lf 51132458688525) (lf 1135030259721961524) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1062960575552520266) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 1098997064119549988) (lf 3244363) (lf 3244363))) (node (node (lf 15100813457) (lf 85765531205660) (lf 15100813457) (lf 15100813457)) (node (lf 51133264076869) (lf 8855355999663247949896) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 129749620129800) (lf 16846332147) (lf 16846332147)) (node (lf 3482023) (lf 972875383026942002) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885787659) (lf 13086752812) (lf 1098993765584797778) (lf 2885787659)) (node (lf 1126004372998078618) (lf 123151745204268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555702301) (lf 129755190755336) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131228) (lf 7969903243938975268876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1204243) (lf 109964249595968) (lf 1204243) (lf 1204243)) (node (lf 113812943986823) (lf 927843783054671924) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8117540251321749930004) (lf 3277077) (lf 3277077))) (node (node (lf 6241361933) (lf 702640709660016656) (lf 6241361933) (lf 6241361933)) (node (lf 130305886822541) (lf 102260219052090) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623227781164) (lf 852063) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359063) (lf 1098989367538040870) (lf 3359063) (lf 3359063))) (node (node (lf 10847144912192639614982) (lf 1008892084880834588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804250415315) (lf 9298167929425630068808) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 13288128520) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 13154189380) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 107212047826960) (lf 120959567364166) (lf 1204357)) (node (lf 7315234853) (lf 8043681221830785957916) (lf 7315234853) (lf 7315234853)) (node (lf 66526426865737) (lf 1008919572671791182) (lf 66526426865737) (lf 66526426865737)) (node (lf 135805928259798) (lf 81373255860236) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 80999653353768227677749252) (lf 918841538044854318) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8389042221) (lf 963880277192015916) (lf 8389042221) (lf 8389042221)) (node (lf 1135030266232520908) (lf 105012756545548) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056431) (lf 9003074034455920082956) (lf 2056431) (lf 2056431))) (node (node (lf 10182981046450943836164) (lf 927851487487967304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259970569) (lf 1008916274136809524) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1004418177570586674) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 909824986230177828) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 79170474770448) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 112155823800384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 765688905285599240) (lf 7449927759) (lf 7449927759)) (node (lf 3375457) (lf 134151828045866) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 107212853051420) (lf 8117513259410799607882) (lf 2483101701)) (node (lf 16107552912) (lf 963856087936303132) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 765688905285812236) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 131954482479156) (lf 1171471) (lf 1171471)) (node (lf 1614019) (lf 8053751852) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517664) (lf 105013293416468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657838145) (lf 8707628896098669903892) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237141) (lf 1135019269370642508) (lf 1237141) (lf 1237141)) (node (lf 113813212455051) (lf 123151745450036) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860028488) (lf 1062972120760156228) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195205) (lf 13556596772) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627507527822) (lf 8855337954478412857360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970752647314) (lf 1008923970718318656) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723052) (lf 1062930883167813640) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260777) (lf 7969903264829696196658) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 134154915053656) (lf 4764803079)) (node (lf 7852171301) (lf 109955995041836) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057755) (lf 105015306240008) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 9002812825677532119052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 918841538850160698) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 918844288368394372) (lf 1008901980485484590) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942187) (lf 122610311200804) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 8707773011286746021908) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 117660831383638) (lf 12550627475) (lf 12550627475)) (node (lf 59928551661581) (lf 102258876825654) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 14093639762) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359055) (lf 134148204068900) (lf 3359055) (lf 3359055))) (node (node (lf 417827) (lf 85767544471580) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 963880277192114248) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 1062942977795899400) (lf 16577880243) (lf 16577880243)) (node (lf 3195253) (lf 7453376426261984362564) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9597722763) (lf 112163272884268) (lf 9003074076237361938520) (lf 9597722763)) (node (lf 4362559533) (lf 981886979388424236) (lf 4362559533) (lf 4362559533)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 115458116829196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570207763) (lf 112163272884288) (lf 5570207763) (lf 5570207763)) (node (lf 118211393151111) (lf 102262634922036) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 11409285162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230797) (lf 7526974222785304559632) (lf 121506572230797) (lf 121506572230797)) (node (lf 1062962225558880396) (lf 1080966172667019322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 15839518828) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490135) (lf 852006) (lf 3490135) (lf 3490135))) (node (node (lf 90068884478223274941366282) (lf 918820090991263772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164807) (lf 927853679062138956) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676543674628493180980) (lf 14093533192) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3506557) (lf 8117513256112264724548) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 107212047908880) (lf 7969939304621831503942) (lf 1204359)) (node (lf 61026049810471) (lf 7600977378459460927516) (lf 61026049810471) (lf 61026049810471)) (node (lf 12691900407449987498068) (lf 8855446074954330406990) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445950943320) (lf 9002677717688710758412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 112709673787531) (lf 981891932828155950) (lf 112709673787531) (lf 112709673787531)) (node (lf 532543) (lf 109959216431148) (lf 532543) (lf 532543)) (node (lf 1135028616763637916) (lf 1099000914021089292) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023615) (lf 945837291111481364) (lf 2023615) (lf 2023615))) (node (node (lf 10182981059645553156100) (lf 981894683016511560) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 13490503876) (lf 963882476215304244) (lf 13490503876) (lf 13490503876)) (node (lf 6912794663) (lf 1062972119552196658) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 990889780730806308) (lf 3326259) (lf 3326259))) (node (node (lf 1319063) (lf 79169132609552) (lf 1319063) (lf 1319063)) (node (lf 47834460741651) (lf 1080976068271767616) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194319) (lf 909804095508938760) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 1098971775352242218) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 9003002010946742485066) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 1134992876326518812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 8855446081551400173658) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 7231889365801174908940) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 109964249595958) (lf 5301739535) (lf 5301739535)) (node (lf 1613893) (lf 117655797940268) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 122606955348004) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304157569248) (lf 801722104512135188) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14563942549) (lf 1008919579315667022) (lf 14563942549) (lf 14563942549)) (node (lf 8634004080183119200394) (lf 1008923970718318644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 852004) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 918813496874467344) (lf 4362346513) (lf 4362346513)) (node (lf 64327403610195) (lf 123153356161088) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952557) (lf 107756703219720) (lf 17248952557) (lf 17248952557)) (node (lf 3195245) (lf 118759201898546) (lf 3195245) (lf 3195245)))) (node (node (node (lf 40133315338247) (lf 95668450738220) (lf 15838576744) (lf 40133315338247)) (node (lf 65424633258023) (lf 117653515960364) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 122609103093768) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 7969876222341210996748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035172900632860393480) (lf 981891933633462330) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630279) (lf 95663149285422) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 122608700391462) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 9932963860) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 119859854639194) (lf 14698373275) (lf 14698373275)) (node (lf 121509793849541) (lf 5637668918) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 14496292952) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 972875381952888870) (lf 3490127) (lf 3490127))) (node (node (lf 10773348927599370608674) (lf 85769960390684) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 64327672045589) (lf 1135017065582329928) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 97863514603528) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 7748542345840383574084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 123156241842220) (lf 11476787339) (lf 11476787339)) (node (lf 3959857181) (lf 1135009369000722476) (lf 3959857181) (lf 3959857181)) (node (lf 105181121531399715726917660) (lf 860280996711710732) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056863) (lf 129751768203276) (lf 1056863) (lf 1056863))) (node (node (lf 10403094675) (lf 13086916672) (lf 10403094675) (lf 10403094675)) (node (lf 8486430125394151096454) (lf 113254932676660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 105014769811498) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 107756703236132) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 79168327221264) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 918836584202731578) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1004421478253002834) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293529) (lf 134148204068902) (lf 3293529) (lf 3293529))) (node (node (lf 837765199679471754) (lf 9297996768450533867548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061571222) (lf 1008918473160163404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16913441010) (lf 15838576648) (lf 16913441010) (lf 16913441010)) (node (lf 3441023) (lf 972885278631592004) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 13086916643) (lf 9003002007648207601732) (lf 90119)) (node (lf 3020251173) (lf 1008892084880932892) (lf 3020251173) (lf 3020251173)) (node (lf 48934106603593) (lf 963882478497087564) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147507) (lf 118754235842568) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 138549404860460) (lf 1155085) (lf 1155085)) (node (lf 4362510381) (lf 119852807749676) (lf 4362510381) (lf 4362510381)) (node (lf 139103053766861) (lf 9395757068) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457138689183988937637950) (lf 972854492306014220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 123158389325888) (lf 12013756563) (lf 12013756563)) (node (lf 57729259987013) (lf 131948912050228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 882810542271004722) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 11408850980) (lf 3326245) (lf 3326245))) (node (node (lf 990878240020267148) (lf 1008885487811002384) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12322920488879339913230) (lf 963880277192015936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399366860) (lf 1099000918718709842) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3490139) (lf 111062083518506) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 963877532305375248) (lf 1098987168515031110) (lf 1597579)) (node (lf 16040452239) (lf 8855355975473992138780) (lf 16040452239) (lf 16040452239)) (node (lf 123159866687688) (lf 1008926169741606996) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710125199448) (lf 9395535884) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 112710479093893) (lf 102265520603188) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564847) (lf 1008918473160097836) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1098959680723779604) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838659603) (lf 927853686511222860) (lf 5838659603) (lf 5838659603)) (node (lf 50033081294923) (lf 1135019264605519924) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243913) (lf 13154902084) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 990899676335603748) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 963849490866372624) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 113257751363648) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 1062926485121237000) (lf 16040714415) (lf 16040714415)) (node (lf 3228003) (lf 8707746006181656166450) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221601413) (lf 918841536836894748) (lf 120960372670546) (lf 13221601413)) (node (lf 3557187621) (lf 9298167905236374257692) (lf 3557187621) (lf 3557187621)) (node (lf 8191345281055680184474) (lf 105012755791880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 9002776796880513089548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 119859854393398) (lf 11745239183) (lf 11745239183)) (node (lf 97926681115941660810297348) (lf 123153356161068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 516132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 119859854393428) (lf 6107144219) (lf 6107144219)) (node (lf 59928551710789) (lf 1135026961187029044) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1004421477716131914) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 1098993765584617508) (lf 3293511) (lf 3293511))) (node (node (lf 15100813469) (lf 1008885489422041104) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158341) (lf 7896125307828606435400) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 118753161674760) (lf 7852679219) (lf 7852679219)) (node (lf 3408241) (lf 7969939293626715226162) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188989885118226438) (lf 107214866432044) (lf 9002984000946279481426) (lf 1188989885118226438)) (node (lf 102816351084699) (lf 138546787024940) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 120959097602056) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 108861046964236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956877) (lf 107214866939962) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821732469624815622) (lf 123151745204276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 134155384815654) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 945837292588253204) (lf 3522833) (lf 3522833))) (node (node (lf 1946329101) (lf 131954482544752) (lf 1946329101) (lf 1946329101)) (node (lf 130305886871693) (lf 123151745450038) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 14967079004) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277139) (lf 13288128550) (lf 3277139) (lf 3277139))) (node (node (lf 56628540203047) (lf 900805692213329948) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151126) (lf 9298140907827865796680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 945863679390810120) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506553) (lf 115461874925636) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 111063962566726) (lf 77978150488493595035746308)) (node (lf 7315234859) (lf 7527172387765978988572) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882121) (lf 9298167931624653324364) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217707533) (lf 95668450885678) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389140525) (lf 138546787123244) (lf 8389140525) (lf 8389140525)) (node (lf 123709890863261) (lf 1004418175020449804) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105567) (lf 9003001976861882023948) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 138549404860480) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 927851479636181044) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1004413779524010034) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 93465468026916) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 79169132593168) (lf 270351) (lf 270351)) (node (lf 999912930287337614) (lf 109959216431168) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 1099008064269221996) (lf 7584211023) (lf 7584211023)) (node (lf 3293533) (lf 120957688315946) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1089541) (lf 107212048367632) (lf 13556842570) (lf 1089541)) (node (lf 1974447) (lf 7896134290838605381660) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 123153356161108) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 76972793561100) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095555379338) (lf 113262784528436) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 581699) (lf 119852807913516) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 14966489108) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 945837291111497748) (lf 8658034753) (lf 8658034753))) (node (node (lf 1761431) (lf 1008918479804039244) (lf 1761431) (lf 1761431)) (node (lf 99740291233316286277107722) (lf 1135020364117164084) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282160193960349040712) (lf 1004418178778546244) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 909835981346619428) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 7527172381168909221904) (lf 1564823) (lf 1564823)) (node (lf 1089990970954113218) (lf 131948912214080) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084186217) (lf 9932275720) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178857) (lf 8117459203021131530290) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006706695) (lf 981891931620196380) (lf 120960775323736) (lf 1006706695)) (node (lf 64324987412517) (lf 3624304684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 14965571592) (lf 1810525) (lf 1810525)) (node (lf 8389615725) (lf 7969795157547918180364) (lf 8389615725) (lf 8389615725))) (node (node (lf 11745222791) (lf 102265520652346) (lf 11745222791) (lf 11745222791)) (node (lf 125907571875973) (lf 138546787581996) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 115461539381284) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 138551552344148) (lf 10537361547) (lf 10537361547)) (node (lf 59928551710733) (lf 131949449314356) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1098989372571549770) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 1062970465587003428) (lf 3260747) (lf 3260747))) (node (node (lf 303139) (lf 837755296490553372) (lf 303139) (lf 303139)) (node (lf 64327672078421) (lf 918844283200045128) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 134148203511816) (lf 16443662547) (lf 16443662547)) (node (lf 3506545) (lf 9003001997752602951730) (lf 3506545) (lf 3506545)))) (node (node (node (lf 5033271307) (lf 109962102112300) (lf 9003074072938827055186) (lf 5033271307)) (node (lf 1126004372998013082) (lf 102258876825644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057693) (lf 134153237331976) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 8117477196528920117260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1543675923) (lf 112155286831139) (lf 1543675923) (lf 1543675923)) (node (lf 127008023060679) (lf 102260219002932) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1004410480452206634) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8707836061681529323540) (lf 3293461) (lf 3293461))) (node (node (lf 85837127537679366701088780) (lf 702640710196887568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 130306960629901) (lf 963872580610555962) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 1826920) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408215) (lf 14093533222) (lf 3408215) (lf 3408215))) (node (node (lf 1400875) (lf 1080949679992504348) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 1080973869785677896) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389332) (lf 945864778902454280) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375485) (lf 129755526299716) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 13288407110) (lf 1335429)) (node (lf 59926403915789) (lf 8265042150715703230492) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769417) (lf 113257751412814) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440393833) (lf 7748299120674179547148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000834017446539126980612) (lf 927848737299611694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389042205) (lf 981894675969933356) (lf 8389042205) (lf 8389042205)) (node (lf 1008927827197264028) (lf 122604942589964) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056415) (lf 81366410887188) (lf 2056415) (lf 2056415))) (node (node (lf 10182981059645553156114) (lf 109962102210632) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 57730333745161) (lf 1080973869248479284) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1004421476105519154) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 11945787428) (lf 3522863) (lf 3522863))) (node (node (lf 778255) (lf 1008885487811067920) (lf 778255) (lf 778255)) (node (lf 1728595) (lf 963882476215304256) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 801717702841434120) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 8707809052178392956970) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 8707836091368343273546) (lf 4630585349)) (node (lf 32439284441139) (lf 981870486714220572) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 981902374564741206) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 801717702841647116) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 138551552344116) (lf 1140973579) (lf 1140973579)) (node (lf 1630403) (lf 138546787287084) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537184) (lf 1062954525352886292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 7231925398996240449556) (lf 17249050865) (lf 17249050865))) (node (node (lf 14563860629) (lf 113262784577614) (lf 14563860629) (lf 14563860629)) (node (lf 120410282221707) (lf 131948912214068) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 1099000917779185732) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 14093533220) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 9298059812248247402512) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 117655797940288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723048) (lf 1098959680723648520) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309929) (lf 909824988243640370) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 107212853674012) (lf 14764802140) (lf 13355835527)) (node (lf 7852171285) (lf 112155286732844) (lf 7852171285) (lf 7852171285)) (node (lf 53332555816989) (lf 122607492284424) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566573) (lf 7453367388276404027404) (lf 8389566573) (lf 8389566573))) (node (node (lf 1187857) (lf 927843788759089210) (lf 1187857) (lf 1187857)) (node (lf 8412634141899923931268) (lf 95665565106222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 12818645028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 115458653700116) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468941) (lf 109955995140150) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712109) (lf 14966997074) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408207) (lf 1099008059235991588) (lf 3408207) (lf 3408207))) (node (node (lf 1400995) (lf 981870486713892892) (lf 1400995) (lf 1400995)) (node (lf 64327403610133) (lf 981894675970031688) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 882803388063301640) (lf 16846315731) (lf 16846315731)) (node (lf 3277173) (lf 108864805060676) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10403029131) (lf 113262784528428) (lf 9003074078436385194076) (lf 10403029131)) (node (lf 4362559517) (lf 1008908577555300396) (lf 4362559517) (lf 4362559517)) (node (lf 68725718491165) (lf 105012755988492) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609204256988) (lf 118756651761676) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5570256915) (lf 113260637044800) (lf 5570256915) (lf 5570256915)) (node (lf 127008023044231) (lf 1135009369000722484) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 14966669354) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1098959680724336660) (lf 3440927) (lf 3440927))) (node (node (lf 88521223348365) (lf 702640712344371216) (lf 88521223348365) (lf 88521223348365)) (node (lf 1062970472097464460) (lf 102262634971194) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 16376127604) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178841) (lf 15838576678) (lf 3178841) (lf 3178841))) (node (node (lf 90068884532266470469812234) (lf 85767544553500) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116066455) (lf 8265069198701746569292) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187076642734132) (lf 14496235528) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3359103) (lf 945863680867319876) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 900827137522073616) (lf 945864780378947654) (lf 1335431)) (node (lf 11142328850567594852366) (lf 918820091528314908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622509769) (lf 981902372551442516) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259515496) (lf 76968364376076) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 112710479093899) (lf 1008913530592428078) (lf 112710479093899) (lf 112710479093899)) (node (lf 516155) (lf 1135017065582231596) (lf 516155) (lf 516155)) (node (lf 1135030266232406172) (lf 105013292859412) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1958079) (lf 972858889278357524) (lf 1958079) (lf 1958079))) (node (node (lf 10537312403) (lf 1008916280780783688) (lf 10537312403) (lf 10537312403)) (node (lf 118760746303684) (lf 981896874993221684) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 97863514603556) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 900799095143661584) (lf 1319055) (lf 1319055)) (node (lf 63228026200147) (lf 112158239719488) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943823) (lf 9395339272) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 107764085456946) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 878304192388087836) (lf 1062960569982451786) (lf 2483200005)) (node (lf 102266595197074) (lf 8043744272225569259548) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733373595) (lf 9298167939321234718810) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 93467883945996) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239495) (lf 112163272884278) (lf 3154239495) (lf 3154239495)) (node (lf 46734412161093) (lf 1008926169741606956) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 122607492284452) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 1777813) (lf 1080977173353726030) (lf 1777813) (lf 1777813)) (node (lf 8634058123378647646346) (lf 1080981565829988404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 13556768842) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 15838576676) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 8043708236831480463376) (lf 6509830161) (lf 6509830161)) (node (lf 48933972369429) (lf 1135030259721961536) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541484) (lf 108856349065224) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244397) (lf 120958225186866) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133315338245) (lf 10939170860) (lf 16375513192) (lf 40133315338245)) (node (lf 11437512784544503578646) (lf 119852807651372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605901) (lf 1564680) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 8117450174931155845132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1224988445433233416) (lf 1008908582051905594) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 47834058006599) (lf 102258474139700) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 122608834625574) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 129752305074196) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 130305886871749) (lf 123151745286198) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 14967046232) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539279) (lf 1062947375842476070) (lf 3539279) (lf 3539279))) (node (node (lf 10773348923200854310916) (lf 1134992876326191132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327135043605) (lf 8265105225299742343240) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 1062947375842476040) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375481) (lf 7969903274725300846660) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624270987) (lf 123158389325868) (lf 13624270987) (lf 13624270987)) (node (lf 8389091381) (lf 109955995140140) (lf 8389091381) (lf 8389091381)) (node (lf 105181121517887267174711324) (lf 860285394758287372) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1007735) (lf 134149814779916) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 117660831105088) (lf 12013707411) (lf 12013707411)) (node (lf 8486466154191170060422) (lf 5637668916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 1062954526829281322) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 311332) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 79169132527632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 61028197556295) (lf 9298167921729048674362) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 990907379560972370) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359067) (lf 7969795174040592597034) (lf 3359067) (lf 3359067))) (node (node (lf 1053944579064422562) (lf 900805692213428252) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061472918) (lf 1080976068271833164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443654372) (lf 16375513096) (lf 16443654372) (lf 16443654372)) (node (lf 3473791) (lf 8707836088069808390212) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p29488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1136255844c889312ac22444478956111a225c4ab0895422e15c908a898712a426144c189521302263c4a9098d45be15d916e8b4b075c2d250fd83b243f28c9c04921351dd63cf87748e431f8c3904eb182a205fa757ceaf1d614646111807d04011f6637787d88f63143c3d8518f8ade15d427a518d819e032c01642c7855a0b1a8c5c4a10d6a12da8c4d189077a0f5c1e98ec2a31346241e583c71d89462677183df1fe53d8e31d848b0ce10ece15d83b29d5f462475783df1ec546261e583c71d55461e1e58ff4a30b0f7c1e58ff6a3071ab4252918107321dfc3c087f90fe61e543b79149031a0f9a8c0c14b0c6a0e6421951678c7a09aa793d1671e463a641e28f268977128425d459b895a12a421345998b36166427a517f829a00b28bec4a10d5a452430e917b8f321f863f187e0a29b12840dd8469096d39ce1a383551ce541ae7669001077e3fea803cef5200e0f248354f7b855a010408c914d058d0ece2ed83b29d633ac47bd83c91ec90ece08583b2a2f3243413b88e6a2ef01148605175895210940e586b90989433602390cc84db0a9413642db86ba0b6a8b9c1c3034a060a8b8c101076945be25584ad075d08ee0ea823aa2db0efc1e48de8a2d70aec08083b2a2d318f41365167a2ce3a741e08ea0a2cf0f6c1e48f42a2031adc880516585760eca8b1c53122c301943dbc7b70dab1e4c36a426f854a09ba810c2a50c7a09ba7fec151030916962a78085040516862d285a109e90b0e15682c29fb3074c03681f689931aec2644e8d935e283c0458a909cdf39bc7fe830f1fb139be18a83092041395e72b8e6f1cbe0d1c7464e6f9cae39bc1a28e629ce30c5427e82c69cdf0d2c72bce711cde0d4472b515f825e0ff28aec34d069240128adc03d22a545660cd81a50285455e15285cd0ba209aa8aac1d300e607da8a9c50305911cee3c9873aa2a303d401f82590796431c8a7d0c302311bbe3c986eea29b1cf4378c7270de1452e27184e50c8d452620984b68ee712943aa875b0ff21f34370877301c206341f451478b220a8c05d821ea28b128435884b8a287140432b856aa28342b437e513f856e12bc2568300a27b08ac03f80d3067944ee03981f48e331fac38c4c0fa27615742af8c0ea2772a9c2ad8ac8a27303240755137a26e3fbc2839060a26f14042818ff0a26b042c1db425f8542097a899c6d10e69441614e9104a26300dc162512f856e015c0698300a25b3fa41aa8e76a25701ec19d512982a6053c19d51278756304a389c7f90e2544960d081b301d5448e25084b902de1e5c379c7f30de542d685a8754a24318e431b84f48167151c2d440af815e004c059511f80f60cf288ed11b1fde444c7ed511ba2360d241a38e7ca23740c41aa8e68a233379488bcdfd068e37ca88ac63b091619ca889c34f068e39621c8c4af01a60e42888c07b067d443e6f28dfd06aa367a886d10d1fde0d4c73e510d86a20d5c72c510b9cf241641aa8feaa21312840e091050972441e396879d8f3e1e72882c1c10551440e02280fb005944062cc86a0a1ff12ac15286450d4143f62ed810b048506262e585fe830f061c0cd8188a1cf135c873856aa1f709441ef80f3023543e627f81e0a1ef077c87ac06321e71bfc368c7ed0da143c602a8064a1df18f435050ed8f7e1c02875c65506ae15aa874c6c10e65439e3dd87eb0f45439632a83dd0be9438e0e7803b042e078a870c5390acd437e0b0811aa1bb073c12a820703c5436e29d82110acd4366162856b21af1cdc3dfc7dd0f7d435612a90d38cae17d22aac5550a5d1b2639d86c90e0a077a362c6c50fae17d23a5c74b0fd61cca868c50700820f7c16450cf89e21374866c36b05b5432e2ec8645048943261e580f50235431e284825903c5431608d90c38e061bb63e186ec8e3f1c7c3fc87dea18301e405450bb895213222b6c2b9217515a62b684cd0ad142fe09d8135036942f629c834b0ad542ee2a78085067942c6268852e81f703f407d81b48e1342c438443918b4e0e4233bc20f1e190b5615a82d48ceb19d43448676a1730164016508f83b2423a84ec4af07211d1e3c987468e1f427438750b78d0e16dc3fb90b58ff21f12859c7eb0e951cfe15a82da8d831b0439f50b18fd61eba857c36d1e7d426e15a909aa15b1fac38750ab8046048a854c12f03691d9e3628766a14f146417247b186d20b6a361c6c30f61429629884d30bdd1d063618740a1471d343ee876485b30ad416c50a18ad6427e3a5909d8fd61eea385c7ed0e15426e28882daa13303fc09150978fd61c2238dc71b0e231f7438850958a3614c2849c101024542460728b718f361b8e3e686e28b0f04c4099802c8b07161c26d858294ef04b4095802c8d9b18ec0a984488d97164435884a3017606fc25c87950f361b34365877f0dc61f2c21a80e1069e16d2301c0ff048517f630184dd0bf929d65b8828704e629d453b845114e52dc68488b7104f62a1c2288a8896e32dcc2288b70a1232a0c5b6c27b16d9423e07f85d1048542360ce81a50309422e0a78153067d4226348868f02e605e40da5087833e069c0c24df1860e0c541888df083bf073c0ef5085925a420e1cc892aa0f7011c83d5081808a048a83fc3bb079a3b92707d07d20fe00c401a8e0ea0ff41f46d4803b1b2141f60198039007e364a83dc36105b5) (ReplayFast.packedGroup 6 0x84c79d4b5394ca2d4c1478b08a45b1a542df49f194ca27c41468b08a4571234263522996e247a2913c7810f2d48960e3848f23c5488e05e80e0a4434734163521f86ce0e44596921d8b1e02f4373521b825e100290cc14d029e00b290bc55f0b69485621983bd0cb9484e2e7916aa16b163c19390b483331b8c0cc50b58b6a42d41c247578f021d5a33dc7c50b6907be0df80bb01c21b8437187130f3612e433d86a7043e2d4c0f781f115ea48460a89020a3b306140a991d8a41f14442ff51fb8b2202ec3ca879b0e261b8c3e5914723f60382365c14b0c6a1b2a906c68b0d2619ca905c56b24131b7c3e052078d6e299413a8af502a218f4810867300f215bc10052058d6e48142bc8672a40b124c1478b52a40718443505201864e165c1c251ff8baa1a828fec597043d47ee10885b4a3f314c48fbc6c30dfd47d62e387a2a3e71cb43ce84baa3e300f404c51ef8c76120c33951ed8d7e1bf40f151eba27a03828f4c0bb01c1479e23791e58d4e12e28f1c6bb098d47862a281fea3bf0afc7ed51dd8a220b62854c4ad215146de09091b6a3b71dc41f451b18d7246c28eccb451673114459c51a58c76054c8d25153a2a616d28ebc6b9091a47560e584c6a3a70c941c251d1808e0b528e7c6b9091a467a8e6c7070e79472e38986e0a39318d41938434a38f03041c351c58c8a11328e1c60f02520fa28e0c0bd070e0c3c2db51bf802a090a8dec045015546ee10b8e3ea373052c21a51b7823e00b28dac19f035a050a8d9c50f05a546c60e38491098d46be0e3848f098d46b60a9844aa357163c1c251a9834e03aa8d3c62d08694696199844aa347141410b90e3234343b42b5519f839a131a8cec3330721466e0df80bd0b1e16d43e7879d0eba12ec1c3840305ba0c6a8ccc15d0c8a112a2dcc2eb071d16ce2dc867b0b65465e0f8821ea3071b9439651818f9616da8bec07b016145762c782df070d1f4639787d0a2b7072c21290baa2a7452425d5151897245263ce87cea27b1d54370513b8ece1ce2898c7a90f29448e03e80852139443600786f8a12342448a246e781c216d437387d0a21716741c951098b3a16fa880c2eb07fd43ee08585db0489436615690d8a14b13ec85246cb88a61b2a87cc60b230543de209917ca1d706ec89150e5857244f286ec03521ed41ae8c4906aa1ab1ab48a450c78a024392853c50921a939c628090ea90070a748844801a21a442a3ffc4a323011ff61a7915c8ff30d548ad47f3806e39c23f8c63922010b6e15c82da8fdb073c8a847eb855a454a3f1c2ad22611f7629e913a8f9b0abc853479f807e431a3c9c50921b91e1e0e790f88e63010487d41db839e076a154c29d0551087e151821e83e7074c0f941f783a607da0fac1d303e90cc615883308973128425c42e1855e0b82173c2af05cd0986150826083db07440f641eb83a207aa110c2a304410cb6158832c83c3073c0f041dd839e07720f1c1cf03c508f60ea823c858b0ab416242c1855a0b02164c2ad05910e9615983a485c70abc17142e5855e0b92174c2af05d10e8615983a087530acc1d443a385660e8a21ac4a308690e1625383848863128c21846f78e621bda397c7310e5d1c8e39887228e2f1cc438b46e78e621b9a3aec79f0eb91c9e3cf87868dcb1e7c37247078e4e1c1a36fc7270dbd1b5e39386d68e3b1c9c38e400f8f26003a3c7c7930f1d1df63c9877c8dbb1e4c36e47698f261da23e5c7cd0f951d6e3e6875a8e2b1f3438a47718fc61dc23ebc7f30fe11e063f987808ea71fcc3a947a98ff21ea2363c7f90d8d1dfe3fc877e8edb1fe43b647558ff21d523e1c7c30fad1e363e1878c8ef71f0c3bd478b8fba1e2a3a6c7dd0e991c963ee87248db71f7436d47798fda1de23d1c7eb0f451afe3f586be8ec31fac3b046878ffe1a1a3fdc8030d0d1fde3fd86868f5b200434347ab8ffa1a1a3d4c7f70d0d135e3d484d68f4f1e9c26b47a58f4a135a3d1c7a309ad1bee3d684d68df31eac26b41998df2066237bc6fb03311bd637b81988d8f1bd40cc400f8d8e003a35fc6bf001d4656024873e8867128c21943e3894a0f8a1f3c4a507cd0f9625283e487d312941f44383894e0e0a1c3c4a7070d0cae158832a865f0ac4197432985620ca21d3c2b3074d12de25084b68967128425944b5894212d283fc3d520fd46460eb91908f630ad43d8518b8382462a8b3c2a522cd132625484c8a19b0ad4866515f895a457a8b4c2a522d145c615d9170a28b06fc8a251058d6a44128aac53d22a944a615c9128a2570ae489551358bb644d2888c2b92221434615690d0a1c7141487150cb83b2432a88fc2b9223d433e02390ce8d9b122c366422b854e08aa1cac4af072907f60eb81fc8403075c10041ff83ae07fa83dc2b920f50b5e15a82d6888b12ac22242d3856a0b4a1a0c2b906810cee15c833a86730ae419c460383b2180a1c7c4af071d0e36257838c872712bc1c943af85760eba138c2a504e109ae152826a84d30a94134420383ae080a11fc1d9047d090e0ec8242876f0aec1db43b185760ec217fc2b705fd1006256840087ff12b41ff43fd895a0ff2120c1d9048109160ec8244840b075c1024301856e0c0217ec2b705f90be615b82f885f70adc17d433d85720cf219fc2b9067d0ed615d83b487f312b41fc43fb895a0fea262c4a90989)) (q (ReplayFast.packedGroup 6 0x363699f8d8ca697005401180aca69314ec2b35347803602b29a2c015004602aa9a1c0152683008c058533d84b24cf299fc2a5257d34ce9998d32a67b07841e580f5229d434e1e585c521a54cee15292368fb74b843ed530f89ba4c3a983c2a5054e4c1a99cc05300c94cce152923726654cd618a8064a66732ac693933326694cde07a8118a66b010c3c392cb1aa61c1439d82ad07921fcc62f5333854a096412085d11aed4b961b392e4a6630a941538545260d4cbe3838786a65b085c0ef4e718a7639c2995c42b065d4bc697892b8a1db43b42b353298ace4c0c3e05327861e43c2992c505006a077a94dc69f0d224a6a991c5190a5d327e01f8c9f18954c862e79164a63f196c85e531d83c24734162531b89d6081297dc03725f5335e27185849983335c27f84fd1981335e699850b19ad4c6607c86bea62f14342fc84eb0af94c5626c84e30b014c4e07f8244a62300dc878511f8a86447a987c4eb0b094ab628692aca61b10dc1d7530b89d617ea984c03d058a2d3c95c5221a4420782983c07904094c1697681dea6071c1c0ef530180aa4bb297fc2a5054e4bf62a7808504094bee39e86d700c94be601a824f0f0d4a3e94790c6a5ef47dc29752f58a761e8a64fc0350066327a979c0150e7d4bc66b1816919554bbe27f91f90f0d4bb68798064a5d743cc0ef52a581e6093495252e98a123632973c7690e094b962a19110a5c7143c39f50bd8a0a078c87690bca5c31c1c0f052df808a05f48be52dd8ace1f0438381dca5b701bc38286dd01310b8628c82e0a5b310dc88852d780e614f419752d580de0262969c51121994b461b6873ea59f173c2fc52cd807e0462965c2a521f54b26023873ea58f1efc2b252c5a56a025a961c36d05ad4b0615282a7254d478615282a723c14afe2e88240a57b09dc57b52bba412026295cc06d01314ade132853b1fb14ad636d8700a56705f484052b18cd617f2957c5cf255b19ac30052ab93ca278c13c89f2a553186c0f752a780f207f2952c11921861e1a951c50f06d20b4a950c30f0a320154173529f807e4a5294ed0c303c14a6e2df9299854e08d294bc3eb22d54a568a781e0a5271bbc08c52918be64a3e3e18702a51b173c8b8528b8b2216d2944c29f0c5e1ea2943d28715f209e4575528784fe0a2c5b45285875a10028ffc5d923fd4a0e35d919ea503072c09784c50d160ffa93fc60b081e187293ec1cd099149ee35f86e9023149e60978142a47306fc05e9239097549de05281c5030949d60329133a1e60782161c053006e019489982c2a17306d492b90b8a4e705743228448a4e3030c062802ca4571ae4915526fa3060aa2936c6a708aa12e2935c45324d30c9c8165267838e1312932c1cd2175498e35a925ea4c306fc911525f837e12ea130c60f02520982881c7070df5303e03c81d72205302e6058c0f15893106231845d1861302e6078c410ac2302a92ec45508de275a92dc5a503ae11340408157040613b401652598c16188281dc14d02fd3f8672b87fd1fc20d5481d5257821204140da5037a06e3a241a48ffea4ab06147fe814f0405494e235846d08ca28f2928c2a502a206d2927c485098d49360a8826e95eb08042cf8af4a497169c0698392a43f04a490f524980f2491e2a28200a48b05448b452438ba217fa920c1a7232209ba33dc7a90cf548fe04681b723ce48f65b880e0a43b1ac40df921c83330664070523b8a1a17ea0f6c05303d9432e12290cb0bb6112291cc3850eb61e6a919c129246548de07f823ea46b04bc1ff5233894a0a7c307823704be1c8c3fd523185760ae4223521f8c1e097a19bc33702b6112a902c3332409481e35281b70aba476e04586e68eb3476c3ac52058d121a3422581a721394436029851b221947ae02280a8a3c704bc88051d9828e10ca85ac1a708952d4e36187a4969f1b7c39e4b4b8d861cd25a2c6990ce52c960e391e29613011c3d84af58a9e4272532c52105fd27c635d91d486b31aec8ad41ef83de2d3c4f88b5323622d2c0f790b5014a2c9404d8b0914ca157c1ac827515ea05448b4902123b2114c5a284ab21fa1b328ecd0590a8a2cb6116820086b307bc4f890b5014a2c94532855f16122d4c8d88b4b0d6a07040738087089e122c25c8b450f2e1e6c3a987cb06b216d419283270b12427459650b583de2d3c85a8b52969f08cc5a750b593e246c45a586b114ca07bc0e280eb227202d48438b2d0926122c5928b450abe42d28d2c6b922b5266626d84eb0bfd07e6119858283df29944f88b0903de054413a8af483df26644f88b53161207bc0fc8a6504ea2bd431e826f00f202b40228b398386060a56bc7710f31266658489f116a6299413a8af50c7a48145a7815115ae27c45a991b116962c2435a81f9010e26640df91d9243e47648d28b4516a627c48d88b4b03de2ce482c51d9a34a2d145a98a6513e246c45a581ef042a2ce479d51a596a62994584827515ea18f40f781f9010e26644f891b1169606fc8d2844b165a0c942c780bd23d60e1256bc9f116a62c240f781f9240e08d20fdc2151e7507be0f78b0883f327c40e18a6516a627c48d88b4b161207bc8ec922e83df27c45a991b116961ad44cc81bf14ca113c249848b09722c9413a879b011e2bd437181ef02a218f413780e115ae07ec0fc80bd067e0e44596522f9cf2) (ReplayFast.packedGroup 6 0x173c2e88c93191e32040b580f50492046a933cc97252a499c9958c8f229e13f493d86d70e7a0b1c1e092b119254a569958c8f192e453c27e8c9d24ce0f1c94a82c6a65712b42559306a64f0f7c1e48c9d191e45be2e7916ea60f04041d85135857644d2970c25903c14a5639e86d724f73124032805318f5499e0218c78a35312ac25785430671453e18a8c48a1df1ae42489266a18b28f4853c455146d41e6322815d04dd410625084670bca435481fd17b0c41409e35b90ee96972d2c2975025833646a27ecc06f069a4caa7dcc2170f3d36ee6dd824f04a236a26ddcdab04b236ea749ce931bfd3ec627582029f3b43148714e939d26370c10987ec9efb1a6c2df4f6984aa084c0f14e93809236ba706c63b08891f362a285848a3b15142c043f389fe077a168c54f067d0b3e0238049005e004c00885110a1e0b4416781190f9a0f2c6ff8011002600bc3e683f3079639fa1f9c011002600bc3e683cb1e820044009802f0f9a0f2c8308011002600bc3e683cb0a3a13dc26c821703be1c1436a83f3264e00bc10b81df0dfa42cc0089033065a406c1be82fc87e700bc27b821703be1bf436083cb077e0f1426d84d90026004419f833d06fa1ba4255905b1aee415480d843f05fe0e2c1f9451d89ba136c26c90791eaa3a4c706903f0a393cce037834f012d147600890e30dfa1d8484b81cf01ea00bc00982b31efa014c35f806d00de3e74820833f08523ccc10d81eb09a614741d4902707c20bfa799c01304011f3676e87cd1b5d36d60a0813903691f3627b8e150f9a3b7c77084db09ee136474d8db51da5395624a8153093d388624a849f1c17054c2264db5867e0cf410b81df0dfa1b041be86e907860ef476784ab05fe0e2c6558edb1db210fc1f9c3f3028206d23e6cedf1d360d3c29c806f042e077c37e87050e0242cc36e87bf065e02642b5842908b60584324849d1db51bb60048064823300bc00a80130022382c08c86ed0f9a38526d1c51b00a607aa3e6cedf09b613dc26c8e9b1dc2085c0ef87010f7e1bf40e782b30b8a1f347698539069e1e8c2b3852717891f362e2821703be1bf43b086c1067e0cf4214837d074e0e8400483e105fe1f347674d91849e3ae2196c06f0a720cb2376cdb51b5236dc6c885c50dda438c6cec7030f86429a376c4dd049e090c6d5411989b613dc26c802f002a004c0088e550232370c2e280f50566073c12c8e211b4e3ccc1d283a707c210a417f833f1b36367428c85390856135c6d187c30dda17d4864864902c21272799c259265e1daa710d3071bf9046607a84dd09ee13647108f331ed2136c26c8f1704a20462374c519061e01541724119a66e1ba43b081189e6713741214f2f8a7608447ec41198b8a03d41d283a707c210a417f833f02321bac3688f2f264e3cca797cf2f061e3cc2797cbc521e20d3c7974f6984b24a52710c2431c41389628d81ec9c43389412882591c4138962e280f502321ba437586ed0ec21b4438183a50f0e0f8417f93271c49395626e802f002a3da47198243254a39527b6c519061e14c27b4d0611bfe137426d84f709b23d0407a802f002600440e7821703be1bf48598761229e09347d8800700a601547b482fd05fe0df41f083a507461354214833f1eda0cb61a7832c9f631d84360802f002a0acc35f806f0486004c0088fb9067e0cf4214837d07460f8417f8fb10f9b0c3c3e64e0b89ba3b7470590791eaa3a4c812903f802a4cc2812c0f5005e4d02705c4db09ee136401793571ea6382c748825925c2171407a802f002600441d283a707c210a417f833f204a40fc02a806f24f54d5e9aa8e7aa5c34b843b5527b84b2073c07a82b324f54d569838f3ca6a714ec0ef91411fb14d068a790e2a66309341218fd2a60f085c3f652af825e0fea850c3550589363e041808504dd341e02181e28e4b01bc29c834f21420cb214dc1e305361c943804cff807600d46cc4adf81f2091c11e8adf03c533e60229341024533c61238d18996b44ec164470b8e161bfa64cc43722e1320e285804303c12b7e38c86fc84bb4a7408d41e781f2079a11cc50b0086077a102c6c90591079e2e483a683cb332465a81a10352328c6418c7f18e605fc021850b048e32640f186fd0e0a1c1c37780f3055a338456f825d19d6079c13281e518f9079e1528ae915de0f541ef935283cb33840e882a5054e08e413b8ad103ce079437d86bf0a6e01ac1024ceb81e6044a64cc207042a31f48f08c989947332465a8ca319d6081c6784ceb996a341c12382a525824d546754cf1a58233aa652c5430b09328e1528cf119f232941238aef04ca328a67cc2a504a62bbc57f827514b533c6688824726ae328c1e483df07b633e42858043054a33c467f82150a720d1c0f187010f7e15ac5288d0384f2294a67cd3311a0633e467d8d4f8a1a4aba67fcd8f1b0a33fc2e79359260d33c667892ff260e26646a74cf19a0633e467d8cf10b9e4b649acc4db0bfd328e9608ca2a6af091c152820726ab09945285353822607bc0b2933ca6a31cbc3f4534f827e0c8a96cc36525b14d3611e871d0df54cf635786210fd21cbc154533b8d5e0aa2999c437268a0ed2965c73d0de204526c6c3510fd5360e26d930a95bf0a9456f8ae104ee2782699c42b074d32d66648cc11a664cec99992cb196a360c6c680432679))) (q (q (ReplayFast.packedGroup 6 0xd49764c519ade146c28c8ce70a2613fc66f913f009a314412a803524e907ae6b78709195e31d424d8c7b193a339c25592e51aa24cc46c382b309fe073c638803500a60194367909703d6086c30192490b824e746824c7b8e1232bc24d8d6f027e31ec66292490436339466a803500a601940f58d0ba12e1b3a66accd518c931ee27f8c7b1922312430d934c99cb339466ac255255132ee02192208e1332bc63a849b1ade31e466d8cc52492086c65d939b09f604fc6698c4f0c3614c602985310e1207aa662c697035609bc91b4c75995e126c6b784ab265631d46688c7925ca4dd49bb8cc51986335427e834507820b04399876103ce423c65f4c9380f2080263accaf18ea342c6499377048e423c68d4c93995e126c6c48c929a1731d4657849b09564b0c97a92e51a2a342c123908f1a1d34569958247211e34529a6c03500a6458a685d2c31b02342c6958ce318c60d141614d0b8782342a6c0c13f195d351636b87489a170ee46984c759ade13fc657932b093612ac6c0804318ea078497287050e760b1416383431a1635141e08d66a5f700d402992749b0332bc24d8d81258632126c0d3751a5535166c083451a894bd663a8c84a58732bc24d93751919497628780472585437602382d896a72d4c2975091837e42426c4cc7526e6321269bc1d309f24bd267bd2fb0fc5337607c85c92699126e24d8ccc98bb118c62cc46f184d126e62c849b1ae9275e02990dc893733dc4eb8c591b124d9c62e8d6f09360d5c1aa8d6726c234aa24dc53b007613fc25484ab19ba1c1438086dd0f7e4ae42b581610c92126c69b4d8999ee275c9b38c5918ba00ec6b784ff068636240b0925c9b130d0c67b89d726ce316462e803b1ade13fc6c4925da5721b74382932c9b13275c62c8d8919ed34de01d84ff1ace34dc29d84a9095615ac231846f08ea309a6c4c3430a7601b49b38c5d007635bc27f8d89270e4cb26c4c3430a764d9c62e84ff24ba15ac6c48d66a4bb00ec27f8d369b1312a4255846324ba2afa67bccf713ad34de3e08707265933de9b38cf69a0308ac11a4cdd80764e8262ec2170412340262cc9d726ce31641048cf698b3275c8d4835f068600ec6b784ff18b21cf462e4c59807633746b749d793ae316469b8d751ade13e46c48d4100de14e41a79387274633329c3c4a909561c1438086dd270d4e8e6b78d751b124e8627c932ca72f0c543f153878f7e02642b5930382c24d7a6c4c03b199934de62c8d75042e333265ec60d0f51316665789d726e6316465e803b1a6d32f69c38213265633446b793732606083465e93971b12336c39c83c70b8a1f0c9d085f3052a17ba9d0c61b027e334a9cbc5450d2e06ac335850d272e15fc136822f03fd4e7e28d852ea70f4dcc1098cc2a60713fc27e8cc29a6f00f46614c5993ae32bc62c8ccc9a5f15141014d0b895212ac335849498bb34dc6954c5998ba4dcc9958d6f095212ac27f803b18b219ac24a849906860584697873d1a6e348c685806f048e026495a93869a6f0b1418a8c629a5f00ec66ec4ff2605316601d8d6f09fe4dcc62c8cdd1a6d316601d8d6f09fe4dcc62c8cdd8d92362262cc03b1ade073c62e93731a4634bc68582b100de03e412793870dfa1afc66e805318b14e7629e87a29b134e746c48d45078e35426c4cd891add4e769b78d40a737146c65d4c5d999a4e5c9b98c5ca72f17449564c5d98ba35ba6c4c349272e0b146c493998606166a62ec4ff0076077c382873b0daa4cc462e813f1b124e5c62c8cdd00a60c5c032539786920c441624c5d9a8a348c62e8d5105660f1c3f9539383821ad41549107231536266988d471b1235f41e3936e969f2d3c162536d8952068c0d584ab26d9275e4eb8caea7174e4c61784571475275e9958d5713ae359c9c59391878635ea9c5cd671a8210ac9c98d6713ae3504995813f095212b4255938b1b12361c1dc9390a71735bc30d8d7d07864e2a9cad32b1aad4e4e2558c2aa72310ac613840d183d4e3e2a2857ea71b45242da538b885612a42558c27095a307c6af840d1855275e6a08d6722de275c2158d5693af021c0d181ab09564e349c5818513ad4e2e2558aaf095212ac9c5538d842633329c5c469157d4e2601d81dea70f13fc01d81e283cf10ac0f3538584ca45529c1c5d12625341e2858d068f5718743f087aaa70317143ec90c8a5a3011c28792d0a6f3011c3d89378a6ff137439f537da2f618929bdc3470a721d943b3874d0e720cbc00187eaa6f31a5c34784a909560dac33784948d8b1b1439c4cd789b2335a9bbc4a9095619ac1b78494a6eb0db48c9537386d24dc62879194a6df0d24164536d82fe125a9b5c01507614a7694e811c9ce308447385369895212ac51e8c2d08ae30c29b3c4ab095e4d96042854f06814d8e2e88244a6c30d749ad535f8c9212629aec01b01514d6e25584af06760ce400984db0e7d4d5e3e185eea66312b42559134a65f006c1a0420580860812993c35305911f663ec85f4a3fb03048fe5295869a05a4510527b8836499e3bc8734a30345ec25946d38db61b4a64bcc970551453e35891451ef745242db4c97a3021caa647d2eb00d1320625484ad1abe103c20b8415184131d664b914f09fa499c63a8041264e0b1c39e86d70de2320464e82571ef600240328c48990314342fe85ff0cd6) (ReplayFast.packedGroup 6 0x6d2a27c04701510356008801301a9513602b82fc9cdf182c16f8e6f07d1512e2a48200a8930c7419184230601511e04081b4a88b2e3c2038bb0a8872edc5c38415175140fe209903ea88305c4058543f8022006c0584da1862a36829ecc9e50bd6280a9bbc4a127b24dda311d3cf0c4550f61939030a87715742af8b26a873007c17e543781fe4acaa1ac4e509d616a2a17c4a7239218d4a1749cf94b20c9c52f46f58dea272c13b8a508deb0a2413989ce82b30564100425f84be1bd266ec1d519b950ce29f857ea86345ec311542f8f021fdaa16c53f0b014b862d192e093b7276c1488acca8571a8c2f286209dd33ba41dd8ecaa853006401380b0a84f0a5c4e846798cf22a5454e8409152504a609493da87f30aec15b83f89107220c44284f490ff21f443f84f4a84b05d405854238c6a052c2195421a8422b1c2058abca843105c2078ab88cf319e42078407156919e655684151579189e2e785fe8c47189c33c8622a83f054c1da54178d4e505aa0ec1530301506e06a81b492e306ec4b8503f8d5a17ac232903ea833121c225541788d612ca8c0d18127a5505603e8200a8274594226541197e62f742f58b18a81f47243ab92008eb304a43ac540d8bda07ba3acc2df0c1e1d6281fd03f0965502e24591aca8131ab425d5405811a274a9fcc41f09913f4e7c883151f01373e09483e69b233f4c9fc94051ea935166c88f411d36094478b40639a8a018a390c7211b9d501e6cf8e7b062a3962a02c25104b23c7a25bc6a708ce12da3acc759070d500e15f84731cbd4e869d08ff0a803112c222815722c94ffe8b8915ea7fb1ac425d53fb8d6212ca9fccfd31d4545fe03b84e109be02848bf45b18a5616c29fbc483089539be0ca83869be339bc6f84a0985262822899cdc31e420c5479e4061a26601822d8c4170b614fd602182c8a7db4fb46fe45b18d6216c425d4c8f806a323a9f9c15d02aa0ed29f8c035250a0c3c02a90f4a7df37f482e830f203136ee0218dbaa58f4b1c38053ed9fde0c2480c40dd837e105c25d8b7101b94fae7c08f850612374a6f0c30d202d36ee3648f028e4336ec6db824d1bc1097e390825ea7d30dac16a537d8d5a4df29f3c55d17412f462ae855f17a14f9679c8f210626370a9f1c15d04e1373e6dd8dcea7c3370c9f08f20a083179c81f84ba9c0f18348204df19c0e37c46f452338c5e48ca9aec01126b91f8e1a387e29b830d1c6e05235884248d29f0c3091e614f7e0198dbca7bb299c2ad8a56a7b70b7c1f453d98c6a44c29ebca5b156e179c55a53d5804602a29bec41726fa12ea9e9c60d0c494f468bd84baa37f46fc13653cf8fc21f222d8c79b0f9616c29e6c73b272d29f69e6828b04e629f29e6ca6f04fe2a3a9e5c07901592b3e2f685eb159d410e806904306923a529e4c10304854f1e01b8315278b014c6d18d0b00c54f0e0e2817ea783171c079823ca77f041c1214b4b96960b129dec11b2777002c04c53b98fbe1882975c03525d533761598cdca7030f2c9c052dd8a0a4b7256fc5c915bd3e7601d8f9ca68300ec9a050d98a0643629dac611276945062289140a1a7095c86950418d464102952c03f254943e620690f8a1cb0a9c872539d87a64ee29cdd39d27354dde0dd9376a58706fc961532d80764cb29b7c03d26dd346e1e28d1aa04f0a948134fb9839e3ee2993c03d264d4ade10792b69883115c6205201818248028e4c14b2391435625090d49e07142c78141f5842207d2942c03507e533fe0218cfea5031844942524f88424a028f3c1c7249d1fe60dd91e6855b0ab43fc47f3855a1fca3cfc1cf0f3d3d9e064910a8d9b12ac3664f0380860b1277ec5190a363d9a41ecefd107a23a413b8858907b09e4148883c9dfb233c487828510813a5e7818e9707be3bf29cbc4fd272d45f6023836122f907d6036853b03e94ee62838313058d4ede21b833ea76b13cc2788587005a0bc41ff40fb81f6048a820c4132081097e306825ea767121459253b182a611229d7c1c709854eb602c82faa757151c1a053a989120ed29d3c51f05f94e9602b81b49d774e9475d82471d3d4e9612982491e354e8e0e280c503693bce1ec83df1de5378e6f193a3273a0c3c7f653a3a73637926f1d3a32736378a9d1d39d1fad4e8680d830720bd36466c8824d04b23f126c8cd911dc13f4e9d08fd304b23af29d0c24f049a3bda9cec3150612405a9cdcdfb060e37b2975d2eb00c14e1e8ff8244a6f312bc06481b4a6ef115c25b50c5881a43129a6c78b0ec94cc66e382471bb54bd62a780850926122c19f51c18b1e02f4396872b0dca1d743e591c101c54bce76d8f3b04b2416a970c59f09e948162408333240a131c0cd819f08961a5484e52c3817648f48a248038d6a200a352c55d0d4a16d2954c0bd0b1e0e1a93ac083087e0cfa936c0790405488634686950cd9450620287ff244e12d289fc1bf24d9431635692589b130ec46bdc4dd25e508ee2e3823a9aa309641288cbe9a6714449644d1b81ea34ca68ac5d10bf5097601f825c9a1f431451c4d058eda1f7a673c24904a632fa672d2d326f1337e1b4936c8fbb073c3cf91410fb933561ee8d7a998b1ba43a3c7470e0906c60d181b10806050a63dd2f703c11bae01f92e08be70f2c2f946d18da21baa628c7370e131efc2b141eb83d631d4628870898e3)) (q (ReplayFast.packedGroup 6 0x2e945b58b5b15fa14ac11b93d30e3e487a094c0870b1e02f43ac812915f22ebc58041298d5617ac0948aed0a56188c2db4aed838e48ac5c84a79814a3fdc53d8b610d5629e40438aed218645740de80bd244749bc070515d84ea0a1c4c650c3a97204fc0e3848f200705440c14ff79fee48940528235013e029c0e384a901a6169c1c8822b03ae169453b925095db071ca5c813f14f2123c13a8287030605445764ff796c229ec0e39225297210940528235027e29e42108403010e123c15c83911fee400c13a818302a22362801d0030b1e1aac29585b70f921f3c3b886e50eba39bc41381bd24453fde7fb88eca0070a1c4554ff791fe207447c8baf8c1645725d3c2b5056e378a5b0d4b902722d825bbcbaf171d2d8653d81c7244a52e421284a9014a08d453c842108063fdc5b0925116ee09ec0f74b61816a034c5d3858f16c13fde53c8baf850e07ba59bcb37175d3bce2d2822a96eb00fc0f08af3a186044a53dca79297204fc24781c7030648940a88a7b160e09ec5ba4a7ba44a0a1c13a8af294f3489405294b9084a08d409f8421091e071ca32818302a2054c0a683b11fee29ec7798a8b14f209cc5314ef39de6295453f827314e129ee0f78a8d04e629ea779cef315dd3fde04f80a7091e071c16c84db098e080c346822a9de714ac2478ef31d92400c1e28ff69de714ac24781c71de63bdc91585fca8cb069c0c1515d817a457230ec9a3133e26ac4d389ad0b1e182ca32852b0c3a1f9c3ba94c18eba39ba985c50d261615faa5fc2b9056a13b426f857f06e12db62e783ae966f0a1c59b4aef96da2bbc52d827314e52bbe143827515dd2db65418b6d15fd52f62958624a2bb0b7c8ae54bb9dee402aa5cc48f275d50e62749438a96f52dc52a8a7f05162a7aa5bd4b715f20a3c58c54b7850e0a545c8515d8ee645729edc60b081e4f6a437c86f10e200b2a5ac4d909c615faa59cba305f24eb417d84e300ae4944101822a9a0729446818a66a90b012416a51f38a960ce208ec6ab2909045e35781c1220a105c8f94005823a001408b540b87b60f247414fa181ea03cc7d053f78d621a9c5e050d38a02434a87cc45121f13d4e2858f52a73b18ec9fb51c78b2e471a996c03727394a4e01a8786a503141499650b98c76502a5f5c13125012f8615b90b897bf03d49494bd597aa2f7c5f5840517c152c6a26921aa95f158c86b82c097bf2f542098bde97ab2f645ed840d17a9522e8dd948aa95b254c4ad8399129552ae2a38338860b0c147eb830b1fd90c161828311202d3c46835918907aa0eec7754bab975a280c22b8baa9e1311e4723c78b0e6d39061a28e6888c311842368c269c533c447208f09041a38a41e38e329c83084c1038e41078e391a98ec50b00864c72836c3cb1cb53bee70f820d1df53c46a558f109def41b41e48ef6a957081c1098e3ca94b52aca528ea6a9570f1c1ef8e9c8fbb08243ee54a9a09240441878df4a94f06e43e8538d8d624e349fd51518d6245442da47d18fa252028ddd4a7041646eaa53ce2704223c1aa3eca7f10062a628e6c4ff061e015487a4f4395064e4c55847d18fa251f2788cf05041a388a71ac213040e38d26cac2071b293c267888f05078e3c226dcc20d1b713a867a18ea107963d420edd0f303b53d562838f549a0f341c8e68f029ea7140c27e8f52a01313fc282850b201136dea538dad1b620f1c6db54a7a94e0f7c1e48e04a94f37ac1e58de6a94b0f247a354a384161fb2a50c5c70be9527e2e285f49e473c8c74c83cb1e592f7e2048bde93af13fc4eb52eb80a64baa90dd21b084d52762cf911128ad526e5e28bcf08262f2a7e9cfd31ba543d601a90f503c13e0e79582071f0552661dd83d31c09525ea4b8fff201a0ef47fc5497a92e0eec1e9906ea92f41d41e39064a8d7176ca355495807e36b2905c50503c1025e29d821100da482c04b549384ee23824fdc9fb13fe29fc1408b68a923115c5fd49fb93f60a3413b8a7093f7274c13a89faa91f100c191548d8826287a8a9c6b122a5522e73e820d1f25522692b83b0a90f005c01280b0a2a7157c8a95485a7fa14ac7bd54838a5616da772cee5078e3b1aa40c6b3055151fe2858dbaa8fb1acc2da5149a29216ca9e8d1f322094efe3589152a5134f94919c2131ced05668b3815922d141060ce81ad01d50c6e15b82b506352dbe316814708c610ca5aac26f277e09aa094c6a30bce41045b78129081e2da49198b568253182c25386a324b21f9c3ef877525122da40948b54a0832dac5ad923317492dbe13f8b6e9fc71ab48204fe19c16125272bc6ad081a4f4486247fd9cae3f843fe835706a63f8aa3dc3271cd151e613e827f141951de24291aca8eb1164a175473a6a24962a38c2531dc151be0e084baa8db1f5c32e51e38846478aa35c10b076951a6241866ca8cf066c26354658d5e1aac4d542f585ea016aa31cfc5048e3d02a30c55b20ed517e28f8300a8bb0d24765545b96022ba458187ff15fd51662e88242a8af03241c75455818a016a809cdf720260c3c8285445852e2f0aa21c45708d22f5a5dbcdf71fd20c548284ba38a3e0be22d4c4d90b5127f61398289051627f25aed443288a103c2048b848b53136c2d44759970a2ea45ae875917452926144828b14912d865c78bb7174e1d645b054538a8e0cf2a28c07700ea) (ReplayFast.packedGroup 6 0x180278ccdd90686043c2a8808705a6543416a81191f8e3c64a068fc89f6f3edcab4834f2add503618b81149f6f0d5c7df4fafaad237641a783572ae23c547de8fab9bb20d0c01c8fab05a602267e083191e2e3eec7d681cf042e4a1415980f500aa4fc437e80890d7d3eae2888fc507963eea78ad1651f560fac78a8fbf2aca3eda7d5cfb52aca3f2a78acf15061e3ebcab28faa9e2b13e48b283e11e2a5594ab58f1c9e2b13e4a068f14aae355a41a78357077e3eec7df956faaca3ecaa06d40d1f5555ae7d7940da81a4a82ab4cdd906860d3c1ab84eb09ba1cfc16980132ad655a41df956d9f7e3ecc9db8fbaaad70d3c1a18fc11e2e3ecc7de8217250a0cf418c86fd06fa3eb436086e8aad33f046ec834309ba0b4c1818f17022b13e401c8217250a1c1464786ef0daa023403280090229559e2e79565886e0ed284fd09f2821558e2348802a307460c06f54bd8c16103ca5e55618152522aaafc30305a551e60c192d302fd4aae95589fd28f227e257bcaf7161609d4533555d80de05b41a68098aab703b41da52b787b24c9a11dd2b7048e42b437e90e283d31c640e885c701e61e8c35f81e90475474e27583b48e571cb43ae858f017a474c05e872d0e561b943e580e1174a021c2a88376a40712b49014785864e18d40a591c9086a1e140c7875b07093da62848f6881cb07140c140df81be063c07240698d561ca439587e10f9601a43125559834206bc0a1555788a60c9c21ac4b9244e10d2aaac0872439554e0a990b9091644540c181852aa30d9ca6e544783fa01f4a23554f8b2255363588f7b16d5552e35891fb16d5552621c83aeaa8f23d4478802caa8b0d0c15a857d2239550e27f81dcaa833fb41aa905caa7f150c19f4b5b86e62d6c1bd553d87f20ff40da810124e13ea67898fa9049a3b327aac4fd1ea954ee1aa8f3ea56b0eec1e98e84812b00ec0f192b5012954e6829902b069e39da2bec4ed09be15f2a9bc4d905fd54d60eb822aaa6748640bf55318072059c04c50658a0a43b49404ff9854a08fa774cee91dde3ffc1e490649dd33ba41ea83bf1ff154be29d856aaa5b287c601846f17f954ae90492b8aa53074c03686beaa4f043c0d847db8a121f6ca4f51f781ea0f2c1d3c5c5074d36ee28583131b753db627f928523ee3db2a92c1c70991441e5b591072901476622e91d88edf1e043b75521aa461444261819b259e5482a91c6b909061302a90c4490d121302a8fc42322bd056e243833682af056c0ab551d825e546e0e18142aa2f545c2df551983860602723ce4708f5545e35b85f8aa2b0734261551386325432a85c38d2a164272a88c73f2239543e0ae864504d9543628882d296f71a343458b7a82af055c016550b834e0e2c226550983961322a83c6b92a0b072c85d5503871a0e3c34d81ad0801519e31d844ca16b0e341c7869521694e760528372a38b05748e246438d72120ca33939c8c7f18fc32184f4aa03167484e54ff81920e4aa7ec04905b144ee283913aa9f7108461354f987d610dc9db84eb075d53de0808487076153d63c6847a982f186c60b54f3807a0cac3a582c4a9e316ec35054ef894e128c039853d066153b625384a3094a128461a82eb183153ae35c9264a9d31ae426054e7a9965304a6954e587165132a71c70725012f9625184a10912123c5f254e1842a450a2f6c7250bda438aa6fc77908351d1e3a382e0a9bb01ec02280aca9b70d9ca6cc07b0159535e12c92928657129c251832aa9a7128c25094d2a2770f1c163913b0743128c25285c507414d3625184a50b8a0f0ca6b934d0741535e25184a10caa0f0c23c54d5803a4592a68c4a3094a0f1c2e294d10fd5534e32a8478a9a344ec1d054cf8d820b8aa66c4a509420efc20d83a30ec21ddaa65c4a7094614e419442e1894e129417054c98ef6106a195c06f0655531e89d83a2a98b05a423d43a38946129407a83a2a9870caca60d0b30f1152ce1b680aea9071aec26054738d764422a32c05505c505262e483a880e342b403881f702921afaa08c539065d501637e9404a81b1d243608707280b1ebc942855f26450fa69fe8ad707d1448e2ce9123248d097e32b85010ac903c607880ef01e6097a168c08505a14f460e584c2a4df1aec2ce84c7033e0e4a90fc017004a02b2789cf1304b2093c75b51db811e5012789ce9904a23c4a8aed1ff04812f6ea0891011622179c5ed48b7a2ba253c4b585eb116d4576880894d0bce22c2880c5e52819174e2eb85d30d41430e30886a10bae1002811c5cd0b961a82801c1bd0d5e51cc1544ff78c5a116c32e4ef3836e476a768c6b3194707049e84baf8a8a49b25d2c58f0b692dee1759101035a0e4a3e4c23501a6169c3e44b6b8d62497a5b0c2eb249501a634185b680cf328c0c0400180d2000403347318a0e1cc42e387d896b7150c1a04aed85f22e8c53dc5210d411d66943875894f345640c049a78a1e0b624d1c121023e0a9c8c681b5029e46da094c48f297204a409f81868f933bcc1c84759972209cc5bd471f8d56520a30ec58f0d5614ac2db87c90f9e1dc4a604129a97210942108403014a027c2479225038e12a411a813f14f62d847fb94b314f204a44d2899f134e268c29582df0c3a3b441ee90228253071ca5c813f091e400ca5c84030842109453d8b611fee29e435581291706)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc093889105720aec436808f23d2472c37081f10eaa23449008f4e8c3b0d0c0c589112ada187447c47c7837e03820c5c18b2b0e241cac28843089e1154927465daada23e20c5d587120e1a9c09388910cba207405d81bf09721e6c371818b010e038232ec7c70317062c2a882b505720dd432e47c78316561442180a50cbb23d42b0886c831723f4ac389072b0a210c3e3923112061154ac186a7094244fc093889105461f5c3d687a90f3a1c9c3f784b9096619740c583bd08651f5ea3d890c8f8f1f1cac389070d4e561442187d71fee24323ebc8fd089e560cac389070d4e128489f812711220a8c3fa87ef0f3a1ea42598605080610141fc88fe8f8f561c48388f50f8e242cac288430fae48c448182b92ada49ac47c47d7ab0e19243eb8429092948f60df9215a47a12e23ebc90305720aec3eb47c7ab0e241c32482b705720aec2d5939d089e562ca2b88f90f8e23d42be943d12061f5e43691c5050623423e3d587120e4e742278127112216443539585108644fc244890311fa16d48a8938d0f9e1f1c0c587270fae48529cec5ab2b0e241cac288430c9248c448184552b160ad415c9059273a15f2ac5c1271122164440e81bf22a155062479540ab130ad415c8370ab0f561442186cf120604a447a88fd2b0e55b447c832706b255faac3d585108604a447e88f50d9e240c32482b705720aec485857d0ab650f447c950311fe0e648255585853221b2abbc12f2aed44fe15c82bb0c5e44faac1c12711220adc15c85890b2e0e3447c5581a8524472ab6c2b7057255b2abfc8f5056a0ae48ef88ecaafb120c7064127845a049aabdc2b5057202942498378aaf3160488e5577856e0aec21083fa923b0ae415d88d3238a2472abac5510b69209e35684b3082e103440f9091104d3dee7bd84b2aae755cc4b186b112cd55ce35586ad12c155ae1a3902c9b2b36546c94e0d85720aec706547b8c1a22ea927d23112053fde244890311fa17947fb5225843249828cdc41111f9049e11781268d4b4894321c027056a006415c80a906e5187647a881d004e006415c91b10c86210c0558903011a51ea093c12711ea187447686a5100b0afc47e461d8ff21872367c48524611a9647a890b09be13b415a886d0b02157c7f7461d824e23d440e839511f2242c15a89070d6218748cd855f10d9187640e81bf0b1e23b4486811d882e0472093c90b072a23e440e82b5056e1a9430e81271bc623b2093c303120e1ac40df858f100a0aac486909111fe182c20684bb24721e643ca879b0ee21d5437192a924c20154037803100ca1b3c47e86bf024e0e741f35091856e0aec097842307f5187630e87f9884a0c6a30ec39511f2242c2c780bd11da04a4421861d1222481c436461d83960adc35c848d098a493c20188ff0c3a2432352c90b0d4a1aac48646a5872a23e4485858f103a02f43fc86a512211fe640e890b072a23e42c780bd056a0ae43fc89072aea123407186e50f9e55ac2da47f9a122240c05e95728d4b1fe4483957501c61b943e786a510d955d60db8129108555ce0df80e30dc61e6c8a2845111f9424615c82bb217218ec4218445089e121c24188f5120e02348485571891248c21cac5a7072944fe468862d1e9f471448147f9817a06fc07186e30f36451489f87f9089e240c9188842872b0adc15c80d3072919deab886771e9d55c610382151f3548c60a99230aadf11c422c895eaadb16741c651cba4c2472c8fe5541a44a52fa458d541116155ae2a88370aad308bc100554190f20a1c47e541d9fea46cc834541b8bae0ebaa06d1d1290a0602a04c1c324a14af614892aa93fb4aac4fe92bca80b070ca0e53f1882e10445d853418cd2198c35051db882e2cd288fcff11dc20f248264f1988a611b42328a369e273c4c78c50758a7e15043505009a8a2506a364c50b0d913d4e2e783b49df340247a98f2b09f23ca2364c0430d920b1a065c2a70196020c0da4eefa0ea3bbc1e98ef8a0eb0f541ef90749d034ad474083c71d153ede2a6826c9f5f550473d4f1f86ce447a751cea304923c7a7d6cb9b08262e521d6c0410589032606480c3067904c615b82ef02620ff41d684f49f5713f428d8b4a97bf0efc5ef4cbb8a1632ea7d4d05f0cae4172167c2d5059e0b4a7cec1bf28113c667d48f2c9e2b10dca3547a580aa1464159803109f2074c036853b0f4a1be43a0800f073a4a82044c35501123e7a4c0d1db130115562a5843d067d0abe042854f040104562e983b48113022408a8eb90686521208ac115055e02241a7835706860c0c7df8eb91f6646548c984f709ba3f147e08c991e2e14647dd81cf042e17146ec9285280a1bfc3d186c30aa904561a18357069e022408a8fc109f20c0c7df8eb91f663eb48ca9193063213747e28fbd1e2e186c94087030dfe1f0c36185350ab642941de8c991f750456a428eb881130d3c1ab834301120054011873f09b604541cb956c823309649a041158686022400a82d50606376408c8f171f7a3eec7e083bf022904661a18089002a1cfc28882d501da376408783191e2e3f046a28fad1f56085c9f8808d1f390226ab48dd90686043c1a783570aa2021c7d78f1908063c5404482d32a1a0b5408c8fba81130d5c1a78dd92ad23c642018f150072022278ccfaf1bb23edc78c83031e2e04547e04fc98a22) (ReplayFast.packedGroup 6 0x5bc499823112ce253423293fb0f2a1d5440284b504b6250419391ab031e454c442425b872a096a226c31b0d4a258c0b789330462259c4a6846527f61e543bf84b5089a0ae44aa896b217225748e4890a846312d415c82bb046225748e286cd11ce25ac379c279028908c6352896302de24cc15b844d1ece25044a68465063605148c587950eaa480411844b5889a05bc49986a512c60adc15c86f3092e257425a8f6724d6250225ac8570de625740a384b50d4a258c4a6816f12661194ab990eb022207ba379c2b9057647148bc8856896b215c0b7893309e2137c27684e70126220a226c82f257a1a944b1816f12662534232831b037e12d43cd86e3011e47a4451839524c22502222c2b90576113472a84448cbb0d3c930416f8d4a258c4a682b5057205bc4b395730cba2574228924f0f361f2c37988a323fa20bc9618cb5251547f637988a3249e1e6c3e587950e2605bc4b388050d4a55cc40e89410b6a47f410792bc8de71a94927816f2ae6259c402879b0f9616d40b78967024e4af42ae896b0de60a3442b46f389261bca95ec4f109be13b42738882a49f1a944b1894d0cba2574228816f2ae647b618d84b2921720744a046f38d4a258c32e816f12ce0c6c01382b50de62dac417881d12151bceac4879b0f9615440b78967100a1a94ab985b48cbb1974ab888568cbb21b44b582bb0572471414288e682df0ae415d816f238a21b4473896b0de6122432e4cb58aa247b2379c16f10da25ac15d82b9238a239c918865d850a215a0b7c14502de25ac147888482df19744ae8cb50926215c0a386a512c606ec4a68451063607bc088816f0de61e5c25a416f8af20ad415c816f23db021c1ba4cb592d62556442828f0289248e77083c71d811a964aa8923126632d494186a4a27f0b7c808492392aa253449191ed12ba55f4367913ea3db2554ab68941056a0ae41938fdaa397023472c4923857e0d644914955929a13c401382b500320ae415d91cb23da24cc927896b2362215c4aa882f0156023488e8e751cb24ab4932c3c71cfd2556927896b2afa257435c91ed1266253415a82b705720aeca2b926512820c9c7ed9029057e0e64491841f12a9493e8f6893312ce253427884df056a0aec324855b0bf215f48308fef078e412a8f6d1cb196b0d0c2468cb512d60a6444251cb856a0ae48e58373297e473e01380192362473c05451cb929a009c00c893320d21ae4abe91b1233e257442b80ab105e11640468e78a0d313c426f85f91266259c4a682b5057625ac2be84710ab640168349005078e41da118c2311145466e05a80e091270c6c7ce879b0dc606fc15a82b92396224c8f48f1b010e466c49051cb86363e743d0872f220a049a1c1c7950eaa1e643b893db05be06541c1519b8af20de278dc1bf2a9522f645e852b11951eae8aa8f1b0636244429587aaa2ab1834464513f8686137c27682b505721614ac051038d5a0c6c31090858c1a233241dc60d107540de18d82369fef51b43cb4ff5877e3fd27efc3b91d853f66a49885291fb172447e4f4f8b120e3278dc29d0546049c44f49118b1e164449e8395113d0c6e201831b12223c6c203840f12993c6e48c840912453bc615c95449223100c488894508060c6c48d841512a939b64298493125d32d642b848f126527f61ca889892230adc15d92ae921b15fc1ba490783561a820f3c0430a16079a481ce811cb9079e1a28cb503cd23fe093889891fb03e438dc265047a1c6c8aa48f982a209a247ad57d2aee123484243a9894a128c1d448ed839e00ec03791ec91a7073c28285392206078a102c50b0409234636c90b31fb122ee00c8343004e02b2455d2bd13f9224681b88911fbe0d3c72e4891868e224244ac0350a0a4ca2448c3551cd9180629c83470acd08de15a82b71be20c6c45584f10056224445e82431e3608dc4698f1b04963aec3008f4c91230c6c278802b04863ef412388aa8c0313c401584df0032180492281228fc7140c3f148438b22163c44a8395124d0fe6302860b07f224aa402c5910b1e25041ca88a28feb3bc41e490668c3b1a4c337446d856e0ad418e442d85420a8c446425b804e13b410092108317114ca07414591a218740c58911056a0adc15c945711f210b447a8145108642e44818327100a3f6a0a2c42d11ea1fd448388d1056e187415c945711f2049c44880c1233612840c58911054613c401582b5057606ec23684b50f2a1d549008903238a1f5c12288fd028a22ec15f86c71ec2096c7cf442d8fea241c46882b70c3a0ae4a2b88f9024e22440608597233612840c5891105460ad415d886d11da3c44481884308ae06ec25a87950eaa1b1c1c38385024a0b7c47f84010c0a243435687a9085a37d41848fe69e2321b401382b50926242e0528b5a91db062c488886d120618740a281471086124c93b48d1804223b430e881d056a139ca24486d890e383240ec2b70572515a3fac61d0316244435c87f511da109493247f583162444abe89030c3a473c47a82b705720c0ca2b88f911fa0c9cabf461d824e08d40c589110056008401382b500320ae430e95470af20dd40c589110042006401580270c3a551c3fa849301511fd60c589110042006401580270c3a551c32ec5792b11187630e865c8faf0ae415d94668c3b18743eb89068fdf100c78847d7903a)) (q (ReplayFast.packedGroup 6 0x1ab425884a101822334417885b0c6242144a7880d053e0c6c15582b705720aec70592310c6a1a4c227894309661e643ca87e10f52163c2c9859527a608dc881921b0bd217841818b528c6b0304417885b05720aec7058695056e0e32319c6ad23d918c615c82bb0c5218d4705895e8b6f165c2c889432ada25a2294c0a9121910d621a847708e6253a21ac93508ea24a2071c027003202c481240c181820aec366886d2afa05bc4178853108e212c41d903f1071030606086b923aa03048d8812501c6211c140887481c7038c09380c1236214a413a883481c703048d880e3105e20da071c435089e03048d880e3105e2154ab6940f109114a613b8126886b113c06081252362038c0b782b705721aac21a82310a5216242c7838d126d08c6118816e8a5324a431a84a3053e009c15a8019056e0ae43d687a9285e1c9c3e2893723720e54a2b88990156444c945443582de1aac22780c1024a46c4071863509460a7c15b82b9057610d4423883b096a1eb4a17872710921ffca81884c896b0adc15c85890b1e0e3442444358b56030409291b101c605bc26f84ed056a0ae4a1495790869113672c92651ce910d6092863509460a7c21a86ab10861eb430688be886b1c9c47a91d8873f163ca174125856a0ae424691cf06e5038e060887b23620492060c0c101c621ea092c281109d038e13a81448183030407181250289087e71a8efa83e306fc7ce808f24510496092814b88a2114c494412586364e4a060c0e30182049427884df09da139c13a887e824b24bc4a48459024e227cab6940f1279038e06080e30af2098c15a82b906e2124c7ec814481c7038c092884b050221e2092c579056a0ae409240e38af20ad415c80e3024b124c1b840e388a205bc356956d0c6a128c14f831b105e20ec4249393024e20dc2cb87a90f2a12ca060c16f056e0ae415d957301c603044a5896112b643e44a981250296049c45085972a0624fa0a5c2751101049615b82bb21f2254c465860d0c6a1284228829f06360ae49bb87a910aa1e5486a81bf2a063c4441640c181c60d0cab98649053e05bc18d82ab024a251c4058959100a1284060893b072a207444e88290b2206fc5b58f1b2a9e1e549df85250a521ea4318863321cd03062508805053e163c0a587130f5218c4319858f10160d0c32480c1063651bc3cd87cb03820aac9df85b704ea149429490e68183049c44e80c1232e21ea0a5c58f06361e543e2914d16d6213c41495752af50496ab9829f02de128c31a812522aa24443438715029623242519573122205bc8aa87ad0eea252418d818f12a207c484889492ae605bc15a891f0a561eac1e38fec83e3128c48891550f5a1c9c3d487c523b20d0c736893d056a0ae41b885511749063e1cc8dce829713c426f84ed09ce0e5440e889f1056451c0f8887e824b55cc18d8125029620740c7858f0b2224dc44b84512726049a0c7d57302de063c10f82318c1a230a10fc63509460a7c18d87a90f2a51bc0a2418faae618d4251829f02de0c6c22884b30f2a1ea4306818f08da22f20c7c31b1ef5052e31a84a3053e05bc4128451102a18340a587a90f2a209a0a5c58f0b22208c1ca8812824b052c31a84a3053e05bc18d81bf16d61e54092860b2282063a092c31b16d61e54251816f024a230c306818f8f52163c2c889fd126d049618d8b6b0f2a1dfc0df84a306861924228843508660e7c0928809031e18343d4858f0b2224e41ca889a831f0c6c5b5879b0f961e540df82ab04621ea42da914f0c1214e429490e7220e3c6c093888c824b0c6c5b587a10f2a06fc15b82bb031e08c43d486050802049437b80bb017a087a118c58f0b22087e46083951119063e18d8b6b0f2a06fc30687a90b1e16440c79107024d063e15b82b90576540c44b40e3aae60a7c0b784b501c624a44978931108624b441084a108a218d4352914481c705bc15b82b9057608c40c780e3129625844ad90f92a06254a071c231031e0e54ab9829f02de0c6c07184a30c6a087c8aa894912221a1c3fb84590f961e0438f87ff123e25442118236843f18d425183952ae60a7c0b7831b056e0ae422984b30f3a087c7a787ac843f183444686cb1029038e14f816f06360ad415b82b90576251c4ac889d100a20a423284a1096602ecaa78591037e4b0c3ca879b22a21c4c3d486e3069e0d5410f863101c63f543d28fdc846355cc18d82b50462049c3c2858f089a251c4ac889d105211940df9239258645440439112846355cc18d8231089a251c4ac895b1052119425981c124721e6c8a886e30cb920be13b81448f0b25844ad818b114112d640e818f0f0a12d4417858f0b2e2282417d573063611344a3895912b611949fd879b0f96485c43d48058c1a231a3c2c4a72ae60a7c0b7831b125224bc4988843125a114431a86a527f512d640e818f094e55cc14f816f024e12d4494892f1262210c49681c108a218d486a86a58f2a32f445f44b5824e20740c79573063608c4226895912b607048a9887a889b11342298784889b0a7c0b7915528ea2522118c6810b1e25844ad81c10296555a0c7d573053e05bc18d8937127a24fc49d84a108a218d446084b30c1a1e743d68591112e200c093416f82de1134473416f846205bc35282b9057647140c7849520d1063e15d82b9238a257418d86a512c6) (ReplayFast.packedGroup 6 0x21d2010c64309e2009c15a8019056e0ae40548375255a378c0158021004e006448c881f10de022c2264125aaee037407182b70576049449580f7024e249c3fc913f1225049e06e812501c603dcab68931024e1fe4489412782de0aec295904881ef038c49490830539037615182bb0572030447591c512be037419389570732049c4b28231056e44fc07b43278546049cabb896485470a8c09384f109be13b42738145051e21fa151c14501c60a2c14888ad2a8220e2093c31b02de03741518467086a1e643f080c1024e0aac45c4127863605bc06e82a308ce10d43cc87e105560aec15c91c50546231c1938127051e218a193c16f0d5a0a8c06e831b08ce10d431690370f3a12c411884a7056e0aec216888d0b2e1eb4302860b2436424446242ab8c1a50aa151c8b701ba03040b7831b05720aec47591c512be114421a87990fc2440a14ec0e301820ae415d88d5238a24b2118c0dd09e2137c2fc831b056a0aec1188ff1209a41541e4813f124508c611880dd018205bc18d82b705720aec2f285e9073e23ac4a18965238a0e5440e956d071a257c452883112d216242288f1b258606fc392915084632e9cabb80f781ba13c426f85f9018205bc15d87f9124a111431a40dd818205bc15c82bb0462236c4a791c50d46251c251862d053a037449b83952ada16dc44c894b1292164485b852b0545037606e80f705471fe448c40f785560ae415b80f7201e0c1c81740f7929e0aec15c80c111b647144a380dd01c624a415b82a3202210ac80a848f109603dc2cb88990522049a07bc29d05760ae406088db238a251c31684a302de1a8c118831b0f5a1dd43ae8e6f01ed0aae06e82b5056e3f5c3fc891905470b7c07bd5771289037615c82b501ba3f6c06e831b02de253c15d82b90182236c8e289471292115421a87950efe469c316843101ee128c3518231053a1ea42ca8593100e038c15582a30bc6177c3d186f90e661da4160838307490a8e27884df0bf20c9a06ec949063605bc4a782bb0572030446d91c5128e115421a84a30d461e543168231053a1ea42cb88990b2a164c27884df0bf20adc1bf83810546406c0b786a301c6201c15585e30bbe1e8c39982c105924dbc01b80dd045a2092151c2b5056e3f5a14ec29d054623fa222c91b0732247221ac6ad0965038e07188b109e2137c15c839f0bfe40ca1cfc2b505720aec7ed83c720510c9e15c903281c710d44588343018205bc27884df004e0ad400c82b90576038c1938429238a55f436785f911d6179422280ab24fa3fc415f842512390c9e07184352ada22c41a1816f09e2137c1cf85f9064e17942228027003212749418b250155127615a82bb093a05f488f4445856a15f4226432792be0c9c4a1439f81c622c4278839f092219742228633255a0c9c427862910f519762488343285118ce21a956d0922212445884f1088a4ab443b862981261132222c2b5057244721cfc9f10869038e45880e3089e1a94706839e81c70d0c060816f06360ae415d865d238a238435684b30f361b8c22286f30d9a1f5c46c86290692038c38a462985760304366863b02de1ab418d84b30f2e1d4c15d82b9238a20fc1a18021056a0064433925b2852024c71e820f06b511160b780c105760ae432e91c511c21ab418d88b1068613c426f82b50bf2111447586290bca18cc7f84715a4c2206232ec4352ada1972379d56d08691976458816f09e2137c32e86f3127617fc38a47278c1a188238ac7150bd622ba38ac2b51fe20aec15f8915212224e41cc904c8de705bc4588327100a1bca389c4f10056090c92246f3a07e22ca32ec959064e24f221ac8b101820ae415d843511ca47144ad865d295a0ad415b82b90576540c49f83271fb60afc84889208cbb05bc45884350de613c426f85ff0cb91bce2f588b48cbb0aec82646358bca413221ac4350686137c27682b5057255e22bec3491fe1113615a82bb089910d61a18027003202b421a857d0c6a19ac0608343004e13b415b82b928ae50a485c865d0572237446c88670abe50f231ac343004e006405880c1116210d42be88bb056e0ae4a2b802709da42e40be86350cbb2cb4908463591ba18d446c457d91620d0c0b784f109be17e42be865d0bca156c830465d89e2137c2fc843511620d0c060802700320adc15c82bb11d6471424e895f1de205f431a894328ae02b231ac2b905760c9c8198ed3079640a221ac8b1068605bc27884df0de617e42be839f0c6a19742af8888873f0d0c21a8471073e216a379c34309be13b42c084f109be17fc33a46cb8d2619c2352c46508b2256232ec2b50576401231ac5e528c118ce23583471fee505a318d0431ce63f941a78e6481831bcc06045b786360e5440e956d113220944a58b6b0b2244c21cfc44f246255ba060c82f0182216c4a7863312ca1b3c31a89352ade0304417885b0c662594367895f02de0a7c4a78631119a16dc4a18635126a0c9c0e3908506360ad415c91c90f061dc40c78957073e25a49fc91df12490e7e14f86ab073d18d6060882f10b618cc09489648b6f128c842831b056e0ae415d83952ada22944b485b70d561eb43ba818f2a06255a319c0c1105e216c318816f210a253c14f82b705721284356863512be114431987950f52162432e838d128519762cb88a5024e09d4444463582de))) (q (q (ReplayFast.packedGroup 6 0x355a347c68f2722355c99588088d1f068c22786970d1e203c3389368901f068c25484ab101e429c51c480f895212ac62e480d834612a42558b351666115c4f4480b807e4bba404ccd5195d201e25484ad17aa105c3fec40f184106ae2068c32834712ac3fe81a303561ffc402cab708aa2aba3ffc46708a22b0a0d5c7fd034606ac233845109562d1c1438bba83571ff40d181ab08aa2cec1438bb2835712ac61682951665068e0d181ab095212b42558ab9157e0e6455841ab8ffa068c3ff84a9052a06ac22d8b34835712a42558b428347113c0d181ab272a060a3ffc4a9095a12ac61d8c3f073230c23fec44f034606ac0c1932b0f56061404392770d2e1a3c339855106ce15e41b687fd095612bc6a08d2b1aae10ac1e08c13185248744e147fd8f5606ac22781a3030a1a5c347867306da0d9c0c1932b095212ac6a08d2b1aae10ac1e08c268fef334c09f8ca08feb351c2158d7c8f571eac3fa87f708a21fe65508b1b050e2e523fbc7ab09562a9458f828717311fd62548b9b09522a9c1438b208fdf361c12c8cd08fd71fac65c8ca1049e329a3f5cd511a3e093466d47d78fae11a4a4847d79446114450f47ad89d613742c047ab8f5635041a28d2b0f5a1eac6a0834d25a232323d5d1a90f551f3e0298ce28f8b00449a347ad8f5635d41a58d408f5712ac257912b26b61eac69a835719091eae1a8835319351e96209914c8f0b0ed42e786370ce11e0e16a82d30022136417e478188d6200a3b7c483233d1da63078dce8eab16f4a7845778ae215dc27a47258a7a2344aae46c58a0e0f641a886550d8a1faa38ac15d0c8a41e413682af0e2743f48e246f385fe378a370cc7125091b3e776907f1d8d019e0d481a100cd1ad62ca81428d4b01649d2465d8c520602321c689245918fe068802c8c6b026c05085948a6b02949e1453380ee5102265c535099614ca319c03300c9147e28f8a7a86370c6c0604019803218fa0abc01902ad18b600c95328c53006490c45f98032268a2f4c01925c1178e00c92708b6f00648db45b58032303a2d0c0190b4116c600c918e8b3300642cc4597803244822cac01914ed161e00c8586805b006401644f5803213d22c9c52b24fd16265bd915a8afb16ec2de85298352241a278c1bd0551079e1e081e689df1aaca5e44ed869253ca273c1c1220d033e067805a89bf175caa444c98c76506225bc03b1ed112d628392b68967142c7aa449d8d6a4fda236c019043600948c64461a93a53fa226c47308c11116279802922ca08dc48b443589260dda216cfa7011239221fcc343030e061484587fd232619d2182c305086a0c14434827b11510c160ec81d7060a459c46788a7050e21921cfc1cb084213221cac6b923dd0e061238ea8860b0e5418281d903ae0a3c14c838111f221021cac30503b2075c4878275051a23a447c8858860b221c43481d903ae0c14148826902a220ca1c2c5530f450c161cf886884e300f495c4025860a0094116881b04e20e5440b427184ea2042012c42d04e20c14193822f121223dc01288691212138427781d70afe243c222948a804b02f42c78869037e035c01281d7002e11342a8855f237655844788087092603841fc86e10eaa0e12226c0bd0b1e1ac40df85b51de645443e788410eba0e161c283252172240422888fa888b1574aaa442d885a10d6139827510bd10b61388305085a0e5411788e2885b0c9c1ca88d710ca075c216921d0863083c10a8f06885b075c10682131e0d09c61388305120a21f413a839511bd0fe60eb8676874b104c25b439f84f22192138c305045a09c207bc1bd0d6603da1bfc1bd290109c61bf812904e10e06434890f0506233a138c271004a005c054427183b20e0434481d7060a1a3411581a704e21ae41bf883d091e421a1c0c30506fe456c1c0439583b2075c134826b034e1a54a9a438183960c9c8d7822f09c2009427780172456131c24082d90682138401284ef002e14a21bfc30506fe08bc1c043838b1e529a1c0c22d064e13bc2708581243e009419e80172a210dfe182822d060a487c11784e109de075c2c0948b10e50c9e06985a72a690c6e3b787fe860b2174447828711150aee31d86708573006481280a124310ade2d39452856b09b4134854d19250a8e2688c5084b7010412d429d808203d412dd2cb058d08de8c4906b0fde1fd2118cb1510062be20c7c3051be105bea0e8e83069e40d20a5c53b006e43620a3c3cf079a0ee47fd414588ba11d42348c3e824f06ec0dc81b7135104963598c9681ef4704a4040e38a0e0b1a06ec4651005031e35a8ca28183183c0c7402b8cd61612013c6950ce100862f59002803311b400c8ba7108a21c414681448033006406e8021103a3c42010c019038a049406e80e3018205bc18d802709da2354497829d12260a94908815104b6052c49384350f321dc410080c72152109c49580f707f20b7c1f140198032008406e80c10e26219a010c12501ba038c0b78ba7123e244c40f84931125006609280dd01c605bc00c8853108e211440781bf004215442bc8855096a16c2010c12506360adc15d8021243608da010c68b01ba030441f863d09e2137c2ff866e8033049407180c102de009c15a801905720aec01088d5125224bc14e88210156471422e86ad028e125c015808b1cbe502c875402b81c6) (ReplayFast.packedGroup 6 0x4c45f546258d56189246cc8150bfd14ce022853291af040c42c48d58c8a4f8a323c8290c8d23460d18300919f174c8b24335866a4272466cb9115f2179c5c743f787ee0e2c0da48cb83460bfa464d401075d231e211951c918b108c0a148c383460bea460c1bf1fc522fe1ed8834917b20d41ef90069177150432084f49173480c30984f4916f0bbc29148b59a160192459c2a70a3e44ba44fc4e3113d22c61e483df1d0922be3fb9164915b384470e83c71c2d22a6a2e8ed4914f384470d83471c25229628f82fc80330064451c1570895152e2a586a091433bbc7ff489f89d6185244ece671cb20c1c73d489b8c2a1a8244cc24f1c990fde02c83f6912f070c0bf4893807a21a23ecc7d9023518dea2a86288b0b161431b84f4911f2f64a218a12911b024c04789729117022c4ff4889826e04f40da48879d0e368472e48858f7214ba441c829104a1612440c615104921fe2b6911c856b01e415a81fc90fb01dca12487b834e067c0c1487982f605d40da4877901e43fc24a487390e60a3c1468a3c90eb134c297487397660a64501437d86fa15b2015c50d005521c60e190a890df199440a486d808e0db4056486989fa2d2a33fc817015910ce31481b487cb03fc01643e381d2039c0da41938f321e543b8877f07c60f9433f81930865219e28892ce90cb219471884f91c5d219627f85051d21218e4318704876f00741db486380721bbc36e93bc8cb7196c32c90608dd71424375485f8ef6106242ec2170a724192255c4ab03dd216e79c9055049e3ef242cc80d0485110e22188578a960d02427d0451f7a3e3447e902a8f4f3cfc32d8f3a89af171468d43a78a0214e4158842b0b8a1e9c26b874d0ece0e9a255c84f0955215610a885384263a22427c417081e2cf2426d421153a2a542068a989097055401643f787ee2992424c083067d211e880841308ce41c2422c5e301d5131635c84830989210e28593f4908311b4115483f834e44a4845859f072520f618a8cba907713ec84a483981f620de0b881b4906b20d441b8eeb07b23b0a41bc3c107863b3241acee51de920ce04081b4906320c454d8a910ab62a7a418cbd1179a15845f8482f867a0cec2a584488d4b143491d8d830b9617343aa857e8347068c352451f8346147a3aac1a30ea920b60d1915c8197068c065482b83464022414c1a320e904560d18114904f068ca04482583464d02411c1a31b6920860d19446903f068ca9e481d8346522240dc1a3218520660d193868bf3068c2fc4817834651422e9c1a30ba520560d190229027068c57640fb834603ea408c1a32745203e0d19026901b068c8ff4807834649422dac1a30b691fde0d192568fe3068c3f847f5834642fa350c1a30d4106d60d181b4892312448ba47cf87222bd23d5c1a30d4a0bf2064c1a30b4a0abc2a7808503ae011c1b0911122fa4f2c2b680c924e605740e28be1249502560b38213012912b601d92c489572c542068b128953102c61141b180122dd20d1cccd0f9e12b40d881a31ace12a409f9399263a0d0c9b644a9895a36043e7810f18c612a43fa8d2a89531fdc6468d75068600d40d890e3042e1c1437786dd0952058404c800b022512a60d883430346359c25484ab0f564d8424c8649234614e46a047ab8686068c6b384a909564d7c0d890e30e021efc28287ab234633bc29c93671a451fde08781a326da359a3fac1a319be359a3e7cc630346359c67281b11ade1f3c6958ccd00860c549769292895b12b46af47318dfe1b0c991423d8b9208f2256c1b103de1cc40d884a9095a1fae209840916791cc60d884a9095a166e59a840d1661126e20681ee858713942ff41eb842e0d54a3f41b18fd6068c6b381b1189e315c1298c4d01fe4acc24d8c48836306c43f581a31ace07ac129849b195e04fc68b9437192107ae6b781eb0f9e1cc43f58cbf19a20b0c66980330b36490c181851100ca330c36b83c90e7a1fca0d8c1eb0362549c16141b19ade0c5c0f581b1021e31d418b87cf0fd6423c37082151a3907ae0f58cdb04a61fac68f8cb901fe068c6b3849b256632723f7c035267107ae3f785c50fd6095412b8cbf0fea330c28383c71ade1fdc188861b189e07ac9968cd90e72195c9ab47f584aa095c0d18d6719ca126c63c47ef8e62334412a8d868e630e5c8b7932b0e611fae1258249048e336c161c1a31ace45bc25484ab1ade32bc24d8ce319a204fc63c8cd325a605f4661849707760c441a182c3189d17be32485ee8f57082ca974731895612b43f591350fde32c21d3d41100160e9a393c509049e528234bc255042a077438187010f861efc2fa84d522851a3e1288730895f13f402082c8834712bc34787f508061a5c2ee81a3095212ac5d587ab101a1abc39387e90e5e0a248828a388f571a5c0d184a9095627dc5b2845716cd12be3fa8ce3095e1a5c3d583431902201c69882c318c9201e3fa84af0d2e0c8c40347f58d2e068c254938a895f203c02488110d1e144434b916f034612a425684ab095e048c01188130bfe13ac1a087f5102a28e451a840d1475205634b880d034612a425582891755204e0d1868f0d2e12a42558c27146e06ec25584ad183e12a461385dd1cae30aa408c13f101f1a3c2888697195e490c673880c8d2f1a5c1dc83c5195e04fc6af480985ba0c8234bc68f22de)) (q (ReplayFast.packedGroup 6 0x242682583c91dbd239e473894e9117222c4cf48f58ee6471a099c8f51211034609980d0943714ec61142f582fa46f2068c0d105e9255650d895491d74b04475926c989f01fc19f4c4da1ae0b1228fc07f03690a86437865f0a3e0a82624c22f055d30fe926907923e530ce1f68fe0887f0dd46c7843f04dd21a601b8faa85470b1415188689853458429740ab902e02aa611c50521da078a3f5c01105fd166e0f787eb0b35304e8298e7706ae413a607d2c703bd25de6078093011e25da607ca1f011626e25f5c17d015d2f86081824297b30dbc0574bd1809203ea5e5c3050c69166e2cd81ee97771474a16822a9757368c9e3870d011e4f32385d2930e16368a5d3c4292ab52d4e2d38ba691ff2d4c10a88fe96a72d4c7a54ba781a608aa5d2c6a10a3e185242fd3e7173917de03c80b08be31ce430d885e899f17dc26785f0973314343d685fe96f701e45b3c22528952d968a48b6a96a7083c7854b4b8aba16ca598c10304892cb69198f388bd317a41c648c5828a119c4624aed95e209e45a64a1b94362e4414b89fe957b2af45ec4ac39cae2a1255fc3bf1fba0d3c72d46cfa0fe1b3c1e88fde8d9f41fc7fa86ce90af3b1477183c11dd910f61bd8375087a215a4fbc4eb13ed286e145828914352af69c98b8490ab2dcc13f8bbe8eb34a1c3ac8b1890a7214c10c885495730954a384a3da94a3c8a51cc4ff12c3146c63d48bf92c222fc51e47dd9a0e1f72226c44d1471241679e8e7b042e4172480c9050432240255aca8310062ac2557cf35069e3cfa455c8ab15fd2ab61de8e5a90e721cc55b8a83052227524adc22b0b4e517a49bc2d107211f7672c8ff11fb63e043ee8ec0917f0d4c72048bd9a5e08aa45bc1a5126d167e1c794ff0b3e49d2081c10312b5165e45b8596906b22f441a83dd117d22a635c85fc914f229c454834f06aa3afa552c50d1052197c2bf4a9d89fe47e40ef45478a8e0ce254ccb15018e2be2547d3b709d6559253dd4590ba2243e0838103121e090253cc547067d29de790953b1c4d28ee51d8f388a9750d440a45478a8e152a532cb3527262bfa522c437076128f672c834d1fb5092e12582551e2d0a6614c828d161528eea3f8fe8946f19ac9854a2b9c6e02247af4a239cf2059c76d4a138916061a506c26726360912501c2d12a1e4bf24fec3c120cd27de26e857e93e71a541c949f18a1a1994414858093c7094c1238ebc926f06740bf40c9a5fe032204ac2530129008620480208e4b0834392429d87920a72316c3050c5917e60e185f8923b50ec9ee46f5923a1bd2472c8e5126d2476143891c91af06bc46b45938d56164a347c3df0d1d270e02393e88edf1ae43b74577860a15da2c4c41f0b11033e09680ce91db10dc1ae84db067e008c26e83b4854315d42b7830509e905be1a1816e83a70ac4476407183a601c2078c2a101e1269e10b90649347070c53c480b8a36202a4b5cefd0a5d12a65cf8ba10bca2e5223bc4a908ee28e243fc34310fd25a6896905292cf3eb45cf443f887e0dd24b2c25504963c724b1c3050b6e225a4b0d02d1cf20d247f5495fa88a282a45fc3c5117e3fea4aec5db27e643ea0c5cad115d22c0c582818b15f9256e08381b492b33b6c1ef905a8ffb1ff461745e3860a178a23bc47308ee30c24abd3f1171e104c5c249538b0e0ff245ed007117a461c41a44a98962494c4a944118822105c254495593ce2be41488b188fef161c1f5805a822b1fdc08a4953aa5a119c2348a2a89731a9c7fb84b892a337e47f5831520ad16c62ba86b70b62165c90148b991721a824a0ca671282294a4a7ca7d1a0524de49b9427151d253678b8f371e6a23f4783494b8d6e19ca4a4c5cf0219251e54c80c714fd251632b8dfe9287026c050802c8c8f054c32347a58d5a17aca1887a4926724cc4a18a99082a2b1a4a1c41108262a724a0c291139524fe0638ac6927b1a543394647835214a40a88646926f0a2c14489de926b24d449b8ac708122ae249bc937080a2af249acab5126a2ac249dc04706d621f2485c9a7121524e696381e291ab49cc1d988d48937298424d8a5c926f104c49ac40d155924ce5498ab5082e2ac2498ca61018e294a497c51f1195234e15888d280b30c8402c8142925b0d7c652492b88b62afa494c30f1b85006617782f10031249e0ab8446924b38b41068f0c9247084c1038e42924323944f2828f13e50ae618282b903050a0614089e4923f44cc1038fd2923b09d414689e2923709bc0aa885904d5234681291252272234248cd2d103c911763eb8c0917fa117451247d79e321f5a48bc31d0a3e512248ad123248e006c180491186a6358a309cbc712222f3a291c6130a4522de30988b6922739fc1048f94922310345e5490f854a06d2484c9091b99243602280fa80c300d4030490b8d221a7c2df48c588a229122dac0590b6a2314180405980b204bc1804909840e3752483c68b1ef9241673e82131e7d212e41080811095215642a8e2a92030854713443f868210fc1bd48ff840e3e6247dc2071f2523e67b083471ed523de28183d90caa52ba47acdd30416370a478cb2127262bea475c54d0d41214e4298f4a91d304bc30a48e7a5560a3414c828116f123961438293052a2832471c1ef23b62c42470cb81018e2f2a46fc049134d23761fa86a091b702041014131a76a) (q (ReplayFast.packedGroup 6 0x27dc24c912f0e26543c4578d45199a22aa3eec23506c6113c153821b0686070c4448489092605fc671903b13ee053c0a8881d149e34bc3ee49fd93fa2cd2706c61122e134ae51189ca866b169c6958334866f466431d83371a5d34ae1768d2a88df11bc5584e099cb24c7471349259fe24c747a04923924624926f8c02728652ad670c8e8f07963a0a3eecaf10fba28f455a4dd58c5206126e7c08b13d927e614986f504f627e2681cb5304692de6143827b052a2de2511cd03144536d66da829305122a226dac9d9050e281a504ca09151518b607f8603198608fa0e3c1c70c5936960468984926f24dc5a94c238cd2198c61188249b33034c11a4d819b0208d21c1ca5314c6272c1c18a588197032c474d371269d116690e8b288197032caac915908b24c543d685831b32369428785810a3a36d435c8d5111d220a26dac0af1b532bc46724da595ce08dc87e91690501366606587ad0b0635140838d990a39032e22c84251942339405780cb0a1e14745784ce594b6294c53095631395032e3d68423262a185422c8ca1080610946728139028202bc1818ae70f5a160c11a82a7080233344578227044620940654ccd947a33346db4d35a2ca20d25ddc3af1069041e1218241020e4082578cda91b490a0637a8ae90502294a15dc6b909060aea576c08b14ad2b9e4f48a5b15a70a3457f4849811e25ba114c2292829147e11382348923212428f953e88b31eb42c1845915a605f4022852329b64f2c85c9211092245c4a8f8ae714b9114e576845316692b9e989817d14ea2592569c45926961eb42c18491118e293c121924522ca1b3452eca5d15da2bba52ec59b14ca34d40638af116862cf418d8ae6949f090c6a248bd95a6265222cc459023e04840e187ad0b0608d42368603248a293c0138185029e22f2527c459054e4dc4444832288b3338c45b8827112e053c69781c320761eb412285831426061c1da844f092208d44638bbb1a8a166c28784591c5232f222cca5114ba295c52d8a5f08b2293a6d4c213040e38fa6d2ce27041a3c1a569cb1b166a07c45694ca38d16328a6d0c1bf131d25c60df89709b33143c19148bb917609ba6c3c103047d257e4af81ee9b0344bc1154d7d861e40526bac5411adf0a9448d4d67a0b63cec7b990571bf213ec12a92fa9ac72c842068b1c9abf42741c785a305fd34c669883dd07863b5a6abd05b0c36415a6a8c1cb084a050a6a3ce9b1e6e0f2c7a04d419a62411c1e58eda9a6b2ba45818ae106362c02698cee1209a0f1482d44b38c22457a200c40109663cb427d8f289a5703341c94335805a033419a48c3a6f2230a691c6b9233d337e3068cde9a3f34148e14d1d9d823b7418a8dae8e271c4c1204d17847e17641374d0b881a2cfa681c16b02da3852677ce09078e3802615cd270d92332245cc253048e3ae2340c68122a1115622a8c2a8b2f165c45c46218d5a188246ec5d311b9339e01b80411b513396591899315f6139c5904cb9838616dc35a418b83162bea3ebc66508e7152c2ff444d8fae11cc226487390e6239c65c883499c7069c0cf817e99bf14ac2d993cf0c492ede5db8cdf06220c5c6f24cdf9fda0c4c6fd4a49854a239a4afca4912bd18fe1248e9a819b033431f4c39a0be3fc418a8dfe8d973284989824a804f1a3401345238d161b2a203c415080e30e2179c2f30a45336e6938d5b06260c446344cd988762072669c49f1caa334a66ac1790285334e09f889682f305e40b981b493af3abc64b8db713ae28f246ed171087223746124cd1a05e0c546f94ccda5f63aba661c5d9249932c61208d448b0f18eca0d44018966142427f900a82bf161c0af802d0802015c0da45978d2a165a22cc459063530962e9916a93fb2cec22a8b3288a72ccc2298b1a828f051c4fe83d9184927f60a389fd20012dfe2288467168d2bb66588b1f08a22c8222ecaed04e72154145827316fd11363eb844d08b909e66018b9504f22df265fc1c3194d32f657f880316692bb65768b04997341e4a35826b04d2175c9f9447388ba11642398a42996b054c2234a47948e116c52140cb819622fa23bc4772a5932c62328459168532be30182430256050a653c1871ffa4c4a46bc60311ae050a3fec7fd17a920b61209435105923f67c08f9f1fb623f47f34725848e393c7bf8fb51f963f1c01d8724994b43f46a2424b8496518a4b2c9651ea2091c7e74ca38d261a6c34e88b89093150c424490f921e090a3fec4110ff930961e18ff28197150c87280cb056d06ae61281ab1861328655c8f4104ae3a6a64ec1770cfd20ae0bd81751055326e1e4834706aa39aa626cc4d0acd2b5e56b80c0992f52ec8c28ee7078e3b22648ca81018e2a9a458c6b70c8619ba456c28b18611b4e45888ac80031b4c00048b1916241b47324889823e04840b9846d111132361f686a0990b20d45774c2980a6146c6144c81930e02344ec49bb9376022c5124c7b981a103c602481b825e206a63cc5610be931d60d181b50f5603340164aa3857e472a4c1ca571556260c5518a8100422a824d7cb81178a26bc5e78bc700422c32638c469272520ce03e883298cb082c75947098e121c02631c01527a93176053809f0b29315e09b8c51902e47aa4c0c9811d19308e1f88ba4910f221c6118da506223662611c313062e39824c0c88d1301) (ReplayFast.packedGroup 6 0x348c14c404b839203ac0619139224a409409c813f0806161c0259247282a208443f826f09b613ac38a844d11e217fc24b92f280970c140e480eb0186031409f8587009600b489c9125204a04e4119809706f612646a2810d0bfa199c33085cf122e17fc21385a91919126687e8499020e13942ea944929610dee227840314f22834211831d2892522ca2f84e5184652d204bc305039203ac06180c5027e161c025802d22724094707813901ae2a0c2fe8649012e490c4a485fe812f136427b850d289220041bd948b289a025c5484587839203ac0619139224a04fc119858708e62a149238ca1154b24046724a8588e62a1224cc6bd09321c5441644738a2217f433384728b0f072407580c3224a409409c8587248e5054157882106ee136c275854d237e1cfa2c3c587150a2a1e2889242950b04fc541cca11b51161e09f8299204a09a40e480eb018644e48928233150614443eb85ff291613ac2e685cf08920d041bb844d0b0e2962541d02514ff09a46a2828094f32bc40924159854a05642a59358909704e4425882294df1744083491b8206246a472c69116890a66472829894d325344e98a4b851229fa4fec9fb22d225524fcc09d014616524d2d1331942094c12388c11d712536143829313fd08161a882049283342c0f749219b82373214cc2991281246e5f0943510b124564f18ea284fb29bc13e89d09223007c17f48c3960a298414689ec913b409489288c2812f4fb444e809727d507c698b87ad03e123060d481a7118123563498689154923060819458887b27e4140426f86ea10f4157826e917b2c1c4018b48915b3f2c838824f1e91227e6a28a9890ef14ac034486fa0ba417c8248f3d1dba528c7c848699a2e32ba092ca63139629545298a4b03de164429581b902491fde287851c8c8f3cf482e820b1f21126e24d8a0c8c830c2c18b8def1d26366a31fc6990cdd15260da81030a9117a645c863f1e2d161e76d82531e7515f60a7908b113e29e22bbc251085911966b181ee87070d0c24f42c1815e05ec33f402186460b04010930b146e1434181813f0bfe490c3d685cf06864a6411a886f044a455c5778f270706061c1b388b9263a1fdc1038f80870722e414042c1864600841c142a189fa0b0214cc299124107c698a861513e1019e17585e880430c8c2118323084a07c401085750ade15e418e85bd0b760c0c9a784650bfe00ac0c4865f24860a842e78d2703ca019c793857d12221134678931c88cb15e42d58ca108ca161c3388403089e23c450689fd011e07942e98c2283e30c8c201831d084a00842ba856f0af216f42dd822f15064d3c2bb802b03120a844078d2703ca24440f84577845e0c8c20180210af2109445e934f19410aae5428a69150e0c6c53741f1954209d45be402186461094191842303e20c8c201822f269e0aac0638577169a30c44e48c43004230ea2bbc28b03de2cd459e8ad3132d0aae18e82dd0646100c2bb8bad16be2ef45df8bb51a3e0aaa2bbc31d05ba0c8c201857716162ecc5e18bb916c617ac8e18d05218915de18e85bd0b7621a42bb84e5122a110c1528641123515de43483230bfa0d0c201831d0b7a16ec18185771962148487f83af0c8d21a60f78ae115fe23f470346478bfa10042d584770c8e4404434464797622ea44d2860b118111de6668afe88cb28f46db8035129907c6191842503e24c3c91d840119ae0c8c20185bd0b764d3c21181410c2a21dc456846515ba335c987861508ee191c0c148ada72623544568add994a20d246ad39303de29944fe8b3d15a62d3243bc42308060c0c22788770482334c6a2934b22ca22220f8c323084a0c8c18e8423045e100c541930f2476335c2de85bb122a4d3c30a81f110ee23545dd41f184822b746a28b0503e22bea593ce271cfe096470a41f183de263c0f88ad095bb32845294ad38bca400a541c9a5175a2ec456e8a8303e22e524a6c401129921a67bc905f1fe221a46ff48bd917a296a53ec0c7166921667fc885894b3296452b8a4b14be503c5284a73815e011464e4a47905e111a506ca53272629824fec98f2726265a45ec8bd03dd258655b8a5b04fe29ca4a6ca3d192e2584757492586320e3a47ecda1160911962328b35169a11c4590446588ca2c6c2338b2688cb11942358b3a91ef3efc1238f3a918b464c9a7457d8afa1122392c7251e711bb636a86ec88b727f45bf8b4d08b62d0a459d0151bf23cec7b690568fef253468388fc874f0d2c1d346978cae1a5a2b6c56d187d1b3e20186ce8a930204506444396f229f2179c5a305e508a62a482288107020c22143e583b20f922dac5b505f907a612881e8857300443fb413189ba04c20e2c1c505710e9e1e183a69073011441c46978a021a5a3d2c4130f49198e1a888f687ef1a741fb43838cc6032c1b3836d06de108c2a8813f028208d41c888b318c64d74a248ca10706139469a87dc91670db404381e506de060c0d3815302a2207464246638196198c1b48425080604fc0c38ca1144627bc4f689e509ce25ba455cd0f118a291a331c0cb06860c0c331813f030e32846958d67124a38243ee83d904263c823eecad313d11c4e2c5858d0f45198e21180cb046a0d8c22782a7084a100c18187dd027e0504200831d0e2619a43318487116620746508889999a2992389c2a7296a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f44994157803e0c8c01481b3039203ac968801f2ab21a4434c8cf906d619cc524412b926a3d0a086c0e7107103ee46d822a805300a407d810d23a24b4486e836b0a2219d414c410d81f6007c01481c9176e055c8da9159021a04aa0abc0fb0392039c486412b803e07240a19159025621a44fe40fb803e00a40e49139045a03ac8209025236a055c17680fb0092237ca7e81232916136408087ab255e19e480989fc81f7072400f80eb204a08b40ab8029176e27f2014c01f06420c8c0e48029008e039c07d822d02860764095823f254e0c144fc873f0a220ae20ecc047003e07240a191b522b204b4116837b04d2076465789f926fd00a600f802929d60a62014c01f06420c8c0e480eb236a012413782cb005208b41554029803e072407591b5024600a406182c30bfe234427585cb02610aae0e480eb0186031400f91b5064601241f2902520820bb4134812300520aac9b982b505ee207c29188e685ef10f449a42ab839203ac06180c5003e46d4191804907ca0aaa176d4151f6e208215ac85b05010aae1258aa484df007c0e480eb236a0c8c02481230052030c06283e5204a41041168321118a4dc48ca84d909b62344a0a881f04d21a2c349866f11cd09ae35c866e83e33a04556415d877a379a0abd1b5195e03fc275941510d105568bd8624814744045678a6680970bdc234846713bd007e09f82ab0096007c20180a3025e108c21092c101ce07241168c930a92136c27585ff113d04361168c93056a13ac48740a385da109402580e7003e4b0441181f102720434116815702aa4a9c64994551df20054051815d09d609ac13742ed83e2043418e842683e3012c00f80e72582043402381558272075c0e4822d28aa212a086c2ab0096007c07381c903e2043421183f108e6039c96081c92152020403c8b67016608b46a29249055e17f41768370821b012c00f80e72582208c0f882ab0806043421292c101ce072411692a72492324c157837b02ba055477c84db09d650fc40e85ff06e2293c2278888821b012c00f80e7021907c618c81f08557072402580e7003e4b04486830303e2012c6f1801f01ce07241558473a87e08b41bdd2c100f2324c57a84e30b690aae02580a305550bb633386610a510aae18181f10096378c15583eb084244cc00f80e72582208c0eb81c901ae08b44d292491926212c77c84db09d6013467287dd0bfe01846db42ab8096007c073830303e2378c086c1c9084e0a64915876f287e0b4408641f18096007c86e84db045a324a00fc13f003d04366af82fa803f007c210804b01ce04340abd2d10392021c11981e502ae4d0c3d6858303e21dbc200826f949e09ba086c1c9045a007c21284210096039c043813902ae50fc8e88ef903ca0f8c135810d04de1dbc14c426f8392035c40e8ae71b6e28f4757805300c109ae11988a90586467c17f859f04dd04360258087003e10940e480e70842055c8e881e5287e08b41198d45121e361c27284eb20f20bfc8889457021a246a0abd22b0531007e025801f25a2021c09f81e502720f8c2018233045a0dec211831d060a11cc286930b03e2197c92187d7014609ac1768157050229d421e8aef0dea0aaa239c0e706064b440e4823308020ae41d9890f0f5a0dbc41a8ca114fa11da15cc2991a8a0ae21bdc04b003e4b44043813f03ca04e41f18403039208cc04180b312aa3284286865f248609ac4fd42f7959211d44ec42b9a2ce0a0200fc04b01ce072400f85fd14f6459c13ec2810dea10f413e415f94ea23da00fc13f003e108c181804b01ce021c20181c902be079477c88230572113c6508cd911110ae633a887282bf04fc0258ca105320a0433a893b2041056680c8dfd1e7e473482e41039f2a082c7a0409d8a2253f200fc139027e012c04381c9003e004c04e881705aa079200fc139027e012c0438403039208cc24c81e507c6007c2fe88c10106056200fc427003e03440258139027e021c24c81e507c6039c20181c904660c1404180b31a8a040c11f802d02ba028c1bd89548167279c52a828d15f1020e4d2891f14a629847688a62803f012c09c813f010e12640f283e3084e039c0e4801f0166020c2fe82c305fa378c0acd16713f5049633b89468107100c11980828167257448784e50baa0bf490d4083913e378c1f58472803f012c09c813f010e12640f283e3045a109c0738403039208cc008801f003a50fca2a82f705720fc405985fd1182020c1b88667090e05640af40839182020c135812513f502ce77c81c90466035c059844f024a2af4444894d13ad04964d2891f024902ce1198371010602cc29486750d79126602580e7039208cc02390dd138613742708511121e161c09f84990a9600b22c3c82311ca29222a5c10908e619d44aa4499884e04fc20182b9113e11ce6a281ef10de14ac58381171691113618288ba872b361410b8cce86f7125c33a431b89d60cf2161c4d9058509be2fe854b0bfe198426c85a91135025e5788a231942272a040c08104ce3ec4598404b827204fc0e4822d01d644940258d510842227404b94150452138c275854d0c2a1a84086c6b90531025e21081c92272449481284030466025c22784bd021a17f451b847320420e54a458de314e22a4c5358a9506362a5a086c1c922724494812823314fe20b48108298812f) (ReplayFast.packedGroup 6 0x1806281860092530c643c1491b8ce229ca488c6b9122123060cd88c0923315148c84837808a02a40bb8671106d245e0e0801f12e11a4e3498c32854713e4151453f8a7e35d2484c503189923661aa890889e7144446c413189e604c219bc487066d244ea4c8cee90af19c462846cf8d9e215a488c63b28d108064198200921b0c140e18dd49207012484948f79e7a24a479848e5956a239477083c51d0923961e183dd1c2d11be750846f1d4e0f147a3446f87860f7474e408387d6020a106ce2f041a3c3a1fdc3fd07f6148417e404b89d2012c2378ab691a3143c49648c58206418245dc035007e36ba45ac3171be51cc61e58730915f22bc79e84fd1e4122be27f850b1fd922a635d85bf1106131a44ec87b06de338a44dc4292821222618a85b4910f007c01041259b3e049473d4881a03a3804187906290ff0d3c81748738426501a437c1a72116357a179c30505e521a64898f4090bf3e84089484b944613a2422c1a7033e0602416cb1713222c3c90e8b149057075498c481f8626140c67b481182fa19d2338c671003e4a6234ec101256519c6119929b04661a7434c8691102204fc33892d104660a940108cdb0eb120460be8bd88d3b204400f869d256617f44728817a5a20082408c811027e356a408ccc91022027469392c1103e0f3440b869d2565207e1528aee902f081c67d4811827e356c04e8d271992142c8478ce10352336c61583cd0b6a319c0be89fc8fff1ffc4958ac88ffb2d2411989968887456444b428388860a0c57b47eb838618b68ac8182850719244a78283051e2ba21c7d0e100de4aea1c6c1510c5a09a2114c38d04520e3a3ecc01f13091f5e1a1909a8f5708541098e3a8e23150c38845f38b8a17ca34dc17d0d35026687187050dba1bf4859803b0a7201bc19791a3013210a49814585803e2faa2a0c7c5105602ba09ec35f236504de2a085848157007c09e813701551e0628890dc8edf059c2744731806609643ed47118a1e0d7c2c046f584360aba34dc13d0d351b6e27f9285061e1cc2101c4ff061e0154101469d803e047c631469b803e315a33cc053116a368a339c01f046919be03687110db61efc7978099050a54ba32ec53b0a723e2231fc63f06260c54839463fa0160c5c80046378bfe06242e789528c6b460c1bf45b9819a16e2318c67502f2422431f461f8d6e16fa30ec1c31039178e345861c8bab1abc30f45b580a6080a2d8c505181d16a61828015003a4d2c32e459f85a60b5426c87ea8b2b02940da4271a41209c22c3c69b0d3e009c4f8843c8aef00ec96d93888a97369455041f183e2240a07dc1a702a203ea2a4c32105a510e609a88b6822b10e408a44e989d20a6229ac87706fd13a64ea84e913b21ae44e8915b003e25b40de89d313aa27744e689cb082a14ce30685eb267913a6274841313b914a62e380f30fb113a606389d08933091c7e64395910e4a24109820d072a0c5c78744778a7607da23ac03d169e47c2239cfef1fb60d2c7f5444586a255aa21ec68d127910465b880de880f0e341c981ad09210fbe3fe8bd50822101a101c0352609075e0eb859504060804236882684a309449e043e58926061a179c2f30b6107c695a81f11cc90ede6ca8395842636e20acc85f0ac205621bdc5a506f10c06249867485ef153410042eda11a3ff441042d79bb23f0418a8f9e85971a0c9be42b99dba417c12c8f3c855754dc16b427f923e14ac531422d9aae413a0eccb8b051a285a0e4cdff20be0c3c80d41af9a6235020acc55f178104961878e66821b29845298a570f02299a072c93f151903164ed8a8a8187295454f827f14e102961f788ae81070edc180404d9b2e02246ef401f818a013400f811f01061a6434881c9046604fc2fe80c3014a4acc5cc8672818717f48778d5b054a06a434e81850cd6124c2459193251a349c644915f126a2bbc1dd8394809b0c1404182a5003e031491b811f035e1a64348823301ae030c05292c12566250c338804d28aa160c09f95151ab60394a42893319823324125806102650396178824b0b35031600f8083035203942278897010e14d434c82a50d22072411980d72ab203140f291d1063251e4867915b0cde32c445e891d02b1031604389188143085c7bb4083818a043400f81c90106048408f8135055644e4a1c884481070724086801f03b20284062809b05720b2c2fe91b101ce04e41f18827014a08cc0a988791732100c8e8822d1042020c0928a7515310b2e0e4810d003e076405080c501360ae409c8403014a4744119822d01ce0f8c4138d8710423514165891f010646c44a742cb94aa03ae575827515f1031600f80c30136029405080c5179614cc09f8811060a32e2062c10d0186007c05291d11bc6026c05081c9018a1ad493c84e109e617fc22240c58272007c06180a1060a18dc1f140c3803e072407580c3204a03144b142b98d6a49e42748910856b1a3434a866e8557178c41c415f8f5a4c54440410d8392057c09a810d003e047c09081c9060a2112137c3b9079e41320afc01f0392076405080a50136057c39f84e10c6a1ad41f1831928aa45fa0afc1d901ce007c05288c703920c8c21281391046209c43c81531b0e057c52e41d9803e072467180ea82af351452e40298c62229c1ef8576803f055c01481c9003e1a4485d8d5b054a)) (q (ReplayFast.packedGroup 6 0xbc2794871805e2e92414c02f119d20960178b30904700bc46a4547805e151a410c02f125d207601788ca903300bc4524815805e21c2409c02f11051a9601786a4834700bc0d14755805e1d52407c02f1051203601788248fe300bc41147b9805e208237dc02f10391bce01788188ba700bc2e946a1805e205234fc02f10251a6601793788d2300bc8544671805e2032336c02f0fe1186601786a0836b00bc0da45f3862e37822cac02f0b29171e18c8370828b22ac620814518b230b20fec3db03f9152e2f58ee086f749b41bd4107820e459a165c0132155047608e852b059514f60db81b909e3007c4d04433805e070c219444b87a60f54770429b84a600fc14d444586061bca1a2c44520620d1482c43a7997e4262114d24b055e08a2197c36129b10a9e02393ca854b082c9a44201901e23aa0fec3d91dc1079600f8980816729a405941d183a2084c10c8f5683a338cc10a8e94836700bc10041a992860cba0d0c3cb266d046e4bb854b09d101ce335931680c31c0c3e185f2805f3324039802f267e07943dc809d0a220b6486e950d18d2327c6258c550026311c27f824d03c21c1436e82130686311c0f287b9013a312c15282a703fa046c0308c5280e7079401785110f720a9415382d921ba004c03981fd0426081c63e40738f720794017950d0a22437499f809d034206a408d818100e613a4639816d1965046e0f28369130901ce0f285110f724374a868d6b250a1c1436e84ff068600d415282a700e6346463f8169257215dc67492fd1a1901ce3dc81e50a22437464480f3049a4a1438286ef09fe07943dc851105b20054a86803519c2014c04e86990352074c0398d49089605a47a9811b078a350a039d2850e0a1b7401a896c805f35dc6b5802f18bd018695c816918cd00be0398cc9036600bc03083a6810753f426e929680c3338428d89cd29ae1bfc361852d224a020a017c1d1061e33240d98ce100a62734017852b0c3214f412c94d700c21bf484b8e2509e21ee448581e489e309642018b07022e13c45a4872908421dc48e18b3e8a7b33240d983a7827e32aa0e8ccc9139a00d467080530a36007c03292990dae16ac44241b3806a3384029851b139a356c18b861b22c501ce0398c5f0f72079492e8671005e1a6434881a10352270c0d9866d0896074465b8cb30caa2f9c5ee84c708a22fb20e8cce100a633244e6825929ae43d437f80d70d864e7c041c5ab253101ce66489cd005e01cc6ad831718bd01ce3dc81e524ba19c4670851b03a2270c0d980831966362c6338d4929ae0c3c15885390dfa01cc3d185c51afd020e0d98671193e1ee40f2925d054a0a9c0418c4b18da316c12c8655217a4a9c444408383661ee40f2925d0ce20c3c03980831b0a32dc6a685c529ae4b9c68d41b38f7207941b082d4810719543388ce10a3601cc0418d430e6232a2041cce103a20e9c6a940738d3206a40f287b91386112c34f81b305b234e484e84d909ba020a017ccc9134a07943dc869f0d2216fc09e81e5009232ac348869f0b7e47844e6802f19c207444e58d11049a03cc0f0870713a2146c0398c6f18b6314c2e382b10a7a1bea039cce103a235dc6798d3d0b8e01ca4e8c1e5008e338464a8c691a9633f4029820903a5273627f92e8939700547fc49a583ca011c892929880e714f4039496d86860a9415392fd25e233ca444cc6d0416314a3dcc8890f724b440f247b98606338462f912512da26148f08c7d253216ac64a8c7709fe4e7c3dc8707040e4a124c2d125253525c628292fa92db449494c85ab224a0c0c670929b1ad6478428d8cf3199213fc97b84ff04124e2223bc35d08ed09c62f5860d0c410846281821104e24d22444c01f253507966b581e512da317c6938cc119922224670496d842633220f2cc890ce207924b1c3eb2641083e1078f828f6f014c41d861b0f6d20ee18b86328f6f1edc41d487d869e21f24a4c3eb129101ce15880732219254e1a790e0929f10dc1684949948a008ca7c494388520ed243ec2190a7201bc8a192092a61110618a8faa87c7053422091d321150b0643e83e3058124fe168950f0b4923ee1ae8a02841f08541078f0490ff23ec79f46bf9dbe319474d45f791763a6c0198dc28233364c10c8dcc81130d0c04485512a1a37ec79e8905060614142da8f74811339ec1ab82b90aa20d0c82f80891dba405c82b9195290a23b418c8f3d120a412482885c5077a3674280938881130d5c15c834326aa022480b905720a2412418c88ed05a502269aa83d706ae0ae482b9049086e3cf4a35811901e6022223bc8ed0e7e004c00a8a8e85d31bf438186c10f860ba426990c6857321fc81783471fda24fc79e902f06864b4c0238d6b20be0ae482889c3219e433418c84db08ee3b740be80aa88ef08546fd901700aa00d40e782b10dd61bf485685f71f2201cc23b86bf04c603b407982451f8117de37587030f8635ac86990490bee464405242b9927e4b4c82f8f3d0a0a0d0c8e883030b0a3b7415c83d71bf61bb601f86eb253e1bb4382493fa05e0d2c82b493d891651aa38dc25701e6171c38d493b877a527a052c17b014a21e2496c01f015d1f4e12c85010b8a0f2c8fb876b0ec21c1c3e98c790f3d24ae382803f04b22f7a43fc87f1cf504c62758130907319c441c482b856620aa34dc6710d35) (ReplayFast.packedGroup 6 0xec61c5831b1a063c7a1c5d2d1199634a418d8cf51af2010c1c583b11a7e53bc3a887070f250ec611992e506ce4ecc057438b863633d411984a10716081c4c3438b810e065c6948d6d046619f425082a70042318418a8b8a863749241178d790aa2021c00f831b071601e443685451a5246443e7955118c232b41ef8ccb1ada096441e438b8d0a129c0c881970cfa12844e086e718390c6e924801f010e154434284a7094606440cb867d07620e2c1b38391063626fc3738c1a876308bc924438b925a46c42c1431b975e191400f919928ee2f62171c50321410a7625384a500aa0c241714237868e532a0ffc4a7065a538c3a8417f875e4594242934482df24745318b230ac22d42066c1530186070ca8580cd243646d41c940cd85fe0e2c348407d80fa0b4c26d816f089e5214167950d236613740e18ce302fe3ac48ac88db0806522c06181c3003e20946a28a5f14a229844be8a532846489c931407d82de113c03e80c3046e047c090919523264dcc26d84dd0bc645c4a8f829d2626033418d846d03fe522c52c813f126a216a066c11f02420c14066831b887218c214ec603248908de221842303863ac406182370bd2297211bc23f1af609020c7cd89075d05be0b78049030d060615c905c82df01f484d873f0a1e19d203ec0c3092a01f4094d371030d01f60b78129023e04848ca84db03ae053c03e87f4825305bc09480c3092a070c0c088c7034e054446d861d1b0606ba0b7c129018612540e1816f031e06044d18319107d063e0b781c3232a136c627908b026a06d20b7c0c3092a070c0c280c3092a070c0b7919523261374a458ca70ffe259452b83fb14cd05be0d3812901861254463861d0bfa06ba094c0c3092a0af40e18161003e521416a82d3059e54348d9940d0b52004c27b84db09ba05441da833f11b611bc47288cf0ffe05bc2bb90348187030c11b856d031e1084094801f053a12140a991e7280a1a24a3b844900f64d2c11a916524960c6a14ec0c3031e1084094801f0afa0a741d8934b031e10840618129084a08dc2a091b10a8e15f414e83af09d60ec4011833f003e14822bed1b10252160a14ed1b10bfa04a48d8818f084210942b682370186151c2a08161106244dc5ed860f20de0a7480645478a820b5416791b3002a0ec4418904a8a83378c238936b05a911c66f182cf2951030e1178129031e109411b8b2527661aec2389109084246c400f89070b7e151c2a089c305aa004c00a80d516ce0ec409c8827018515062128421003e378c09c85410a4344744d740c3859e522ca5480c288e304a40c784252366063c11b84252362378ca5b4237831e109421091b10252070c11b8485097a11c42be881d09b214842d188a92362063c21282370842070c0948485097a11c449b86728c1f3b8468e8bda8afb063c11b8421090a04a425e857d0386063c2128237097a10848d88485025211c449b81a72a0219ca2aac6950aaa4272238c92f05f21a7c0a8914a846f063c21284210252070c11b8929281a0b5416981a7029e054c00884db067e357a11bcb250ada063c21091b10252070c09c860f0302501423881a70df608dc2fe88348c1f183c094801f0f89183e0c78425084204a417d82ff09c621bc0c7842508420bec09c81c3164a007c6cc81b4846f1094210801f046d15b609f818e88e3200424888be87ff004400d86b487f711c48809077207a0d3c747430d807e2bcc0f142a7837a488a0c7d3d1054e048408f830d02f211b400f818f06b208d2186c135054f54140c78323031e0d6400f91b50d1a34046a88129054e22da11bcbf9178a2e546008bff1372103c29a418fa75e12140c7812f07f60ffa0c7c129046e52145db818e846f063c11b81c3090a220c0949159176e474416a82d32a1a0b3c26c881d0c82407c1868e02831f15b411b818f2362183c2048be305162c4a307c1ef05162fca2b6c18f23621d6211bc56d0c1e070c2428883031e46c40948bdb0bfa419c16782370eb32f741458b108adb183c8d881290386007c182811f024205f4a428135115603345ed85fd135e400474583490eb215b481c460f8252183c374d485176d183e0e18485110604a48ac87df176d063e24291b10252070c374818f2a3a4564441860f0eda1f7e16982cf09b22074440476da3621214374818f2a3a2edc307cb85170e2e445c48b570182183c3b687df28562e3a0c7c485031e0fec4a1418f8252521437491b1031e17f446690549287070c1828135023e04840b98179019a24be0d182fa91074c1c8da86fa8dd312143748b5d025e0ffe1ff92af1c1a5472374cb5d090a0fee09783050386546c455811f024205cc02b80cd11060fec272917080c71ba402a806292171eac70f48eb8a0a46840ef48dd860a08d42d08d00919f11bc4728209042e233a0dcc4e9037206dc4bf48d5a52600d498048cf9d6a3e6c1e28f968583427c2b4402f805e0b02052c02f01491fd601787f4915300bc45442f3805e0bca055c02f015515060178540906700bc4194115805e045230ec02f0c390bb601782ec880f00bc203415f805e057a040c02f0101232e0178bd0915700bc66a48a5805e361a2bec02f0af912460178490911300bc6124885805e23720bcc02f02f1165e0178596903700bc40d4879805e21e233fc02f0cfd220e0178c7489e7))) (q (q (ReplayFast.packedGroup 6 0x1e421c40839af2038c0418d2907a60f7c6ae813f1959020e6bc80831916093c071804706d60b546658d6d020a02ac6564105894e0f5c6ae831918c234ec66294d68157020c64580e3049e35e4055869d1aa902ae1e383bd079634a46ae8cad008e0dac0be80aa81c7093c0418c8b01c635cc6bc810b1a5204146aa83a10ed61c1c1b580470946141c66587d31ada32b40be909918c24be46894105849e020c645810b1a520dac02384a70946129425084770e7e0b542708105182a309c61083ab0b7104160858d29049e020c645836b008e35b416a8d79094e12940828c11083e305c6ae4105a19e0dac02382d50b12063c8b2817f087604140e686988217093c6bc80e31ae614040418c8b0946332c02182f51aaa042c1648733216608dc69f83650909042e17a8d5506860d1c69f8437129e4b6467a84eb041645c4656879f0e0a1cec18d810b068e34fc96c84eb06864cca18dc3471a7e0d0c21b912b08c225246ae932d18c10bd602184a3074253449bd83430fa634fc96f8cac8543007c17a410b82c205f465686570d1e344c2ed810b127a4ea478a8c03068e34fa127cd7901c635cc6b282a1049e34a41a894d305d31e3439c83fa849f359415080e31ae635e432a80831916129c2528047049e32b419882d5199609646b6831b1aba0c646308d3b29ae0154174433186860d84198424f9aca0a840718d731af2093c6ae8655063635b2198d4e71a7d0c6e630861b094a128418b84190ef61de43da87d52149093e15080e31ae635e432a8083191635b418d824f1aa90c6e252934d07420d0c3b182cf0e82318418c92a11a750a860718d731af219540418c8b07860f641e783dd1aaa34a46ae8cad049f332c630824f232a521426e842322d5093e01a834306c234fc29c8197842a23aa041c0e31af235cc1278d6519960d5c10b8083195a0f740b48fb904b2218a041c1971aba19541a98d29066235541508d3b0632020a0cbc3cf032e1e4438384b68543129c6b6831b18c1093e6bc80e31ae60cc46aa82a11aba332c10b846f1a520d542248cad02020ec469f8f15148a344c1f5824f1a76167468343b18a02129c1d8838a88df0cc46aa847708de34fa224c3311aaa0a846ae80870946129425082bd07be112421b94fb183d0a862668d2906aa0f4c1508d6c899b0cc46aa84771a7e332c237c4a7065a1d4438386df069e0cc46aa803b042e3ee496a846f19590cc61988d290a4234fc2a38d65099a35741de83a10ec61de41ae84a509420b3c181841a8a8f0d5c9a644cd86ba1332290c4a7065a1d3c3b383a10762332a283c4a7094a12841678bf517fa16245fc44cd9ada0b3c6308ccb06060c640c887471a750cc601e8330890b10dc5fd446f82c2240a1d8c32d0ea21c1c28082170bd90cc61aa94d0863733140c842e380de129c251834d298612120cbc35729a5064610b9284827b0c6c17140e39af2064409e83311a52141c1818c8b09da34fc071836307623592071c03d1ada038c6ae83d3032d038e181803d2276355428384ed1a7e150c6b6846f195a038c1ec8d65086e32644a48339189e442c3d6446f860600f489d8d550a0e13b469f83df1ada038e01e80e308de34ec324894906a63592198c13d060606446bc83310632322c6b68c611a760b843a487430e0e1d3425a9371195a535c66544b586860d7c1958d3e866304f418181911af212942508c8b1aba0cc41a1835f06d234fc6b2832b079e53243a743319aba0644645850f027a35e425a8d3f00de1484198861b1ad90cc618184a70946129425084190eee1de485987d529de0cc467a84cd09aa17bc3e6452187ae4dc465644b59aba0644645813d1af2128c25284a10a861c4446882331ada186c25a85212a460ce41758c368a432b1c606808f138d12d62878548887333b4a778d20827b10e469485211af2141c2b0838b07b2359425a8cad0a4215846bc850707160f1c27685471aaa04f42be856d252e0faca7b89f68b3b0c1c6b6413d9af2141c290856107160f1c6aa84ed0692151c09e84a7094215f42c187ad0cd245c494b82bb1ec62fdc5539457137515f62de85bb110a15b66b683071a7515860c88c8a8a8f148421c81910a8e35e2150c4a50942186c188841924ce0a822a3cc8b1a52357428383d30715148609e8d3e896b10e409e8191089235e20cbc4a50942065a242c4a309420d34a6244798e7205a4a7a4449991634fc694850707be0e2a21cc13d032235e42878c8b1a7e10e49518d648873128c250834d06561d3c3c694fd195a0f74a62413d832235e46458439027a34a221cc5431ada11bc32483531aca0d8c3348439078e11246aa87ad086e174c2ce833888730d8c21c446f876235941b1930f087211261ef83c7195a32646aa4439807a038c69d84390e721fcc6304439894a12843b3877b074235544a48d5d0c360c4420c43b18cb20d4e25184a1096a0d4c1ec8f0887170d24195874b26dd0dbe6458d6506a634a2071c30701c60c6e87482e0832f0c442f880e28323007c1c5831b010e15446bc84a309420ec40cb836f0c9206440578bd9068633d46b28d3f07b253bca60847886df160c1a1836f19ea359469f83d929de42cc39983fb9086332a0cbc0870aa2065c0c8858306da34a20cbd4b31a51064634284a30322065c33e84a1236242e461e86e71389) (ReplayFast.packedGroup 6 0x554c339805b004a089411392e506da027c0538c5d0b9e174441c80210bd207bc04186b5080609fc54c40839e7a3fb47e090572092079c817405b8cbe19940ce86190eaa19cc2d3801f0386554c335850d285a203c18291b1030e42348438ffd24aa061494680832706053c9d581cd013a547c02d831915e224d4392884e839b070c0c2814f16b506762e5850d0bfd04a6968812883330c142cc4025843600942d04191826a17e200bc0170cf505fe00b90b681e3005c0784177802e06620b8c0170d8d05b600b86f68293005c343413d802e1fea085c0170f51041621582c08203070c41981d681c7273c52b40ab8bd651c451e4083824210ca033c49305a9015e00f8986807304d409d8838805b17343aa401780ce34ec01680391a52005c041804700970c648ee402d98c200b40418d5d199635b418a8057195a012c6aa85cf07d60ecc689824d263a32ec1a183db1aca25249568d3f027a35ca02bc02d027e3572025c3c9298e1fca01ccd5d005b35b4016803907aa010425284a1062249ec08540399a5200b400b8083094a12849698511008e35941e880e30606106c3bb873f25a241ec85983431ae6532c69f402d995a00b400b80570072066c0bb80ab039634a400b807900f6020c9699375013a464c6b28d7319ea332ca76820b0992012a055c017033e067400f8836807300b402b8403002e0c1401c80ab02e2068c2db40ab805a02ac6948083013a359418181488157005c04192d31a5100e600b808300ea01ec03b8691211e484c08092d3015634b401c8d088203128c25284a1088e130c61a405780ce34ea016c105195a005c080802d02da05dc840402d802e0c14080804500ce01d401680571a7505b600b801f02da069403b883682db020c2e7869122d504f63f1874b046d04166b68c61062213f425284a1006e041493d82c6820b0eec6aa406798c2019c694829d0e921b5c184931080cf019c071c0830a22437400b4067802e011c0418511060635b417092d1213641ec3a18d730686041469f406399022a9a01cd0a302fd00ae2e883a6802f005c01580391ad900ae0158d731916005c1aa8ccb042e51fa01cc31518c100ae01592b1010500ae0158d65002e0af41b78c8b094612840b682e908f500ae6b28c8b02da005c1e08d55079a35740158cad0106173c94b8d3b057a0dbc2ce8ccb002e322c25384a50a16084c78184750e66001ca67402b9916005c01e84a3094200e46b98355005635941ed84791b1900ae00b80391ae6140c041802b1aaa173c64584a7094635b40318d3b00ce35741ea8311071634fcab3930d086e449c1758bd680cf00e46b98d6d00c634ec041802b1aaa322c00b83550a06173c15e84a50942258c1f58109261a137c69f837509da301418184bd097e2082031cc8b002e00f4183813c807335b40158d55002e0af464584a3094213f401c836f1aca0f6c0b48e47264d00e66a780828057322c00b808307920e8c3b287670e9a1e2c39c82ad1ae6018c01c8067069234fc2a1802a80cf12bc6b64039802e0f241d187650f160af464584a309420dbc01c4063894612841a1832b1a7e0d8c01cd4c51ac9005e6458083002e0c0c694809d0a22019c6568d6d05b231840318ccb002a0c3c6ae8d3b12c635540718d6525460d7401c8d7281c70f140b4834309461284171847b1a7e1e441af8707250235ca033c0831a521444aaf801680c7318418b8d6c807334fc0ff8cca802f064464580831a5232b401c80171aca05a4031950d191635940b480630106129c25184a500ce038c5188a2f083e5482071cc8b1aca05a404184a3094a162494a8a21147e34fc1ab95211ae6544c937871080cf05a40418511094e12942508a2514662144520834d06ae34fc6b985431946478a031c0830a22129c25184a50942018c1668067146621445218a410666006485a40679aca020c28884a7094a475c9678d55078a28b42c48a3480c7129c25184a11422285c9028a14802f005c1a1835d06d234fc6b9832b0ea21c1c1a9401781061444656909b0636543400a80171aba53346aa85cf08ee3d4c9908d3f00ce018ca91886680c7020c25384a1093e2fdc335834f1ae500e60b08c8b195a00e404184a7049e357463083311aca0e84a898ccb1a7635b407187490e8a018c383878d250a023c0e643a1868607343c4879121661c1c25a8d7306a74a0466541cd8106128c250847d08f619241e281cc8663020c18d8be506ba1224249831910ce123c25384a3094a128460c950318690c6e0418c610a22544c6658d6d1a760b843a4870725260bd692185e8849f32b46458083094612841278d65299a355423b8d4f10ce34fc6b990b9092646c41a78c08849f100c22789a28323322c04182f51a52464c04e8343063231846b68d5d06363594665814902c2093c3c4879121661c1c25a81911ae5052625284a1120605246aa87630772537a18dc08323260d0c024851126e60b6c6b98d3f29961d44383819119950bd669d8083094612846949193068635b417087450e861d9c3c6874d065634fc1ae8d650292058423e82c98c9217f20a4c0490946129448190990246355468980ed0291093e04184a3094211ec23e83b90c9207364338d5481c70b840718c6a82ff172407c83a882170c4427e82c6820b1d34a6540e3894e1294a3240ab80f6)) (q (ReplayFast.packedGroup 6 0x1ee42758151195e09b201cc67306e604d408f81210386007c182846d03221fd401c88070036054c1bb87c927564d94680441b826a047c0908675087a19cc4cc810110810dce09a811f0242007c0d5857b0ae600943398df1020211b4680435386e622fc5db832329362382051c0a320c240cc7a083531cfd106610c876e84031adc100428985120a1c274441181e62dd21e1c66309aa1b12017c36b005d0d4e1a78352848b0f0c122421186aa0842152c5050549102e01b8440822b1a2408a41318c2204c2074c6b301d1093e021824e87f714443134081834e02021ecc0530dc102661a7809882bf057c2c143358ce2235a0cdc41f0d25045634a81148103066c0404327864e0cd2016c5cb00590f4e012861e879f2bb44c943cd879a0712049c1e71316024c4bd43cd83ce024c4be43c7a27a498204bc187012d09e613c8ece858301e4a2741198582084c08c43c1964208bc2d587fd160a023c56a80bb05c207ba1ddc63d1add0ee6218887e87631424282906080334dcc00c415d9bd205746f543ab96062c2c5b789e4875322847778ecb07ae403201ec03d19fe36f40188e2285e3042c3d142ef88524b5a14dc315006e140c38690970e761ebc162855f273d0836545823312fd028e05193d6840f083410382131c8900ae184802a84df15e439f42438caa0f7459d406180c21baa11fc3170f6d05de28a8517002d013e027805102ed06ce9258672835704fc00c94b7028b237c5db4019803204fc1904019803e008411f80490a1e234418283190356006417882ef03f205142de86bc828b008435281f90092143c18281b309d6180c2a2853f121a0514491896512c207bc533884714c106ce2bf84f50b76174c25941ab835623a41218571045e04d409d81b28357090c2dd801f004216f4444831903f208fc4688299196a047c42c86a503560e2c49a88ad093506ae491845b10b609bc0d5829b0bce21a214dc455185d090e00f80210a1e4e3ca5a94331b0108fe00f881683cf023404784e8838b03dc42484e8835f245c0938a06835b007c197410b8c0e18ac2ef86a302164ee20bec04319cd0426020803f27bd03a635786a91889039e94786ea81c712b494040b19bf235f482b40a58212507a03bc047213601da04dc23f1986090a03bc13f125a01dc96484dd005e011c04d83b5004600740e280ac813701dc96484db22224744017892d10f6249465081af16362ccc594926916662c6c229845f23622cea017c07723a200bc2128496805f011c017804723a201dc84d8b09219e433426d801f279605f465085f702ea05ec0b0911109ee02944928425092a192481088250136039c07180b10535038e46280e32065039e35f80e31da502c665080b10796038c81440b1842a351a03bc01f00ee011c058802f835a00ba058c32f00ee24b40be80472136433c0bd93cb20f202942458b091c161b2c321882502de026e7e18f931dbe3cfc8309031040e1c6a03bc077008e004496492d109b6137404d832f015a46648d680750d2a190c0f3409b82a6039c074809b0b2a4ec44f98a4680ef011ca4380af016250fc8be80e701d201dc45189270bae165214dd3810a523eea13cc30f1db9033612b8ea480230c648d980cd0022412c18c82ce819b0c641f5859e80230c6416984d905aa004417f83eb059e544c8268319059e521416984d905aa004417f83eb1dae544c18c91d1059e521416984d905aa004417f83eb1e6e195c10a83f10026136c27b87831cea21f40b39029053653941c4833f04c609e48238555019a13a213cc551089e0d5c1ee867504f10e9e01f821504a64c7a1d1c20b143507e6191950903f24c2c35c866b098107e60fc80cb06d24f420fcd4eb064654541b481f8874301cc065438b8ffe20145584375816a0a9a197c047065d0dbe01a8dfc84131414104803b03c619bc38043638a82378c23882d505a623b421d801509ba504a1afd52b26910d4e28282170aed0d3638b813c869304fc6a24345837a381a01ec03d006e010c6c94333a0b2195c82d419da41a067429142a98cc2199c30c40f7940228a407b8a210552289420680c6855328a450083330d5e007c4ba81bd05521ca43b889f5145203dc5108359141e103c8e1876905ba0e5c2384333940228a407b8a2113ea0ccc2048a1e866703dc5108a290d5e007c4ba81bd05521ca43f08a2709de283c21287711012470a198c90b04323c02195c1bf023903de5148a010d5e007c4ba81bd05521cb43ce80f7144a523492f40f788425424513801f12ea03dc2c48a0f0a6a105450f40f7803e25d4513837f0e5a1d740e58421025e287495480f705ba283c18f92af1206050a18dc31b22da379c1ea8e00863736b46d983bb1b610c268c980490ba242642498fc8860f295458c855d162d0ba62088f9c85c744a441742e18d5e0a9a160cda7042a364a156ce9f07be3d3214ec5050dd61954384427f8c2631ec2058417180d081632a85b083fb07f4102424f806a5252122c03f0dd61c1437786fd0ec209643ed91f708c6432211bc34508e5089e1f8887083ff0c744b1832283cf49b468041cd8ba20734122814d2706070c44b818309264d2a0ebcbb712d228ea0e6d2112486136c0e1919114f5020e5b88b6a80b734741299132804b197c332819d0c321d54286942d060a19ac8d8801f0386) (q (ReplayFast.packedGroup 6 0x288c0f789e7082e27b20ebcf391b863a6c7a08f3d047e3bfa0a3cfed1ec2368c6f240fb82be007c0a384010aa203ec04380a5194217dc416913303c21bf438c81d7123e079a0ebc0a51a3a30e45db8baf04c609440eb82d6814b008405241e7976e44cc61c840304aa24c207dc15f003e08d407d81c582e6328409f893300fd03ee57881e70a8a0894059802101f6225a0a3c01f046a340c3e4839102be07140a3893f06ce081c5db80b3248a52da103c403153207e649881e790e644ca0a3c01f1a0607140af814703af020448c87f0828f2edc87e8231028e2c420e2c919049602043fa8ca082bf057c8eb818c834b04fca74418d81860a620afc18d0a1a160c15d801f0a1e46c435c84dd03964754a828421027e057c1d781a50692147c48741a5815e04d43698ae6831b007c2c191b10a3a4c543d6818d110e340c46e81a7289a11346f189fa831b46cc21281f88163415c05893232029062e0c3884a828b1a842ff4027804a009a08bcb05028a2c0408b8359160d0516582864915fe10940f785fd2202102482a41178c92162457e80bd0b1e162457e841f29724f448ad812f031a120434583fd05ba0e5c1c3875707550356097815c80730084463402d8072079c0e280c3028a16ec06a8117084e03540f385bb038a070c0c58407045e16f401680c302c2051417991b31036075c38a8240831705140e281e7007216f42dd80d5022e00b406181c302c2007c008842705e64c3c0eb824110b24d2c7584117838646d40ae951d2a020e4c40e83f719ae20348b940d58b7616f401681c50186070c0a280d5066a0574a8e8d45275a12ac8098a9881ab07140f3822f0072070c0a2801f02721fc406a867f19c500e60f3802d038a030c0e18145034a069c8ac815102a6124401c84032a0208bc6a2889f031607bc0b981170781079e0a281c5038615e40f3802d0186058418281d7113a00e462e88b683cf49741b4818683af183c20081d705ae44cc6a2841083af16ac00f8bdb1f8a075c0f78af913222b8c58c8b15068a2c420ebc0f3021210046c887211e2609346148e9704b500b60e28025005a48ea0e2c2990aea07140c4865f0ea9071614c8579236605140598d1d003e02bc61c913304b204d4a034145827e051401080b281db21642798d4480e74b8c44340098e0e320c02086f10226002400283d50dae01cc07680651b8d03b615e93e480e71c1c64180410de2044c0768009000a0f240e28ceb0dae0af40eb807327c2258c6e283151e8901ce02080651b9637246e284fd2ace4c844b183e11b7e146417386c10e661ebc1d6852f068624842d5807283af0f241ef8041021e3f140eb8ef7266a38120ebc041057a0ecc1f593a100ca37fa0e2c3db0009013e319804f191d06ae8308e7f1e82217481941a3804245da0ced281250a41720c8c41317b9063621092350d1654120bcc58f0d6248e20b9ca5303de298408b8a5482bb0084a8d414f85f20bec27294d4824703fc062c021024502ae5598179157602ac27480c3158a10140638a8a81572acc0ae80ab02c20312055c6b922b605e40b98161003e26240a780af155202ac5598abb15820e6454d8e75031e2a8a055c1cb02c2007c0578989029e2aa455984c50906109454d80ab280505ce0b98acd23ae2acc0aec15d158905e60bc8ac5018603140c2c4212a0d0576234815c82f32acc5458acb0826031a0b9c291151505764018a8a829f079c0458aa8826b07141e683ce82533cfc7138f071e763d040fa870f1ce104560108b38815754348d98910814b007c09d813510ad00a60618a89005204540618bbd0386008400f8129160a02ac92280a481572c1403c808121fa07340c18493015a2eb402380aa8253030c5df8295160904560618a89160a04549088295177d045658280a584f62dca014c0c3160a008406180a5030e124c5cd801f135200a40478a88814b00840e18eb101862152014c021112e054c0c381c30186007c5d68029014a124c03e40a58186070c0108eb104e500a67588273175a053c0a9903b19c6061c2498b9b025202941f1895d1ea6045437d84eb09ba184401487550b0104a60c384930da619ac0e6812913320cfa094c8a70492394c21683471c9504860108442823f00844d140a380421faa04dc7750dca0f9c0ca818d01c101fe82a82551e71019e489815c807b0c141ff4039900e2292010c11f0242030c00f813f026a00e422792b302f211b4051809b00ce4ac43d88021080200f403f83b7040e0e5411a821f020316ac614407f9266216c5064067823e028c01c92b3027e030c033948b064601fa051c11f024204d401c817908da070c41982f7020101fe49981d680cf047c0908135007205e4236801f046a01fca7e806709b6190c920828280ff047c0908135007205e4236801f046a0c140b992b3027e070c0b08643064204040d1838d291616dc03f80a3232a124c14140a38a2222c40514039807204d40e1801f12363ff48438185029e04a4117819108360a0a0c8cd2f0b06161c11541298386007c01c8135123606140a9814f027e0644094953f01860d4a0c8c1c3003e00e409a891b05da06140a98ffd027e047c339948b0506252c0ce86b70f0a18e41fe83f9130500e601c81910af206aa0c8c0390c8608bc4a58101071a0a0a080c135027e047c09081c30202) (ReplayFast.packedGroup 6 0x3e411e40e38b5a331c037853909f25044196842925524a343ad8f370292145c66e405181b2331c037803121665044196842925524a343af8f3702da0144415409980de0d0c27c857701c60a5c14880990962045a100c1f701ae07e49b98303120213e432b8f410b6a3de20fcc36b0b09035e9b980d723260d0c024851105b60c2496981f709f237646cf8df30432370c01d82470aee0264142848115be4a346fa41f7a6e641740fb865720bd07de8c983430092144416d830925a64dcc480902f1cf63f0479e85050076091c2bb8099050a120456f928d209107ce29d8f86835701fc006418b831637f410d870b1eed01fe09f807e81f700641dc81a3120101fe04e804905aa0b6427b807f003203ec0f981ab0ce907ce010895e8357012416c84dd05aa02740f940fb813a012416a82d909ee01fc26e801901f60dac1ae81ab03e7178c8eb848727fe0fba0d5c01912020d0c0f981f7152607e430d852b035507e682f8f3d0d2e41720fbc4150bca3de47a085b51bfd07ce55b8413082a2fb4a5c895481f719d4116865b01f62f7420b93d1186103ee209841527a22fb203fc343003201fc82a8f3920a2414c10a86572a861bf438090970f7e15aca9785391f1a03ec37a902a83d3196c19941e389f64a44aa141c783f2367a0bfc01f218105be325817e828f13e479f410b8092048a06bc9451bf9025628281e280db3e447ca861b1f19003600c8fef1e42003472c92810dfa425c04a806d0ce500360068f2104a60294760400d801a3e047f68f211bca4a4c37e9097028e153c79080191fde08546f280351fb6035c98f8fea81af042c00c8fef1fb614e406b834302de3c8410a81c706462edc52a41c7801a3e045bd8f211fda379494986fd212e051c2a686670c3200647f78fdb0a72035c1a1869b1d8237940e3801f1e423fb494987050dde00d40578161039a217a0e3c3ed003e4d2c990410b80323fbc7ed853901ae0d0c085855b02de3c8410a800d1f023fb46f292930dfa425c0a3854d09d63fc413581c70d363b043988fe7003e02bc9a590b90769071e7f48323126505be00c8fef012a05ba06bcf2100323fbc10a8fed1bca4a4c37e9097028e1c043df88af0ad6538432480d6828f00347c0806d1925042e79080191fde025410a80aa812b00640068f810b563c846f2822f055e02545bd8c93120e08047f78fdb0a7200d410a85b10cae035e6c18ff0812b00647f78fdb0a723c8472c911d134d01b610d8146801b003400c8fee801b00346f2401d869a0882006c00d003a029472c401d9e4200d400e820b0a0a4d4a006cde51d82007429d8f21041614146928fed250a1bf438287010dfe42b436a87bf0d8607dc0f98007001a086c41d8f61043a146c69b80450b5619ca022c565021614b200ec06d003a396404a80450245025676080951fe201b41318f210416035c87d8fe681af3c843cf87050dde096401f90c904ee294a04ac06d04c64afa036c2651f3d00760f48ff100da021c1318f21041614141328f9f27064d8c7608015003a094c04a84190412071c06b81cd06860432103c31707b107a613181e91d82081c91b8f9e840f08ec79041e99e421414105853b007601b4103879f0e021efc7388feb0dfa42cc043855103d23e7c78a946b1fb6447417741e99e421e7c37e825910c207a47b042079e421fb47f341f98032079e6e182171bf907862258e9907ae3cb2072c0e5128e0474544948110ee03920a7c319029d076e214832883ab417c82483cb1db9070618788d48337399c80c834f201d062e1dc8c931201056e31d815a815b011c056415f806a076c3f741378c1a04da0abc5fb11ce173413641378baa4d4499d4109837a07044c340ed95862a32069c5051271032e0848e98812f21e433a4073a4ea313c3f8402d966e02aa013c0a701a6169c193909d029a0d940c140258d4e11ac90a4019804a0064443802c8033009c00c8298804f009400c856f004e004cab480150af24dc42de85bb01da0eec14040278a1e09bc0124019804a00b428780250b7616f41828019236215e42b783d30b2e46540398013002a55a441492110d9a1bcc0ab4019803200941b48cd70a1e16f42dd8813261e2344013832103361852013c019004a0da466b850f060a04dc2de85bb1026234418c952500e6388400a83f5105100660128233102e00640c34025804e0094443801f0196205c04b40cba326032a04bc01f004a221c28780270a3a2bc41d0818a804f025c01288870e22143c0af836906da009c1f2818b14462bc4917833703aa0bd465041d593da27a422889ea804f00944438027123200840ea4027804a221c1b6801f059a0da411a8027045621040d3908701fe09a413e4027804a221c1b48097003e009c28f81d58276232a04bc025110e143c2c1938f261600641b4836d012d0516010890281f73dc48288da31bed009601280fb2546027492e850d003e4c2c332823503162bc41128144804b03ec411801f03aa08d46f181e703c20d9c1c8930b004a19949ae881883cf07548998bb7027e3474129815f176e100c0fc41e18b06009405741d581f64c2c01280b2829f0fac0a741c5839e075478b411f9cfe226471340fb81f64974287815f0aa2071457887f706d2047c596813f1942061c51181ef153227bc66f89e0823f100c08f94fd1942))))) (q (q (q (ReplayFast.packedGroup 6 0x437426e88c881b3006479f8163033a003427f80190b5637f401a80fb06064fbc0d580111dbe0404003814707e63ddc37e87050dfe146c02990970dba1b0c0f6852d25d6036c06c80f1022e093412c8fc3150e418208bc343021605a482c81d3022d040600c819d01f60c0c0d58edf02c637f427f81651eed03ee00c8dfd09fe08cc0d08f77020203ec76f41a1806a13fc00c85ab07e61bfc361939f1eed058e00c90531bfa006401a84ff0b56058c7bb419d89fe00640ce83151bf9067600c8f77023e02946fe81011dbd059600c810106064fbc18a800d005e1e0482c9061048a412c0a783eb28e6109a080c0330201058e18b8c28828f0064480412580223dc2044c5ab023e003402a8001024a051a02ac00725021bfc36187010f7e1bf43608505007601442b485651bf60d0c04482b909a214ec02a82e506fa3e420a3c00725021bfc36185050b563b740a2d39f1d59049600392810dfe1b0c3828505023e003401d85ab021e04940a2852f273e25ac26889a706860d5c1a780111ee63dac7b8847717be3dba0a2cdfb12e23dd2092c259049a047c00392810dfe1b0c282800d0b5604949cf8f79150e3d6a092c915150e417a08fc2bd045e16ac003811f06aa269c0f585390a7633441578fd2823f006482e8dfd062a047c1ec8f76823f08bc00c85ab000e522c48281e7042e0abc7bb911b0815042e9dd830c814313fc0a34045808a1e8a032c5390a760674817404f81423bfa015d47f1e0d005682982171e71001e00c8007002a001415e94071b3e389c285948b055e447408f8cf6802b001415e94071b3e389c28585b51c71001e10d80051c4e142c15e8d9f003239f473d94071c7216d414d8da2800b019473b80071cfe001430d8e7a800b006473e802b1c2a001c73f8e270dd61c143778b2700ca39dc1eb92cd01e63934002816100161c0c3e1877d0dfa42cc4958e751cb2133c32486551cf211dc73483b328d60f84214841d282212c41c140079c4e00ac70a8e7b009e00541048006802b389c01582531c29001e00c8e7d1cb200ac70a907d00ca39dc3c381f90dfa1c141df83d121661b548ee950d1cea39e46cf801506860d7418b86331ea639a4003889a809f00641818e271cf613fc0158e1520fa019473b8c871202094c0ee87050daa367c10081b102ca058c027402b80ca39dc72c8001009200641828e7d021614448c9802b0686393471389010a0a091c0ee87010f7e15aca9785391c7e39a416d80850bfa069431b859a821739fc0008e59003239f428080651cee389c480825503ba1c0c3e1893b028a39d2032c13f1cb2385408585111cf6367c71381251cce01549218e4d049a03cc03241259c4e396470a810b1b3e39ec288804b002a258c73a80f5248639341268065023f014c71c410b9c4e396473d811f024a042c59341259cf639fc09281a11cb1047e73f81251cb2047c0d0c21f1c2a06ac18c8d9f0382399a092c30303563854375907d0e0a1bbc12c81a11cea088411283eb024908961d992a51c99088618181ab1c2a1bac37e8e5920fa1c1437782590a12068473a81cf07ba39e423b92a31cd239f41588539024a0fac71c83b30a3647d4726421f9cfe08841e58e75043e006473e42219cfe13fc3768d9e843f396483e87870dfa13fc0e783dd1cf211dc73482b10a7238e428d880b0bc21e8a032ce5920fa1e1c38087bf0e0a1b540fc80650a22490c72680191cfa13fc83e8303024a477416980150686258c73a83c50b9239e41ae8e691202438429388d28413396428880f324863932100cd9f1cf61e1c879883a83f34a7c27f8e7a83ef0064a3941e3804250120f0c1b7037a27fa0e2c5f31bda0c2c6fd41b586064e6c0d582791b5d018676d905b1e76411c2848060833b0abc7c840d3842a195c069418b98720f7c68e417783c20ab4792414986860c5c0a48011033605b623b847082930d0ca9c8477059e411208bc35d206103fe76f904b048a416207ece271e7e0d5c79d40f982320c5448240e38d0212e206bc289118500de01b82c6818b1364169409988da18a40da402b809200aa037c00d0092031407f80fd22d2008413e405189f242c42d840018002006416481e8800306ac006813f00024dcc82981f700923cfc028903105b611dc26d8511209641841de85c50c3609540c581e280a34dcc79f905303ee01441dc8f9300de07e473e406f89fe4dcc9c4806f0dfa41848568309270a3f0a028c1f726e63cfc27f90530c92014473e8901007601bc830919306120d0c7e18577050a2b7c433904a80df13fc9c486ff0d8600ec6b883030ca2193430d8a9d02ee132a028c36b00f20a82000c00d035604fc0fb93730c92012406b81f90402144418482db120200047348e271c9a00d412388671cea1724469851b1c7100060fb84f901ae19240fc82010092144416d937312020c240e2830300023cd47d9819d0dfa1bfc361886720520acc2e48051070a14ba028c51b1ed5000606b803103ee13e40fc820123260d0c9b989010612202418180991e2e000403780db00a101be03785390ace0e3c3dd8297050a1c6485980f928223cdc214928c800300c40008f3280a33c5c037803123260d0c07192d50db242cc0289411085210bc9468f3681c73c5c329864f23260d0c2888649052e0a1407187510e3a03e49678f3681f3) (ReplayFast.packedGroup 6 0x190c35d9509084216fc5d18362803b0064001905d0b560c940c090e0800708bc01880d9003216ac0208003023e522c006801d035600041818054803b00c4001811f00320104a45800d01b216ac0178343003a36bc36d8ecf0022010c76c401d8006001c06c802f06ae0d0c2d5801901420104a458031023e4e2438087bf12a61bfc36186fd215a003401d80370b62014479781f5053e18bc0228df31bf211dc6fa82b301ea54a405f82cf06064e7c29784cb0a2a145c351801c808b036400180070062047c00c80a10082522c9c486fd215a00bc0288f2f053e07d401b83430dfe1b0c38087bf001a073c2d586db00b20c5c0368011024a54e4609851b043a11dc02282b3208901b61818003000e03641ab83430062047c00c80a10082522c9c486ff0d8600342d5819b02da02c202cc03100060064020948b01120362028c3430062000c08f800d00320104a4580d90b56374c36d8f8500223e34021c317011100de001800701b20d5c018811f00320284020948b27121bfc361800d0b56134429d852f1ba63e3c18186db029100be0188003000e047c00c80a10082522c9c486ff0d861c043df800d01b216ac4d390db0ad201642688dd30c9214bc36d83171f0a3e34008835d1f1e19542fe8f94800700bc001800d0062014411c87050e7608cc00c80a100ea16ac06c87010f7e1804020806d06a2010c1a1934b006e14ec16485b0806f00347c38f8f1ba63f4cab3803707923e2a036c2390e021efc036407580a2000c0068041006203642d582390e021efc03a806d001a0064119834306a208dca6e8eda80eb0144001800d0b5600c411c86ff0d86010400c80a1046601d41a18beb1a3a051203ac00d006208e438087bf01b216ac036d47f054a3f4a028c01900820ee2001c04100320ee411980190c86011c197802f25a601440019483164a01dc8eb829880a30c1445191ad26b9000e15e802f25a608cc19780470062036400c80a10b56000c32480010bee077c38087bf00a1016687082a51f0d014684d838b068643848164003a5a608cc197803101b216ac02883fb0005014602387d6800715a43e0870707e64a140018df31bf204146fa402f80f2010401880d90b5600bc03685f700b20034028820b03fa2564364405980da17dc00c803101b208cc2d5832f00b23acc7ca8f8f1f0e14e41a5829c80db00c406c8019014208cc2d5806d001a000419783b900ea14e40f940758b62159401a87c11bfe1c1c12a954280db00c402180d9003216ac0288059841614ec0f485b080a33e547c783510caa0a8a017c079008200c406c82330b5600bc34d8beb06860dac0068f030e6a1cdc36187bf054a01b4265402f808200641dc85f700f2010401880d9003202843218233194222c404a87050e7600bc00682c5068602bc9268282805f036401885f71942025437f86c30032028411985ab065e0dac01780ad015e1f14991852f00a201d40bd85130cae540480d805905f901e60208233060601e419789c306060af40d585f70062036400c80a10b56034c07881032066416c6ff865d06962252078c2590dd61c043df80fb0caa039c07884d50416158c1a58f8681f73e3c6fc83a3062e0d0c03b904e81e3096410284d501cd034e2fb803101b200642d58ee10d7e3b4c76d8539040901e601880d301b23f4c29d807881a730e412c80a51a3901e6018800d008603642d580d3187101060208019120e324c3368d830082324c00c89070cda08cc03c81a301e203ec26d82af006203642fb920b0e0a1cec07e80ad001a347461c8315222e434207ec34301fa003468e90d1187103f618190dc81f7010400c8079120e324c33684db0a6e0abc11981a301e200c406c8019014208cc2d585f7241628e437e87050dfe3dac7568dd10ec21cec36187e30a5e003426980ad06d60d0c7b9829d1a363de49678f6e81e3360c650404180620364003821701120abc02040db838a404a020c031023e0c0c0d585ab0032028406c8007042e4e2438087bf12a61c1436e800d00763b4c6f980410db6403c008834304a6059c0854041916a40aa018c041000e370c01880d9003216ac48080f12a76036a078c041000e03c474d8167003224046e1803101b202842d5800d01f623dc18b8f3900220d0c1af838f1e0e312479a40fb8082001c00c8dc30062051a078c01900822404117800701b216ac07d83432a7629dc07e8aaf232606ac8ca8f410606137407887b30f7e097c29d8f070c0623ea078c019014203c207dc0190082240406c80a10b5604040d58001060603ec2b441018032010448080071b8600c406c85ab01b70c5448484d11125010602080a51d3501066e1810f0202045c006804101b600640a3c0a10b5630a477f411786d64b4c03b81d68203036c79d8101001a0f6c020801901420b1c39a86c301e316ac07841019e76040400c8511022e173c0cc9516822f3cec06c8233065e3cd41a5853901b6006405085ab1e6e045c3d38562822f1eec3de87610d8621d468d410181b6036400c80a1046616ac7a08117001a0cbc0808f34822f3d04087804119420f0a080c6550a720d2c2b180fb8f7a1b0c078d39f1dfd036e06c80190142190c11985ab060623dc6e19133062a0c5c19781ab1e723cd474d801113861e0429c83431e763d0432a85630f761d8426b8f3707d6)) (q (ReplayFast.packedGroup 6 0x108406040d381ee034c56d859109e202ec06d40d3811a08bc5ce8b9f01a62e04295842117022e7c3fc841520a1034e04680e90d722e841178b9d09e216245c980bd0b1e039c06980f681d30234210950481cf030c04640db9742034e9038a808183541c046c003173e1fe45cd84f1173a1ac40df896709761e643f08b5904e2009a029c08b1501009e01389e5011a034c0018b0700a62c140748b0b017a163c073405380a62bfc20981ee80a702340698003160e009c4f28aff00a62c1423480bd0182036a029c05315fe03a458585fd2202109482a40e9a34a014a073d20714a5038e1b5800681b71ac491e40c18116294a046cafd00a607bc04680c1160a104c57f40c18b122c042048afe811b014c04681ee812f55349fe868302a902360468723012e009c4f28003160e036c0d940978606000c583915b0b12109435c8b010032414c6fb8ae1161609842ae815f1e710236069802713ca06dc0018b070d561e843f493fd160a456c2c484250d722c0400c90531ab22c2c30592590c4a192c2d6813c80a707bc57c805300062c1c295808d15f6475c5858aff0bfa440482f408d8686009c04689e480a7000c58380531609009e0618026811b2be457d80d3011a2bfc15f8004804f025c0518097160a034c22780270006122c5838b0315fe07bc8a284130f3203543b880c115c1009e073844f010e002457c80210386025c58281090032034c58591e50f2e1e6c3a986e314a647a49308ad115fa000c0138b0702b22bec1ad80e3057a17741d48cbc81cf048404bcb0500122be408480d30806108c0f78b0115fe1ab430584bb0f321e543cd87e10efe1b8c09c942b24b22c2c2ee809701ce03a42288b02812f021c8cd809681d300840e180e71d62516a073c48b03c503060608b0081b7058416e89e502122c140698a530116039c57e82eb1602036c0f740e7878e4aa206dc40d0c160fa40ca8082819f000c33940c58512282204bc019012d00ee0de803a816b0064408409980320c02049c021112d01f600c9114803f006400f40518606014203cc2270c3101ae12c80e680ab070c067809880a7042408e400980120c0c0e1802100a62edc8ac951d01b6031440e4053801200840ae80fd116d0026035800900a6030c03c805500420f9202ac4030032015400680f9192101e600c834300aa3ebc0068315221d0156181950d00220152035c00900a60064010830300fa016a004c30300a6000c20180c3003200840b0806b00f2002403ec9c30f0219d2004c161001a347489980090e7a210c1ed8951092623c203cc019068601dc2fb800d1a3a44cc77c82bf253901ae06181ef0032008450983e5030e113c53288bd11e201f42958fae80a70c0c00180530bfa100c00c8021194207bc0f4809280ab06d40e4825911ed014e010805319c6070c75888a50bfa113c20183030006030c6a281ef012607bc00c88bd0a563ea2029c30300a60084001849d00aa030c227817510f2052440188150fe204b40358b9128fa0a54118406b976e058c06d4055816a338c43d8087089e200c91e807901420154035852b082e4602029c0030186070c010802908ba054475880e90306021c029837502a2000c06180190386201c0a488150fe204b46058bb727de058e02382aa80a702c41458052829303f443c4107a2ae041a002c00523a20032093ca170116022207ac1bb036e015a041c0830f8d019607a891700ca049a049cb1916a2036429a8b0a80eb024c07b8aab011601d20a3d11d261a2002032c1bd00c905168d8892c819705f412780ca826f0fc45db4031848e3ada00fc01f0061002e00f800a81330c1404c4093803e024a09ac01f0581049e00f81ae824b007c09a411f803e073208dc01f0371018e00f8062822f007c08d410f803e513a086c01f1a01042e00f8d028213007c47e4105803e2232081c01f18c5040600f888a81fb0c1462e40fb860a1ad207ac01f024d03c600f934a81df007c4ca40dd803e263206cc01f1335034e00f898e817f007c4c840b1803e265a057c01f12f902b600f897e8153007c4d840a1803e267a04ac01f136d022600f89b280f3007c4d54075803e26f2038c01f132501b600f896e80d7007c4ce4065803e25e202cc01f12e5015600f89ac80a7007c4e4405186c6137c23840458abe1fe2021c55d006d0106188947e806f000c01b403b837e07840618b8a806f00dc50c803b08062e3406180c717d100ee01b8a1901862fa401081c3005a2e3488280dd0e5a2f343ce803b17e2124c316403b803e26d40618be9037e00b41d28bee806f2c5c14980aa806349140e6867480574c24015402f842a084c731401d8aa60bc2005c00b00d6437c054400380060074012c01920ba085479e401d845e0064001905d1e7a14146b485ab006237ec7ba803500a64c9437e87010f7e007481782af1f2214ec1528037005e200c435820d149a01c40df80bb23ca48fc0128795042254a40b8800101de3b7201bc01900064174119835706a239ec197800c805f00bc3248031800600642d5822f20ba3cf46fd803500ca16c2017c003003216ac117905d1e7a415c2828dfb006a4c9438087bf003a40bc1578f910a760a942d883430032000c82e8f3d1bf63dd499287050daa08cc3f7803128e600ba018ca8902122b1c536810d0bce04da017c3030032) (ReplayFast.packedGroup 6 0xa344f6828f169a002c1c8401d843202dc01386b3019e00742af8b210162038c15380bd16560e445a980c9000d007600d801d016e15745a6855f1642006404380630926002c1bc401d816202dc013801d0b5e157c2ac801b060618d415380b9005333dc006401d804e07bc00d80b701620dfca47806880372c54013800901ad004e4538ee91122326c55f40118d7e083c1ed8676800b475ca8386b923aa120c8ad8029030a007400991b10056006c15e950d059e00440c780051e6e40446fa81050406075200dc6b922b646c400c8013003a06148ea8029090624b400d8023223900ae15f80510022003200ec1452362045c003401b9002447425f801b028e1bec2758c4e80371b4c46c800c802746c449681cb0d72131c24191b1030a456c014801b059e00440c794a90025006e3fc801b003a0384586854b179d00760c5800c803703dc5b680131a3a059c00340138ff203845e48bc707323b5a005c00b004600aa005c01701a60264005848b06720cec27184db0026006c16d94488017005c06980992252484400e80f12256432c005402b803a005c069802b00f606b407881ff05c500ae00e81ad002e00643248303068600ac006947f1e7e3c1c0a58dc28057006400b83b8803b0c0c00b80d3003a00ac01982cd07f62664366834100362432019d19322525462015c01902c2200477c800d000e522c015401d819e086c00b8303003a0af400c922100de211406d401d803220040068129291651fa00bd2f5003e1692005c1ad291e49142d280b523620064005844f1a8a0ee4506400b803219d2000c001027e17da001c36f1e7d000603b836106d64b4409f8003000237f46fc8daf074e37ca000c003027e00043c08303008e012c03b836106d64b4454385e90016482c38286d521e2405476783a7201d002e005905c800704fc0008077008e012c7988dc306d63cec74d8781060605ac54385e91e2e03cc0194001857a01dc1b0834325a2000c81990610a72005c0008f411bfe00d40cb401780063b84968906100ee0dac82d836120660e9c7a04003814a01dc1b592d1002e000c79d821520b1000e00b92d100063a6c10a8ede8007005c03b83610686011c968801d07620964030800325a2417403b83611bfa01f4005c1c12031000e1ee8003007e096437587050dde002c3c786fd2166082c32a806b0aae170403a816102fe040c0d48f8680eb09745d3847e80c3091403a83a72095007603b90af06d64b4412b86750485005e03b836b002e42bc74d8f3b0caa0f741b592d10cea2ada00bc07706c20d0c1b592d10806073c1d88061002e01e49798d61205a3b6c82b81dd056214e401f86fd25ba23ac2d6807d202a22cc28c801c80fb053c1c880ce80f3195403e80791da501f632a803f00d61354475401787623b7c818905920ba0f7412c879f0dfa1c0c85987c303d2000c6b884cf0bea1c9c355861709aa170c7e1801728d6163c0ed406180ee0dac96880ff00ee0dac96883b106c20d0c05580610caa01d403cc539117623aa03aced3048a40a2030c1cf25e601848238d61205a3b6c0ee86ab0566171429c803f0dfa1c4c3d188eb0a4a18240b740338066044c36890f080e7011c08781c301f5010e021805e80c7373c0584045808a000a02fc05f17da030c4aa405f97e6064404a8bf31f3a1e843979105172100b647c8f76804700b44cc82c306ca0d74243834300e619ac02f802300f20aa403e82ff07e201d403189011265021620980a880fb199c330802d090e266402f802300fa0d941ae834300e619ac068842707de2edc031407d8682006c40c407987124cbc9d34023819e199c016848700be0d7424983650cc219ac1918023010a2d9c03c4023933201f414080230b4e01e6350807880fb455c5aa4023868210fc01182cb26c617a202fc02d06ba378c2498365090e19ac18e805f291613a45258a5480c7214c51d402d8cce00b403e892d00c501d609b844480c700b44cc866700fa01cc330866b089e1774049833d01ce0aa43508605031214440748901000e03e405584e9022e01d4031852b01ea43da07cc00703ca0bac43840e99bc6001c18e81e481cf0adc06740e181ee1fe40888b0c8127008c6c782cb26c6001c2f48124805b266493a911100e6024c24b4003800600b2055c0030155037e001830681b7000c08640d38006042a062c0031281030600180c48177000c4f740b780062d22039c6670906123405b899900e502de85d819f00060b4408594ab0219026e1238fc480bf08a49b2405d826a23fa029c02f1c4500a6014813f0dd100a609f80c32a0e2552007c08d005246c407b80c1172e2e7c30584f10ff246942048b811502022c007822f03ee2b6c5c980bb05be23d2007c4f1173e023401487f9173a03045cb91a5170223cc47791b101ee14f4540808b09de14ac204860b0fce1f94372809b0f96037c070839d07361c7c2d9805d00be02dc007858b0b1a156437c402981822e5c5cf860b011a13c4014822f03ee2b6c5c980bb01ce03dc0698b81081e0b7c8e380530ee5034e0148359011900a604684b101a600a407b40d3973a2e840698b8109522e7c0608b970a56164c3f287cb16962a02069cb9f01822e5c3fc84090032058404684f1084a2a04496815901163a22060c08d096200a40608b9d073e0232060c0d3011a))) (q (q (ReplayFast.packedGroup 6 0x91c7d1400b8022000c01389e3005e002c18a802b07b1000600d80a5000200440018ebb13c600740178317006a00b200dc01b003200440018023001600a49988119006500a600d8023001602741818019006a00c401980cf120a00a43d540338092027401085fd241e0b2c0028131126900c600c80110006214c01883d9093100c600182471eb9002e00880031d76278c00e8317005e0f6400580ce805f000c12983808057001c00b4023802204fc00188b8803b000c12982471b55006e008800304aa026a001c003150e00fa009c13f1941000e067821b0032004c0018303000e006c2e8908f28b24f240ae81030066241200dc0110032006c0528ab8803700ac48281190f562eac00e4013a1fa004400c8ef9019e010c00d908f28b2230406581df0e0a1cec2fe8005023e29bc2748103044604443f886cf0636011c1448db500460c0c54687a500264e5c017401b8022006400d813f014a019ca4b81f104aa18fc0184043802200fc2e8908f008632bc0e5804706061b24129802e808f17449e4815d023600ec0554043807e230495f80cf0fe2088c08385fc807f004400c80cf157248dc301802109d6176492087f504ce08ac15a8298807724cc072403183d640048058deb040e3d92017ceab1d920f646d6402d819e00a610d8678804f094c018401d83a20464485885310ca241430d801c804b2a245638a6d0a662ac200fc0ad00ae31c43ec401b8022351487e801a802f000c067400f9a2a055a006c00d002217a45438ca0801b0c0c03f4007801e0a0c003800c801f033c0a08139001a201c11180190771003600882930022003414393d9141500360088423084a019400f82871b6a0a4c72b8a048017086c0194007800e003406740078052009c007800b000e023c0488016801700a4013800f0042002c067821b0606006400085f7223200b433c802480530a1c00840278032002c249837100020dda00bc087019e000c181821b003224140e393c5009d000e0068017165a005c00c89050006005c18b81c6802f00340018bb70006002409a8026801b000c01f891f007e0064000948a8007003410d80191eee41746fe80030cf1003610c80470086001401b855f005e005c006844f0926200c0ec401791c2001c13f80d5125900360238043000a00bc01480370d56006400b8007001a0dc415e81ab009600ec1bf872b17a6139c40180730826027c0ad888e8097012c014400d8086001400b804700520034025c089010a031a006c043000a00a401b86ab00760dfc395872d17a61b940064017808e010c5a98391002e012c1468058809700dc0218005002e0194a40872d0dca0764006c55f09ce1f1c31a8007017206b440f800c808f010c00280370abe02345c5804716a60e448ce8017171227fc0808457000e0d940fd4047800a2e2c4ab8052805f00a401b80190806011c02880a10076025c017905c808f012c2018029006e1aac02380430abe00144708053018e2f4c04480bd00760dfc170872b0926049a029c005006e00640508b83171605e405e83250106021c21a8100805f00bc5c54051805200dc03480c7051a0dfc04480c300b1012e01f8b52808f086c00c80031bfa19e47bb403f844600a43f88139028204fc0408011122a00fc004852b018100fe4a6827b050e201c5b440338032046470786790f560cc2017c005008500ae00c802f00a60864795402996ee002400f8010804f0064323813329160c5418b800d000223fa00fc2890526282a00ec0cf0436146c298401b957228f200ac11f2489004600880050319004600a801114b50056013801b003a005400880af228a1e84397837e803b006c2288467003a00442748a6714be00cc0b9401d83de006c2098c71004d00560558011804e004400a828d01750056008801b002a002401b4015804e00e406280c6802307bc01f801b00220054201821905d2004400d8015080600fc10c80830172011c2af855919ee00fc10c8015000e00040064015803a004402381ef007e157c2ac801b0032007c00a82e9010602e4429805d0051007e00d81ef08261f7400ec01b0022011c015803f0abe00745868033163e012c201842316d62c7400f8044809700fc2af801d0056011c5868033163e004400d80a302ba113c0979145008a2c74232801f95ae2b9200ec0470056124c00f80eb0056124c08a814d00420f940539173019e006400580a30b8e0152008c02b007e157c00c8071003a01b404c8493003e008405183e5000203bc4cc837b0021011e0f7801b008e012c03681bb0239012e01f855f008e01c40158493003e037413a8026808f006c19581ee805700fc14c802b0012037a015c02b01b200fca1d801b037e1ac459d8047228a1e6c8fd86e315b2012c9128b2e80972d84925919d16820b745a384050732064a023c299089e012a01fc03f089e011c14c804b822a054c22d4047809600fc22780470806028c00d81ef0826006490680ef0b3627a48f1808b08b1012e00d80c7004d011e01f844f00360064023867503de177402580bf037e01447ce93bf0f321a0c3f0862080a307bc00d841311c5012e0f7852b082e188c2d940478056006c06c805f03de14ac20b8b64807f006c40180268067002c85c402b851e009a00ec28d004d006e530801b016e02c400e8027019e06f43e8858f1656) (ReplayFast.packedGroup 3 0x13a4012801f09ce03b2007c0110026000a005c001019a3d5a001c323000601240918003002204ec00588cb034e45a413e400b8bfa092a001c32322b2000c288800f04fa490c8b4400383ae000600880010016000c052801c80070044001801b014a245200dc0110036029401a8011005a00ba00dc003062a006c09f80268017000400c80110006002c08c801d048e04fc6eb804d1bb601046ee400b80320044001800b027e008c1238e511f4a3f347e8831303d5008e005813f19fe0064008801b004600b43d54023801604fc008801b0062006400183d9004636ec1238a2a8047004400182471eb1006e0018315062e)) (q (ReplayFast.packedGroup 2 0x2ca001c065000200dc00b803a80030004008813f0006004c2fe811f0bd1000600180070042004406181c3007245640a1803d236a045407e80cf089e003c18f895b000226642fe801524d90006000817700160114095400f9a66433c6578d44800f0484001c003000e00442018423084a019400785dd0156) (q (ReplayFast.packedGroup 1 0x2400080050806005c4a340058186070c010801724f221344a34003800a04fc001800d176d00160008011000e016c001c003000200144aa4007801a) (ReplayFast.packedGroup 0 0xc80030186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29488 : (runProg 6 (evenMask 217) (s29488,get4 s29488 0) p29488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h76 h84 h86 h88 h92 h104 h106 h116
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u94 := (R u30 Z1500 30)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7762,(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R Z5139 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,(R (R Z5800 u106 106) u124 124),Z2241,Z2241⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6869 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4304 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1508 30),(R (R Z5364 u86 86) u96 96),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2376,Z6052,Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z7022,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4534 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R (R Z5536 u90 90) u96 96),Z1817,Z1817⟩,⟨(R u49 Z2546 49),Z6344,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R (R Z7186 u82 82) u83 83),Z3491,Z3491⟩⟩,⟨⟨Z719,(R Z4789 u86 86),Z719,Z719⟩,⟨Z1993,(R Z5708 u96 96),Z1993,Z1993⟩,⟨(R Z2802 u86 86),Z6660,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3735,(R (R Z7446 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4016,(R Z7788 u116 116),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),Z5159,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u76 Z2275 76),(R Z5839 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3094 u28 28),(R Z6904 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z284,Z4360,Z284,Z284⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5383 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7049 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4580,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5555 u90 90),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6539,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z745 79),(R Z4850 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,(R Z5724 u96 96),Z2104,Z2104⟩,⟨(R u127 Z2847 127),(R Z6726 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7591,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u96 96),(R Z7816 u116 116),(R u1 Z44 1)⟩,⟨(R (R Z1283 u90 90) u91 91),Z5179,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨Z2339,Z5870,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6940,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4440 u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1733,(R Z5409 u86 86),Z1733,Z1733⟩,⟨(R Z2501 u104 104),(R Z6194 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,(R (R Z7130 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4644 u124 124),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1923,(R Z5576 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z768 15),Z4879,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2141,(R Z5751 u96 96),Z2141,Z2141⟩,⟨Z2912,(R (R Z6756 u68 68) u82 82),Z2912,Z2912⟩,⟨Z3817,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4259 u86 86) u90 90),(R (R Z7832 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1366 u28 28),(R (R Z5336 u86 86) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2357,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2357,Z2357⟩,⟨Z3209,(R Z6998 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4500,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1786,(R (R (R Z5510 u90 90) u91 91) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2529 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R Z7157 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4712,Z671,Z671⟩,⟨Z1957,(R (R (R Z5606 u91 91) u96 96) u124 124),Z1957,Z1957⟩,⟨Z2773,(R (R Z6637 u40 40) u104 104),Z2773,Z2773⟩,⟨Z3697,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3697,Z3697⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5102 u90 90) u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2189,(R Z5777 u124 124),Z2189,Z2189⟩,⟨Z2968,(R Z6817 u68 68),Z2968,Z2968⟩,⟨Z3860,Z7744,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R Z7766 u116 116),(R u1 Z9 1)⟩,⟨Z1082,(R Z5145 u96 96),Z1082,Z1082⟩,⟨Z2245,Z5807,Z2245,Z2245⟩,⟨(R u63 Z3023 63),(R Z6877 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z251,(R Z4312 u86 86),Z251,Z251⟩,⟨(R u30 Z1512 30),(R (R Z5369 u86 86) u96 96),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2383,(R (R Z6074 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3248 127),Z7029,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4542 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1822,(R (R (R Z5540 u90 90) u96 96) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2550 49),Z6411,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7196 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z723 u94 94),(R Z4796 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2015,(R Z5712 u96 96),Z2015,Z2015⟩,⟨Z2806,Z6688,Z2806,Z2806⟩,⟨Z3742,Z7467,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,(R (R Z7797 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1171,(R Z5163 u124 124),Z1171,Z1171⟩,⟨Z2295,(R Z5844 u106 106),Z2295,Z2295⟩,⟨Z3124,(R Z6911 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4378 u90 90) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5387 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6138,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7055 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4596 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1892,(R (R Z5559 u90 90) u106 106),Z1892,Z1892⟩,⟨Z2658,(R (R Z6543 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3616,(R (R Z7254 u82 82) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),(R Z4855 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,(R (R Z5732 u96 96) u106 106),Z2109,Z2109⟩,⟨Z2855,(R (R Z6731 u68 68) u82 82),Z2855,Z2855⟩,⟨Z3771,Z7596,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z70 65)⟩,⟨(R u30 Z1294 30),(R Z5192 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2344,(R Z5956 u68 68),Z2344,Z2344⟩,⟨Z3177,Z6961,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R Z4456 u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1737,(R Z5414 u86 86),Z1737,Z1737⟩,⟨(R Z2505 u104 104),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3326,(R Z7134 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z4660 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1931,(R Z5581 u90 90),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6614,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7283 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4900,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2145,Z5756,Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3828,(R Z7620 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4270 u86 86) u96 96),Z7838,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1494 u94 94),(R (R (R Z5341 u86 86) u91 91) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2361,(R (R Z6018 u68 68) u116 116),Z2361,Z2361⟩,⟨Z3217,(R (R Z7009 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u88 Z393 88),Z4510,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1791,(R (R Z5521 u90 90) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2533 113),Z6298,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩,⟨⟨Z689,Z4728,Z689,Z689⟩,⟨Z1967,(R Z5653 u96 96),Z1967,Z1967⟩,⟨Z2777,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2777,Z2777⟩,⟨Z3704,(R Z7369 u83 83),Z3704,Z3704⟩⟩,⟨⟨Z937,(R (R Z5108 u90 90) u106 106),Z937,Z937⟩,⟨Z2214,Z5783,Z2214,Z2214⟩,⟨Z2979,(R Z6843 u68 68),Z2979,Z2979⟩,⟨Z3864,(R (R Z7749 u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u86 86),(R (R Z7776 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1086,Z5149,Z1086,Z1086⟩,⟨Z2253,(R Z5817 u106 106),Z2253,Z2253⟩,⟨(R u127 Z3056 127),Z6891,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z266,(R Z4328 u96 96),Z266,Z266⟩,⟨(R u30 Z1516 30),(R Z5373 u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2390,Z6084,Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z7034 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z478,(R Z4552 u96 96),Z478,Z478⟩,⟨Z1832,(R (R Z5544 u90 90) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2575 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7201 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),(R Z4816 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2027 u104 104),(R Z5716 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6713 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3749,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R (R Z7801 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u88 Z1218 88),Z5167,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2316,(R Z5849 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3137 63),(R Z6915 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4396 u90 90) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5399 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z7067 u83 83),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4612,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,(R (R Z5566 u90 90) u106 106),Z1897,Z1897⟩,⟨(R Z2671 u20 20),Z6552,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3620,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R Z4861 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2131 u106 106),(R (R (R Z5736 u96 96) u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u40 40),(R Z6742 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3794,Z7604,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4174,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z1298,(R (R Z5328 u86 86) u90 90),Z1298,Z1298⟩,⟨Z2349,(R (R Z5968 u68 68) u83 83),Z2349,Z2349⟩,⟨(R u30 Z3190 30),(R Z6968 u116 116),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4472 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1757,(R (R Z5420 u90 90) u96 96),Z1757,Z1757⟩,⟨(R u49 Z2514 49),(R Z6212 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7142 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),Z4680,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1941,(R Z5585 u90 90),Z1941,Z1941⟩,⟨Z2753,Z6628,Z2753,Z2753⟩,⟨Z3670,(R Z7289 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5077 u86 86) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2149,Z5760,Z2149,Z2149⟩,⟨(R u113 Z2947 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3832,(R Z7630 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4276 u86 86),Z7845,(R u1 Z211 1)⟩,⟨Z1499,(R Z5353 u86 86),Z1499,Z1499⟩,⟨Z2365,(R Z6028 u68 68),Z2365,Z2365⟩,⟨(R Z3226 u94 94),Z7014,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4518 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1800,(R Z5528 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2537 113),Z6318,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7166,Z3420,Z3420⟩⟩,⟨⟨Z702,(R Z4757 u96 96),Z702,Z702⟩,⟨(R Z1971 u104 104),(R Z5658 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,(R (R Z6645 u40 40) u104 104),Z2782,Z2782⟩,⟨Z3719,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z1025,(R (R Z5113 u90 90) u124 124),Z1025,Z1025⟩,⟨Z2223,Z5787,Z2223,Z2223⟩,⟨Z2988,(R Z6851 u68 68),Z2988,Z2988⟩,⟨Z3874,(R (R Z7753 u40 40) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R (R Z7780 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u30 Z1096 30),Z5154,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2263,Z5828,Z2263,Z2263⟩,⟨Z3082,Z6897,Z3082,Z3082⟩⟩,⟨⟨Z272,(R Z4344 u106 106),Z272,Z272⟩,⟨(R u30 Z1520 30),(R Z5378 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2397 u106 106),Z6094,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),(R Z7043 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4564 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1846,(R Z5550 u90 90),Z1846,Z1846⟩,⟨(R u49 Z2597 49),Z6434,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R Z7221 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4824 u90 90) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2084,(R Z5720 u96 96),Z2084,Z2084⟩,⟨(R u127 Z2834 127),(R Z6721 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3760,Z7481,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4136 u90 90),Z7811,(R u1 Z40 1)⟩,⟨Z1248,(R Z5174 u106 106),Z1248,Z1248⟩,⟨Z2327,(R Z5858 u124 124),Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4424 u91 91),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2478 u40 40),Z6168,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4628,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1918,(R (R (R Z5570 u90 90) u106 106) u124 124),Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R Z4869 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2137,(R Z5742 u96 96),Z2137,Z2137⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6749 u68 68) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3800,Z7611,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4186,(R (R Z7828 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1308,(R (R Z5332 u86 86) u90 90),Z1308,Z1308⟩,⟨Z2353,(R Z5992 u68 68),Z2353,Z2353⟩,⟨(R u30 Z3196 30),(R (R Z6994 u40 40) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z354,Z4484,Z354,Z354⟩,⟨(R Z1762 u106 106),(R Z5430 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),(R Z6228 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R (R Z7153 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1948 u40 40),(R (R Z5599 u91 91) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2766,(R (R Z6633 u40 40) u104 104),Z2766,Z2766⟩,⟨Z3683,(R Z7322 u83 83),Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2153,(R Z5770 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3848,Z7736,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4288 u86 86) u106 106),(R Z7852 u116 116),(R u65 Z226 65)⟩,⟨(R u30 Z1504 30),(R Z5360 u86 86),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2369,(R Z6036 u82 82),Z2369,Z2369⟩,⟨(R u63 Z3233 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4524 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1812,(R (R Z5532 u90 90) u96 96),Z1812,Z1812⟩,⟨(R u49 Z2542 49),Z6326,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,Z7172,Z3464,Z3464⟩⟩,⟨⟨Z710,Z4764,Z710,Z710⟩,⟨Z1975,(R Z5662 u96 96),Z1975,Z1975⟩,⟨Z2793,(R (R Z6651 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3726,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3726,Z3726⟩⟩,⟨⟨Z1063,(R Z5127 u96 96),Z1063,Z1063⟩,⟨Z2236,(R Z5796 u106 106),Z2236,Z2236⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R (R Z6865 u40 40) u68 68) u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3881,Z7757,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7763 u116 116),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R (R Z5141 u96 96) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2242,(R Z5801 u106 106),Z2242,Z2242⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z6871 u68 68) u116 116),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4306 u86 86) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1509 30),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2377,Z6062,Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z7023,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4536 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,(R (R Z5537 u90 90) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2547 49),Z6346,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R (R Z7187 u82 82) u83 83),Z3493,Z3493⟩⟩,⟨⟨(R Z720 u94 94),(R Z4790 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1999 u40 40),(R Z5709 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2803 u86 86),(R Z6662 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3737,Z7451,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4020,(R Z7791 u116 116),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),Z5160,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u76 Z2277 76),(R (R Z5841 u106 106) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3095 u28 28),(R Z6907 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z286,(R Z4364 u124 124),Z286,Z286⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5384 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4584 u124 124),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5556 u90 90),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6540,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3579,(R Z7251 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z746 79),(R Z4851 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,(R (R Z5725 u96 96) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2849 127),(R Z6727 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z7592,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u96 96),Z7817,(R u1 Z45 1)⟩,⟨(R (R Z1285 u90 90) u91 91),Z5183,(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨Z2341,(R Z5871 u124 124),Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6942,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4444 u91 91) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1734,(R Z5411 u86 86),Z1734,Z1734⟩,⟨(R Z2502 u104 104),(R Z6196 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4648,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1924,(R Z5577 u90 90),Z1924,Z1924⟩,⟨(R u113 Z2732 113),Z6606,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3645,(R Z7279 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4884 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2142,(R (R Z5752 u96 96) u124 124),Z2142,Z2142⟩,⟨(R u49 Z2917 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3823,(R (R Z7616 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4264 u86 86) u91 91),(R Z7834 u116 116),(R Z164 u20 20)⟩,⟨Z1447,(R (R Z5337 u86 86) u90 90),Z1447,Z1447⟩,⟨Z2358,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2358,Z2358⟩,⟨Z3211,Z6999,Z3211,Z3211⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4502,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1787,(R (R Z5511 u90 90) u91 91),Z1787,Z1787⟩,⟨(R u113 Z2530 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩,⟨⟨(R u30 Z677 30),(R Z4716 u124 124),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1958,(R (R Z5607 u91 91) u96 96),Z1958,Z1958⟩,⟨Z2774,(R (R Z6638 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3699,(R Z7356 u83 83),Z3699,Z3699⟩⟩,⟨⟨Z889,(R Z5103 u90 90),Z889,Z889⟩,⟨Z2210,Z5778,Z2210,Z2210⟩,⟨Z2976,(R Z6839 u68 68),Z2976,Z2976⟩,⟨Z3861,Z7746,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3954,(R Z7767 u116 116),(R u1 Z12 1)⟩,⟨Z1083,(R (R Z5146 u96 96) u124 124),Z1083,Z1083⟩,⟨Z2247,Z5811,Z2247,Z2247⟩,⟨(R u63 Z3024 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z261,(R Z4314 u90 90),Z261,Z261⟩,⟨(R u30 Z1513 30),(R (R Z5370 u86 86) u96 96),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2384,(R (R Z6075 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7030,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4544 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1826,(R (R Z5541 u90 90) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2551 49),Z6412,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z7197 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4797 u86 86) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2016,(R Z5713 u96 96),Z2016,Z2016⟩,⟨(R u63 Z2808 63),Z6694,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3745,(R (R Z7468 u40 40) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4036,(R (R Z7798 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1181 u83 83),Z5164,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2300,(R (R Z5845 u106 106) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z6912 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z295,(R Z4384 u90 90),Z295,Z295⟩,⟨Z1659,(R (R Z5388 u86 86) u124 124),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6142 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7058 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4600,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1893,(R Z5562 u90 90),Z1893,Z1893⟩,⟨Z2664,(R (R Z6544 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3617,(R Z7255 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),(R Z4856 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2122,(R (R Z5733 u96 96) u106 106),Z2122,Z2122⟩,⟨Z2859,(R Z6735 u68 68),Z2859,Z2859⟩,⟨Z3773,Z7597,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4164 u106 106),(R (R Z7821 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R u30 Z1295 30),(R (R Z5313 u86 86) u90 90),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2345,(R Z5958 u68 68),Z2345,Z2345⟩,⟨Z3182,Z6963,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z340 79),(R Z4460 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1750,(R (R Z5415 u86 86) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2509 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3335,Z7135,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z634 15),(R Z4664 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1932,(R (R Z5582 u90 90) u124 124),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R Z6618 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7285 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5074 u86 86) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2146,Z5757,Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3829,Z7623,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4271 u86 86) u96 96),Z7839,Z194⟩,⟨(R Z1495 u94 94),(R (R Z5342 u86 86) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2362,(R (R Z6019 u68 68) u116 116),Z2362,Z2362⟩,⟨Z3220,Z7010,Z3220,Z3220⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4512,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1796,(R Z5522 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7162,Z3413,Z3413⟩⟩,⟨⟨(R u30 Z690 30),(R Z4732 u124 124),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1968,(R Z5655 u96 96),Z1968,Z1968⟩,⟨Z2778,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2778,Z2778⟩,⟨Z3706,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R Z940 u20 20),(R Z5110 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2217,(R Z5784 u124 124),Z2217,Z2217⟩,⟨Z2981,(R Z6847 u68 68),Z2981,Z2981⟩,⟨Z3866,(R (R Z7750 u40 40) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R (R Z7777 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u30 Z1093 30),(R Z5150 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2254,(R Z5818 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3061 127),Z6893,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z267,Z4332,Z267,Z267⟩,⟨(R u30 Z1517 30),(R (R Z5375 u86 86) u106 106),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2394,Z6088,Z2394,Z2394⟩,⟨(R u127 Z3253 127),(R Z7035 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4556,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1833,(R Z5545 u90 90),Z1833,Z1833⟩,⟨Z2594,(R (R Z6423 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3536,(R Z7217 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z4817 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2028 u104 104),(R Z5717 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z6714 u68 68) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3756,(R (R Z7472 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4126 u86 86),(R (R Z7802 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5168,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2318,(R (R Z5852 u106 106) u124 124),Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z6916 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4404 u90 90),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5400 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2475 u40 40),Z6154,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4616 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1899,(R (R Z5567 u90 90) u106 106),Z1899,Z1899⟩,⟨(R Z2672 u20 20),(R Z6558 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3632,(R Z7263 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),Z4864,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2133 u106 106),(R (R Z5737 u96 96) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6743 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3795,(R (R Z7605 u40 40) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R (R Z7825 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u30 Z1305 30),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2350,(R Z5970 u68 68),Z2350,Z2350⟩,⟨(R u30 Z3192 30),Z6969,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u79 Z346 79),Z4476,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1759 u106 106),(R (R Z5424 u90 90) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2515 49),(R Z6216 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R (R Z7145 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1942,(R (R Z5586 u90 90) u124 124),Z1942,Z1942⟩,⟨Z2755,(R (R Z6630 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3672,(R (R Z7290 u82 82) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5078 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2150,Z5764,Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3842,(R Z7631 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4278 u86 86),(R Z7847 u116 116),(R u1 Z213 1)⟩,⟨(R u30 Z1501 30),(R (R Z5356 u86 86) u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2366,Z6030,Z2366,Z2366⟩,⟨(R Z3227 u94 94),Z7015,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4519 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1808,(R Z5529 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7167 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z704,Z4758,Z704,Z704⟩,⟨(R Z1972 u104 104),(R Z5659 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R (R Z6647 u40 40) u104 104),Z2787,Z2787⟩,⟨Z3721,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3721,Z3721⟩⟩,⟨⟨Z1045,(R Z5114 u90 90),Z1045,Z1045⟩,⟨Z2224,(R Z5788 u124 124),Z2224,Z2224⟩,⟨Z2989,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2989,Z2989⟩,⟨Z3875,Z7754,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u96 96),(R (R Z7781 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1129,Z5156,Z1129,Z1129⟩,⟨(R Z2264 u12 12),Z5829,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3085,Z6899,Z3085,Z3085⟩⟩,⟨⟨Z275,Z4348,Z275,Z275⟩,⟨(R u30 Z1525 30),(R Z5379 u86 86),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2398,Z6096,Z2398,Z2398⟩,⟨(R u127 Z3257 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,Z4568,Z484,Z484⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5552 u90 90) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2598 49),Z6436,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3557,(R Z7222 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z742 79),(R Z4825 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2086,(R Z5721 u96 96),Z2086,Z2086⟩,⟨(R u127 Z2837 127),(R Z6722 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3761,Z7484,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4140 u91 91),Z7813,(R u1 Z41 1)⟩,⟨Z1259,(R (R Z5176 u106 106) u124 124),Z1259,Z1259⟩,⟨Z2328,Z5859,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6930 u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4428 u91 91) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5405 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2479 u40 40),(R (R Z6172 u82 82) u83 83),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3298 127),Z7102,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4632,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1919,(R (R Z5571 u90 90) u106 106),Z1919,Z1919⟩,⟨(R u49 Z2707 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),Z4872,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2138,(R Z5746 u96 96),Z2138,Z2138⟩,⟨(R u88 Z2889 88),(R (R Z6751 u68 68) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3810,(R (R Z7612 u40 40) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4188,(R (R Z7829 u40 40) u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨Z1355,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1355,Z1355⟩,⟨Z2354,(R Z5998 u68 68),Z2354,Z2354⟩,⟨(R u30 Z3197 30),Z6995,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z364,(R Z4488 u106 106),Z364,Z364⟩,⟨(R Z1763 u106 106),(R Z5455 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6232 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7154 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1950 u40 40),(R (R Z5600 u91 91) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2767,(R (R Z6634 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3684,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R Z885 u20 20),(R Z5085 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2154,(R (R Z5772 u106 106) u124 124),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z6813 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3849,(R (R Z7741 u40 40) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4296 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1505 30),(R (R Z5361 u86 86) u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2370,(R Z6040 u83 83),Z2370,Z2370⟩,⟨(R u63 Z3234 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4526 u96 96) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1813,(R (R Z5533 u90 90) u96 96),Z1813,Z1813⟩,⟨(R u49 Z2543 49),Z6334,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R (R Z7173 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z712,(R Z4766 u124 124),Z712,Z712⟩,⟨(R Z1976 u104 104),Z5671,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2796,(R (R Z6652 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3729,(R Z7387 u83 83),Z3729,Z3729⟩⟩,⟨⟨Z1064,Z5128,Z1064,Z1064⟩,⟨Z2237,(R Z5797 u106 106),Z2237,Z2237⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3882,Z7758,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3930 u96 96),Z7764,(R u1 Z5 1)⟩,⟨Z1075,(R Z5142 u96 96),Z1075,Z1075⟩,⟨Z2243,Z5803,Z2243,Z2243⟩,⟨Z3018,(R Z6873 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4308 u86 86) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1510 30),(R (R Z5367 u86 86) u96 96),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2378,Z6064,Z2378,Z2378⟩,⟨(R u63 Z3244 63),Z7026,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1820,(R (R Z5538 u90 90) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2548 49),Z6348,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z7192 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4792 u86 86) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z2001 u40 40),(R (R Z5710 u96 96) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2804 u86 86),Z6666,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3738,(R (R Z7454 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u106 106),(R Z7794 u116 116),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),Z5161,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u76 Z2286 76),(R Z5842 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3096 u28 28),(R Z6908 u82 82),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z288,Z4368,Z288,Z288⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5385 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6118,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7051 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1871,(R (R Z5557 u90 90) u124 124),Z1871,Z1871⟩,⟨Z2652,(R (R Z6541 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3601,(R Z7252 u82 82),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4852 u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R Z5726 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2850 127),(R (R Z6728 u68 68) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R Z7594 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R (R Z7818 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R Z1286 u90 90),Z5186,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,(R Z5872 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6943 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4448 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1735,(R Z5412 u86 86),Z1735,Z1735⟩,⟨Z2503,(R Z6204 u82 82),Z2503,Z2503⟩,⟨Z3324,Z7132,Z3324,Z3324⟩⟩,⟨⟨Z618,(R Z4652 u106 106),Z618,Z618⟩,⟨Z1929,(R (R Z5579 u90 90) u124 124),Z1929,Z1929⟩,⟨(R u113 Z2733 113),Z6608,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3647,(R (R Z7280 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z786 79),Z4894,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2143,(R Z5754 u106 106),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R (R Z6758 u68 68) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3826,(R (R Z7617 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4266 u86 86),Z7835,(R (R Z165 u12 12) u20 20)⟩,⟨(R u30 Z1452 30),(R (R (R Z5338 u86 86) u90 90) u124 124),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2359,(R Z6012 u68 68),Z2359,Z2359⟩,⟨Z3214,Z7000,Z3214,Z3214⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4504,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1788,(R (R Z5512 u90 90) u91 91),Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R Z6276 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩,⟨⟨(R u30 Z683 30),Z4720,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1959,(R (R Z5633 u91 91) u106 106),Z1959,Z1959⟩,⟨Z2775,(R (R Z6639 u40 40) u104 104),Z2775,Z2775⟩,⟨Z3701,(R Z7361 u83 83),Z3701,Z3701⟩⟩,⟨⟨Z934,(R (R Z5104 u90 90) u96 96),Z934,Z934⟩,⟨Z2211,Z5779,Z2211,Z2211⟩,⟨Z2977,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2977,Z2977⟩,⟨Z3862,Z7747,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3970,Z7768,(R u1 Z14 1)⟩,⟨(R u30 Z1084 30),(R Z5147 u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2248,(R Z5812 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3025 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z262,(R Z4320 u91 91),Z262,Z262⟩,⟨(R u30 Z1514 30),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2388,(R (R Z6076 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u127 Z3250 127),Z7032,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R (R Z4548 u96 96) u124 124),Z455,Z455⟩,⟨Z1827,(R Z5542 u90 90),Z1827,Z1827⟩,⟨(R u113 Z2572 113),Z6418,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,(R Z7198 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z4814 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2024 u104 104),(R Z5714 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6706 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3746,(R (R Z7469 u40 40) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4040,(R (R Z7799 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5165 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2312,(R Z5846 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z6913 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4388 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5397 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6143 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4604,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1894,(R (R Z5564 u90 90) u124 124),Z1894,Z1894⟩,⟨(R Z2669 u20 20),Z6547,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3618,(R Z7256 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4857 u96 96) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2125,(R (R Z5734 u96 96) u106 106),Z2125,Z2125⟩,⟨Z2860,(R Z6738 u68 68),Z2860,Z2860⟩,⟨Z3774,(R (R Z7598 u40 40) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,Z4168,(R (R Z7822 u40 40) u104 104),Z88⟩,⟨Z1296,(R (R Z5316 u86 86) u96 96),Z1296,Z1296⟩,⟨Z2347,(R Z5960 u68 68),Z2347,Z2347⟩,⟨(R u30 Z3184 30),(R (R Z6964 u40 40) u104 104),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4468 u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1751,(R Z5416 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2510 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3341,Z7136,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4668 u106 106) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1933,(R Z5583 u90 90),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6622,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z7286 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5075 u86 86) u91 91),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2147,Z5758,Z2147,Z2147⟩,⟨(R u113 Z2943 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3830,(R Z7624 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4272 u86 86) u96 96),(R Z7841 u116 116),(R u1 Z200 1)⟩,⟨(R Z1496 u94 94),(R (R Z5348 u86 86) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2363,(R Z6022 u68 68),Z2363,Z2363⟩,⟨Z3224,Z7011,Z3224,Z3224⟩⟩,⟨⟨Z406,(R Z4516 u96 96),Z406,Z406⟩,⟨Z1798,(R Z5524 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7163,Z3417,Z3417⟩⟩,⟨⟨(R u30 Z691 30),(R Z4752 u86 86),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1969,(R (R Z5656 u96 96) u106 106),Z1969,Z1969⟩,⟨Z2779,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2779,Z2779⟩,⟨Z3716,(R Z7376 u83 83),Z3716,Z3716⟩⟩,⟨⟨(R Z941 u20 20),(R Z5111 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2218,Z5785,Z2218,Z2218⟩,⟨Z2984,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2984,Z2984⟩,⟨Z3868,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4000 u91 91),(R (R Z7778 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u30 Z1094 30),Z5152,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2256,(R Z5819 u106 106),Z2256,Z2256⟩,⟨(R (R Z3068 u91 91) u124 124),(R (R Z6894 u40 40) u104 104),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨Z268,Z4336,Z268,Z268⟩,⟨(R u30 Z1518 30),(R Z5376 u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2395 u106 106),(R Z6090 u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3254 127),Z7036,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4560,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1834,(R Z5547 u90 90),Z1834,Z1834⟩,⟨(R u49 Z2595 49),Z6428,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3540,(R Z7219 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4819 u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R (R Z5718 u96 96) u106 106),Z2029,Z2029⟩,⟨(R u63 Z2823 63),(R Z6716 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3758,(R (R Z7473 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4128 u86 86),Z7804,(R u1 Z38 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5172 u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6917 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4412 u90 90),Z300,Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5401 u86 86) u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2476 u40 40),(R Z6158 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3274 63),Z7080,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4620,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1901,(R (R Z5568 u90 90) u106 106),Z1901,Z1901⟩,⟨(R Z2673 u20 20),Z6564,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3633,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z757 79),Z4865,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2134 u106 106),(R Z5739 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6746 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3797,Z7607,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R (R Z7826 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u30 Z1306 30),(R (R Z5330 u86 86) u90 90),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2351,(R Z5978 u68 68),Z2351,Z2351⟩,⟨Z3194,Z6970,Z3194,Z3194⟩⟩,⟨⟨Z349,Z4480,Z349,Z349⟩,⟨(R Z1760 u106 106),(R Z5427 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2518 49),(R Z6220 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z7150,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),(R Z4688 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1943,(R (R Z5587 u91 91) u96 96),Z1943,Z1943⟩,⟨Z2756,(R (R Z6631 u40 40) u104 104),Z2756,Z2756⟩,⟨Z3680,(R (R Z7291 u82 82) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5081 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2151,(R Z5768 u106 106),Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R Z6791 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3843,Z7733,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4280 u86 86),Z7848,(R u65 Z221 65)⟩,⟨(R u30 Z1502 30),(R Z5358 u86 86),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R Z3228 u94 94),(R (R Z7016 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4520 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1809,(R (R Z5530 u90 90) u124 124),Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩,⟨⟨Z706,Z4759,Z706,Z706⟩,⟨(R Z1973 u104 104),(R Z5660 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2790,(R (R Z6648 u40 40) u104 104),Z2790,Z2790⟩,⟨Z3722,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z1046,(R Z5118 u91 91),Z1046,Z1046⟩,⟨Z2229,(R Z5789 u106 106),Z2229,Z2229⟩,⟨Z2990,(R (R (R Z6863 u40 40) u68 68) u104 104),Z2990,Z2990⟩,⟨Z3878,Z7755,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u96 96),Z7782,(R u65 Z25 65)⟩,⟨Z1142,Z5157,Z1142,Z1142⟩,⟨(R Z2265 u12 12),Z5832,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3092,Z6900,Z3092,Z3092⟩⟩,⟨⟨Z277,Z4352,Z277,Z277⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u106 106),Z6100,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3259 127),(R Z7047 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4572,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5553 u90 90),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2610 49),Z6444,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7223 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4827 u91 91) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2087,(R Z5722 u96 96),Z2087,Z2087⟩,⟨(R u127 Z2840 127),(R Z6723 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,(R Z7487 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,Z7814,(R u1 Z42 1)⟩,⟨Z1260,(R Z5177 u106 106),Z1260,Z1260⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z6936,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4432 u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1712,(R (R Z5406 u86 86) u124 124),Z1712,Z1712⟩,⟨Z2492,(R Z6176 u82 82),Z2492,Z2492⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7104 u116 116),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u76 Z604 76),Z4636,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1920,(R Z5573 u90 90),Z1920,Z1920⟩,⟨(R u49 Z2719 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R Z4874 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2139,(R (R Z5748 u96 96) u124 124),Z2139,Z2139⟩,⟨(R u88 Z2900 88),(R (R Z6754 u68 68) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3811,(R (R Z7613 u40 40) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z148,(R Z4254 u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116),Z148⟩,⟨Z1356,(R (R Z5334 u86 86) u90 90),Z1356,Z1356⟩,⟨Z2355,(R Z6000 u68 68),Z2355,Z2355⟩,⟨Z3198,Z6996,Z3198,Z3198⟩⟩,⟨⟨(R Z375 u40 40),Z4496,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1765,(R (R Z5457 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2527 113),(R Z6256 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R Z4704 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1955,(R (R (R Z5601 u91 91) u96 96) u106 106),Z1955,Z1955⟩,⟨Z2768,(R (R Z6635 u40 40) u104 104),Z2768,Z2768⟩,⟨Z3686,(R Z7327 u83 83),Z3686,Z3686⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5086 u86 86) u124 124),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2155,(R Z5773 u106 106),Z2155,Z2155⟩,⟨Z2965,(R (R Z6815 u68 68) u116 116),Z2965,Z2965⟩,⟨Z3854,Z7742,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4298 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1506 30),(R Z5362 u86 86),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2372,Z6042,Z2372,Z2372⟩,⟨(R u63 Z3235 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4528 u96 96) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1814,(R (R Z5534 u90 90) u96 96),Z1814,Z1814⟩,⟨(R u49 Z2544 49),(R Z6338 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R (R Z7178 u82 82) u83 83),Z3488,Z3488⟩⟩,⟨⟨Z715,(R (R Z4785 u86 86) u90 90),Z715,Z715⟩,⟨Z1977,(R Z5673 u106 106),Z1977,Z1977⟩,⟨Z2800,Z6656,Z2800,Z2800⟩,⟨Z3730,(R (R Z7396 u83 83) u116 116),Z3730,Z3730⟩⟩,⟨⟨(R Z1070 u86 86),Z5137,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2238,(R Z5798 u106 106),Z2238,Z2238⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z6867 u40 40) u68 68) u104 104),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,⟨Z3883,(R Z7760 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3946 u106 106),Z7765,(R u1 Z8 1)⟩,⟨(R u30 Z1081 30),(R Z5144 u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2244,(R Z5805 u124 124),Z2244,Z2244⟩,⟨(R u63 Z3019 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,(R Z4310 u86 86),Z247,Z247⟩,⟨(R u30 Z1511 30),(R (R Z5368 u86 86) u96 96),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2382,(R (R Z6073 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u63 Z3247 63),(R Z7028 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4540 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1821,(R (R Z5539 u90 90) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2549 49),Z6410,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z722 u94 94),(R Z4795 u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z2002 u40 40),(R Z5711 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2805 u86 86),Z6672,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3739,(R (R Z7461 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4028,(R Z7795 u116 116),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),Z5162,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5843 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3097 u28 28),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z291,(R Z4374 u90 90),Z291,Z291⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5386 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7052 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4592,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1873,(R Z5558 u90 90),Z1873,Z1873⟩,⟨Z2653,(R (R Z6542 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3613,(R Z7253 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R Z4853 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R (R Z5730 u96 96) u124 124),Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R Z6729 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3769,Z7595,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R (R Z7819 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u30 Z1293 30),Z5189,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2343,(R Z5954 u68 68),Z2343,Z2343⟩,⟨Z3175,Z6945,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R Z4452 u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1736,(R (R Z5413 u86 86) u124 124),Z1736,Z1736⟩,⟨(R Z2504 u104 104),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7133,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4656 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1930,(R Z5580 u90 90),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z6612,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7282 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z788 79),(R Z4899 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2144,Z5755,Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R (R Z6759 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3827,Z7618,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4268 u86 86),Z7836,(R (R Z166 u12 12) u20 20)⟩,⟨Z1490,(R (R Z5339 u86 86) u90 90),Z1490,Z1490⟩,⟨Z2360,(R Z6014 u68 68),Z2360,Z2360⟩,⟨Z3215,(R (R Z7002 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u88 Z382 88),(R Z4508 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1789,(R (R Z5517 u90 90) u91 91),Z1789,Z1789⟩,⟨(R u113 Z2532 113),(R Z6292 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7160 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u30 Z688 30),(R Z4724 u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1960,(R (R Z5634 u91 91) u106 106),Z1960,Z1960⟩,⟨Z2776,(R (R Z6640 u40 40) u104 104),Z2776,Z2776⟩,⟨Z3703,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3703,Z3703⟩⟩,⟨⟨Z935,(R Z5105 u90 90),Z935,Z935⟩,⟨Z2212,Z5782,Z2212,Z2212⟩,⟨Z2978,(R Z6842 u68 68),Z2978,Z2978⟩,⟨Z3863,(R (R Z7748 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R (R Z7769 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u30 Z1085 30),Z5148,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2250,Z5813,Z2250,Z2250⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z263,(R Z4326 u96 96),Z263,Z263⟩,⟨(R u30 Z1515 30),(R (R Z5372 u86 86) u96 96),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2389,Z6080,Z2389,Z2389⟩,⟨(R u127 Z3251 127),Z7033,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4550 u96 96),Z459,Z459⟩,⟨Z1828,(R Z5543 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2573 113),Z6420,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R (R Z7199 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4815 u90 90) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2025 u104 104),(R (R Z5715 u96 96) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6710,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3747,(R (R Z7470 u40 40) u104 104),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z35,(R Z4044 u124 124),(R (R (R Z7800 u40 40) u104 104) u116 116),Z35⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5166,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2313,(R (R Z5848 u106 106) u124 124),Z2313,Z2313⟩,⟨(R u63 Z3128 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4392 u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5398 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7062 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4608,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1896,(R Z5565 u90 90),Z1896,Z1896⟩,⟨(R Z2670 u20 20),Z6548,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3619,(R Z7257 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),Z4859,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2130 u106 106),(R (R Z5735 u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2870,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2870,Z2870⟩,⟨Z3793,Z7601,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4172,(R (R Z7823 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1297,(R (R (R Z5327 u86 86) u90 90) u91 91),Z1297,Z1297⟩,⟨Z2348,(R (R Z5964 u68 68) u82 82),Z2348,Z2348⟩,⟨(R u30 Z3186 30),Z6966,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4470 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1754,(R (R Z5417 u86 86) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2511 49),(R Z6210 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7138 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R Z4672 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1934,(R (R Z5584 u90 90) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z6626,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z7288 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2148,(R Z5759 u124 124),Z2148,Z2148⟩,⟨(R u113 Z2946 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3831,Z7629,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4274 u86 86),Z7842,(R u1 Z201 1)⟩,⟨(R Z1497 u94 94),(R (R Z5352 u86 86) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2364,(R Z6026 u68 68),Z2364,Z2364⟩,⟨(R Z3225 u94 94),Z7012,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4517 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1799,(R (R Z5525 u90 90) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2536 113),Z6312,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7165,Z3418,Z3418⟩⟩,⟨⟨Z693,(R Z4754 u90 90),Z693,Z693⟩,⟨Z1970,(R Z5657 u96 96),Z1970,Z1970⟩,⟨Z2781,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2781,Z2781⟩,⟨Z3718,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z1023,(R Z5112 u90 90),Z1023,Z1023⟩,⟨Z2219,(R Z5786 u124 124),Z2219,Z2219⟩,⟨Z2986,(R Z6850 u68 68),Z2986,Z2986⟩,⟨Z3873,(R (R Z7752 u40 40) u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z22 65)⟩,⟨Z1095,Z5153,Z1095,Z1095⟩,⟨Z2259,(R (R Z5821 u106 106) u124 124),Z2259,Z2259⟩,⟨Z3073,Z6895,Z3073,Z3073⟩⟩,⟨⟨Z270,Z4340,Z270,Z270⟩,⟨(R u30 Z1519 30),(R Z5377 u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2396 u106 106),(R Z6092 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3255 127),(R (R Z7037 u82 82) u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4562 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1838,(R Z5548 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2596 49),Z6432,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z739 15),(R Z4822 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2083,(R Z5719 u96 96),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R Z6718 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,Z7477,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,Z7810,(R u1 Z39 1)⟩,⟨Z1236,(R Z5173 u106 106),Z1236,Z1236⟩,⟨Z2326,(R Z5855 u124 124),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6919 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4420 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5402 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2477,Z6162,Z2477,Z2477⟩,⟨(R u127 Z3292 127),Z7097,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4624 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1906,(R (R Z5569 u90 90) u106 106),Z1906,Z1906⟩,⟨Z2700,Z6568,Z2700,Z2700⟩,⟨Z3635,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),Z4867,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R (R Z5741 u96 96) u124 124),Z2135,Z2135⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6747 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3799,(R Z7609 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4184 u124 124),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R u30 Z1307 30),(R (R Z5331 u86 86) u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2352,(R Z5980 u68 68),Z2352,Z2352⟩,⟨(R u30 Z3195 30),Z6993,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z353,Z4482,Z353,Z353⟩,⟨Z1761,(R (R Z5429 u90 90) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7152 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1944,(R (R Z5598 u91 91) u96 96),Z1944,Z1944⟩,⟨Z2757,(R (R Z6632 u40 40) u104 104),Z2757,Z2757⟩,⟨Z3682,(R Z7292 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5083 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2152,(R Z5769 u106 106),Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R Z6808 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3847,(R (R Z7734 u40 40) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4284 u86 86),Z7851,(R u65 Z225 65)⟩,⟨(R u30 Z1503 30),(R Z5359 u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2368,(R Z6034 u82 82),Z2368,Z2368⟩,⟨(R Z3229 u94 94),(R (R Z7017 u40 40) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4522 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1811,(R Z5531 u90 90),Z1811,Z1811⟩,⟨Z2541,(R (R Z6324 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3463,(R Z7171 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z708,(R Z4761 u106 106),Z708,Z708⟩,⟨(R Z1974 u104 104),(R (R Z5661 u96 96) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2791,(R (R Z6650 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3725,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3725,Z3725⟩⟩,⟨⟨Z1048,(R (R Z5120 u91 91) u106 106),Z1048,Z1048⟩,⟨Z2235,Z5792,Z2235,Z2235⟩,⟨Z2991,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2991,Z2991⟩,⟨Z3880,(R Z7756 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R Z7784 u116 116),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),(R Z5158 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2273,(R Z5838 u106 106),Z2273,Z2273⟩,⟨(R Z3093 u28 28),(R (R Z6901 u82 82) u83 83),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z282,Z4356,Z282,Z282⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u106 106),(R Z6102 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3261 127),(R Z7048 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4576,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5554 u90 90),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2632 113),Z6448,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R (R Z7224 u82 82) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z4849 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2089,(R (R Z5723 u96 96) u124 124),Z2089,Z2089⟩,⟨(R u127 Z2846 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R (R Z7590 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,(R Z7815 u116 116),(R u1 Z43 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5178,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4436 u91 91),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1723,(R Z5408 u86 86),Z1723,Z1723⟩,⟨Z2493,(R Z6184 u82 82),Z2493,Z2493⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4640,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1922,(R Z5574 u90 90),Z1922,Z1922⟩,⟨(R u113 Z2727 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),Z4878,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2140,(R Z5749 u96 96),Z2140,Z2140⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6755 u68 68) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3813,(R (R Z7614 u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4258 u86 86) u90 90),(R (R (R Z7831 u40 40) u104 104) u116 116),Z154⟩,⟨(R Z1364 u28 28),(R (R Z5335 u86 86) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2356,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2356,Z2356⟩,⟨Z3208,Z6997,Z3208,Z3208⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4498,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1770,(R (R Z5509 u90 90) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2528 113),(R Z6260 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z7156 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨Z1956,(R (R Z5604 u91 91) u96 96),Z1956,Z1956⟩,⟨Z2769,(R (R Z6636 u40 40) u104 104),Z2769,Z2769⟩,⟨Z3688,(R Z7330 u83 83),Z3688,Z3688⟩⟩,⟨⟨(R Z887 u20 20),(R Z5087 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2156,Z5775,Z2156,Z2156⟩,⟨Z2966,(R Z6816 u68 68),Z2966,Z2966⟩,⟨Z3858,Z7743,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4300 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1507 30),(R (R Z5363 u86 86) u96 96),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2373,Z6050,Z2373,Z2373⟩,⟨(R u63 Z3237 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4532 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1815,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2545 49),Z6342,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4788 u86 86) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1989,Z5704,Z1989,Z1989⟩,⟨(R Z2801 u86 86),Z6658,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3733,Z7418,Z3733,Z3733⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5138 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2240,(R Z5799 u106 106),Z2240,Z2240⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z6868 u40 40) u68 68) u104 104),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,⟨Z3884,Z7761,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29488 ok29488)
