import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s23744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116994973108994106) (lf 57349) (lf 57349)) (node (lf 8929061901273685835922) (lf 12482773050) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 118754235899992) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 990907372917112888) (lf 1056887) (lf 1056887))) (node (node (lf 1155085) (lf 819738698689216528) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 963880278936961096) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 891794094777729044) (lf 942147) (lf 942147)) (lf 3178789)) (node (node (lf 10330428900450345598996) (lf 16912449552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466154191170060422) (lf 9150593986731289870426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441399517284) (lf 846770192460890148) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244381)) (node (node (lf 1319063) (lf 8264979100320919928860) (lf 1319063) (lf 1319063)) (node (lf 7584096335) (lf 882810541734133802) (lf 7584096335) (lf 7584096335)) (node (lf 2039929) (lf 1062952873400696870) (lf 2039929) (lf 2039929)) (lf 10939269136))) (node (node (node (lf 1335435) (lf 1008916278633300040) (lf 1335435) (lf 1335435)) (node (lf 7852204053) (lf 112163608395840) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 6936642381429482881036) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9002893916859104002108) (lf 2023663) (lf 2023663))) (node (node (lf 3154239499) (lf 1134992876326060048) (lf 3154239499) (lf 3154239499)) (node (lf 532543) (lf 14362968150) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 7231925398996240449556) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 3959644179) (lf 819738699360550936) (lf 3959644179) (lf 3959644179)) (node (lf 14564270277) (lf 891789698409218060) (lf 14564270277) (lf 14564270277)) (node (lf 62129856946281) (lf 111055640920100) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 133605092909203) (lf 118753631862840) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905708437720) (lf 882798992432857130) (lf 136905708437720) (lf 136905708437720)) (lf 900809545872900120))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 104465887019158) (lf 14630469696) (lf 104465887019158) (lf 104465887019158)) (node (lf 139103322218653) (lf 909804095509135372) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 8117540277710028996676) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013723795) (lf 109955995140112) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 136353133035632) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 7231970434992514236436) (lf 7986798631) (lf 7986798631)) (lf 3195205)) (node (node (lf 51131384569877) (lf 1116976278525181976) (lf 51131384569877) (lf 51131384569877)) (node (lf 8043708269824413548682) (lf 891794096455729172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 990899676335603748) (lf 16846315731) (lf 16846315731)) (lf 3375481)) (node (node (lf 30239724199943) (lf 1671214) (lf 30239724199943) (lf 30239724199943)) (node (lf 8191327264458147414166) (lf 1098983325056270396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 8707709977384637136946) (lf 16846119099) (lf 16846119099)) (lf 13087506460))) (node (node (node (lf 109961364422788) (lf 1135024764781297750) (lf 109961364422788) (lf 109961364422788)) (node (lf 32439015923739) (lf 112163608723528) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 76972793724940) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 1062968266563846232) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 1135017065582231568) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 14630649946) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 9002902902068126203924) (lf 7315742763) (lf 7315742763)) (lf 3178833)) (node (node (lf 6936696433977169445004) (lf 10201464856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1062970472097464460) (lf 108858027065380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 1098999263142838308) (lf 2023543) (lf 2023543)) (lf 3408255)) (node (node (lf 1941645) (lf 109963377180726) (lf 1941645) (lf 1941645)) (node (lf 103972048137830297584074776) (lf 990900776048754758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224719085) (lf 1098981670956531768) (lf 141304224719085) (lf 141304224719085)) (lf 963870386754863158)))) (node (node (node (node (lf 155659) (lf 13691805760) (lf 155659) (lf 155659)) (node (lf 7852204083) (lf 9298059835337991585850) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 1098997064119607384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 1062968266563715128) (lf 1007711) (lf 1007711))) (node (node (lf 1206980094170578948) (lf 10200743952) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094124061) (lf 9150566955237920948296) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 990873288056274964) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 10330573028833030774804) (lf 1117012562409111568) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 48933166964805) (lf 1135030259722092640) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 1098971775351734308) (lf 15906726093) (lf 15906726093)) (lf 3318163)) (node (node (lf 1269903) (lf 10469507100) (lf 1269903) (lf 1269903)) (node (lf 6510157841) (lf 860290894866645042) (lf 6510157841) (lf 6510157841)) (node (lf 66527500640313) (lf 1099008059235991590) (lf 66527500640313) (lf 66527500640313)) (lf 1335312))) (node (node (node (lf 7158066364012550996100) (lf 1671331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852040213) (lf 109958679560256) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 7748299120674179547148) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 8117540273311982485564) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892706439) (lf 100059853537296) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 16644669560) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 8707664924895688933396) (lf 7852630117) (lf 7852630117)) (lf 3473723)) (node (node (lf 12550643867) (lf 8043600154838469885976) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 972854491702034444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 129749620293668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342697)) (node (node (lf 10805813401) (lf 136349911810076) (lf 10805813401) (lf 10805813401)) (node (lf 1089990970752647314) (lf 129749620613176) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 891810587452309554) (lf 8389615707) (lf 8389615707)) (lf 1008913529116033048))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 4362543159) (lf 16912449600) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 76972793561100) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 1098986069003403332) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 119852807749648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1459221259681833026) (lf 13825343566) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 135255904018630) (lf 8117414150532183326740) (lf 135255904018630) (lf 135255904018630)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 8265042148516679974936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 121509793849541) (lf 990896931314827284) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 972886377069330468) (lf 2007157) (lf 2007157)) (lf 3473785)) (node (node (lf 1400875) (lf 15033172014) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 972885278027612228) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 9002902918560800620594) (lf 68727329366109) (lf 68727329366109)) (lf 89620667564060))) (node (node (node (lf 5033271307) (lf 1117012567442522202) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550665754) (lf 8265069196502723313736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 7969840193544191967244) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490065) (lf 1099008059235991656) (lf 3490065) (lf 3490065))) (node (node (lf 5838921751) (lf 123158993305616) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 136354475212896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 9002983966861419020308) (lf 15906726091) (lf 15906726091)) (lf 3293521)) (node (node (lf 8117414155484147122316) (lf 8265105198911463276568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5302214727) (lf 118753631862820) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 846770192460890150) (lf 7986798647) (lf 7986798647)) (lf 89620398759960)) (node (node (lf 61026049810471) (lf 1008918478931623990) (lf 61026049810471) (lf 61026049810471)) (node (lf 136903762043081) (lf 1098987168514957382) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653501) (lf 990899676335603768) (lf 141304224653501) (lf 141304224653501)) (lf 100066497790006)))) (node (node (node (node (lf 1204357) (lf 123156241842240) (lf 1204357) (lf 1204357)) (node (lf 3422855189) (lf 123157785346106) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139083) (lf 129749620686943) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 1098999263142838328) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13758472331) (lf 1116976278524854288) (lf 13758472331) (lf 13758472331)) (node (lf 8389140541) (lf 1117002666804641864) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 81367618863124) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 10805780629) (lf 1135030259721961488) (lf 10805780629) (lf 10805780629)) (node (lf 57730333745223) (lf 860268902083624972) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484301) (lf 891810587452260388) (lf 16980484301) (lf 16980484301)) (lf 3490145)) (node (node (lf 1564815) (lf 109961632350236) (lf 1564815) (lf 1564815)) (node (lf 1513262256589701136) (lf 105015306682418) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 113643491687329514818043960) (lf 846770192461004842) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 123156241842192))) (node (node (node (lf 4630618117) (lf 13691543664) (lf 4630618117) (lf 4630618117)) (node (lf 31339772698647) (lf 117661435084864) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977997) (lf 9002677717688710758412) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067553) (lf 9003002003250161090620) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 1008906378532012048) (lf 1204243) (lf 1204243)) (node (lf 96718788228421268288241696) (lf 117661435297878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 891794094777892884) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 12550627467) (lf 102264782405656) (lf 12550627467) (lf 12550627467)) (node (lf 120410416455883) (lf 1098983321835044876) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896947) (lf 972880879511109668) (lf 7986896947) (lf 7986896947)) (lf 3260781)) (node (node (lf 1335331) (lf 1008892085954936860) (lf 1335331) (lf 1335331)) (node (lf 103366625961301253300994070) (lf 882808887433527356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599027) (lf 97863514652722) (lf 16980599027) (lf 16980599027)) (lf 1134996726496591896))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 123152819290176) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 7231925394598193938444) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 972886378143219782) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657363) (lf 138546787123216) (lf 86321931657363) (lf 86321931657363)) (node (lf 1459221259480481796) (lf 1008919573745631310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040712) (lf 7305793440084505690132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743)) (node (node (lf 121506572230797) (lf 1008918476918358040) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793849485) (lf 1098959680724262932) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028083) (lf 972888576092618788) (lf 139104933028083) (lf 139104933028083)) (lf 3219847)) (node (node (lf 15772115115) (lf 900819985864589366) (lf 15772115115) (lf 15772115115)) (node (lf 66526426882121) (lf 107759119622212) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672658419772) (lf 9003001997752602951730) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1335342))) (node (node (node (lf 10403029131) (lf 1117015863829921888) (lf 10403029131) (lf 10403029131)) (node (lf 138001394393267) (lf 117661166649416) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005191840) (lf 9002983962463372509196) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375389)) (node (node (lf 14429659287) (lf 1008919572671741968) (lf 14429659287) (lf 14429659287)) (node (lf 127008023060679) (lf 138555109113976) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 9003074038853966594068) (lf 15772246187) (lf 15772246187)) (lf 3359063)) (node (node (lf 778273) (lf 1008889886931681304) (lf 778273) (lf 778273)) (node (lf 131405532684431) (lf 12818645028) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 107756703383590) (lf 16712130775) (lf 16712130775)) (lf 119857706909763)) (node (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 123709622395033) (lf 111057654505546) (lf 123709622395033) (lf 123709622395033)) (node (lf 139104127525053) (lf 972886377069330488) (lf 139104127525053) (lf 139104127525053)) (lf 102265520652346)))) (node (node (node (node (lf 1204359) (lf 927851487487967304) (lf 1204359) (lf 1204359)) (node (lf 4094107669) (lf 981886980865081402) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 1099008059235991647) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 7305793462074738245692) (lf 2105535) (lf 2105535))) (node (node (lf 13758603405) (lf 10469212176) (lf 13758603405) (lf 13758603405)) (node (lf 16980091067) (lf 981897982155374670) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 6936741465019331723284) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 972865490711134356) (lf 702645109048705048) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7047159881) (lf 860285394758287372) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 1098976173398310948) (lf 7449731119) (lf 7449731119)) (lf 3260771)) (node (node (lf 4362346525) (lf 9298059818845317169180) (lf 4362346525) (lf 4362346525)) (node (lf 12470512453668770955282) (lf 105015977410616) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283609) (lf 93465468141610) (lf 141303956283609) (lf 141303956283609)) (lf 136352529055760))) (node (node (node (lf 1155205) (lf 13825761358) (lf 1155205) (lf 1155205)) (node (lf 65424633159703) (lf 138552156323904) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733389981) (lf 76969572335628) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034753) (lf 8707755023276515573828) (lf 8658034753) (lf 8658034753))) (node (node (lf 10134659219) (lf 900822184887795728) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 1135026966556016730) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 990873288056438804) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 1286173) (lf 10201071640) (lf 1286173) (lf 1286173)) (node (lf 120410282221707) (lf 105013293023252) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 1098981670956531748) (lf 16443662547) (lf 16443662547)) (lf 3457393)) (node (node (lf 417827) (lf 12214255662) (lf 417827) (lf 417827)) (node (lf 119311441649815) (lf 972882535489667132) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 7748479285549995622450) (lf 16846315739) (lf 16846315739)) (lf 900809546141335580))) (node (node (node (lf 1253509) (lf 981902379597906006) (lf 1253509) (lf 1253509)) (node (lf 8120639513) (lf 138546787516480) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 891789696731381772) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 9002983996548232970314) (lf 3350935) (lf 3350935))) (node (node (lf 85772108734610) (lf 963880277192015888) (lf 85772108734610) (lf 85772108734610)) (node (lf 918844288368394372) (lf 123159664394326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 8707745989688981749780) (lf 1925227) (lf 1925227)) (lf 3195211)) (node (node (lf 103914386137229) (lf 9150512885654113337368) (lf 103914386137229) (lf 103914386137229)) (node (lf 130306960629901) (lf 105015977410596) (lf 130306960629901) (lf 130306960629901)) (node (lf 138555110105330) (lf 118754235842596) (lf 138555110105330) (lf 138555110105330)) (lf 3441021)) (node (node (lf 1400973) (lf 981884780365217846) (lf 1400973) (lf 1400973)) (node (lf 53332287234073) (lf 1098986069003329604) (lf 53332287234073) (lf 53332287234073)) (node (lf 139105067245789) (lf 972880879511109688) (lf 139105067245789) (lf 139105067245789)) (lf 900819991971561526))) (node (node (node (lf 11476885643) (lf 138549404860528) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 136352864600136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 801722100888141844) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 14429642887) (lf 14630469648) (lf 14429642887) (lf 14429642887)) (node (lf 127007486173319) (lf 9298140915524447191126) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930661) (lf 108856349081636) (lf 68727060930661) (lf 68727060930661)) (lf 3277145)) (node (node (lf 778263) (lf 100066027552796) (lf 778263) (lf 778263)) (node (lf 1071978770998018190) (lf 134153237332004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 129749620293670) (lf 16577781975) (lf 16577781975)) (lf 89620666875920)) (node (node (lf 837769598262853778) (lf 1008906379606097974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008925627905540248) (lf 115455701016658) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513899808129212) (lf 111057654333496) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 13087752250))))) (node (node (node (node (node (lf 90117) (lf 1135009371618508858) (lf 90117) (lf 90117)) (node (lf 4094107699) (lf 1008908577555349562) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278219) (lf 1062968272133914712) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 1062964968028782648) (lf 1056863) (lf 1056863))) (node (node (lf 15944059559941) (lf 83567178874896) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362575931) (lf 9150548940839411433544) (lf 4362575931) (lf 4362575931)) (node (lf 942115) (lf 909808493555646484) (lf 942115) (lf 942115)) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 1008923970718318608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489704943750) (lf 1117012562409291866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868452) (lf 882798990016725028) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277149)) (node (node (lf 1319055) (lf 837755300114546716) (lf 1319055) (lf 1319055)) (node (lf 6510206993) (lf 972882534281707562) (lf 6510206993) (lf 6510206993)) (node (lf 66528306077785) (lf 107759119400998) (lf 66528306077785) (lf 66528306077785)) (lf 109962102112272))) (node (node (node (lf 1597579) (lf 1008916280780783688) (lf 1597579) (lf 1597579)) (node (lf 4093943829) (lf 13422362688) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057755) (lf 7231790286609372577804) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 7969885255928744820796) (lf 2023615) (lf 2023615))) (node (node (lf 3154239495) (lf 109955994992656) (lf 3154239495) (lf 3154239495)) (node (lf 516155) (lf 14631403610) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 7305712375291212873748) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 6107389979) (lf 7379517368183718068248) (lf 6107389979) (lf 6107389979)) (node (lf 118760746303684) (lf 909804096918732812) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211053) (lf 118753161838628) (lf 7584211053) (lf 7584211053)) (lf 3228009)) (node (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 120959097602104) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754200477912) (lf 9002983978956046925866) (lf 140754200477912) (lf 140754200477912)) (lf 900827138058944536))) (node (node (node (lf 13221666949) (lf 14631067738) (lf 13221666949) (lf 13221666949)) (node (lf 135252682399922) (lf 15033172032) (lf 135252682399922) (lf 135252682399922)) (node (lf 139103053652125) (lf 945832893064970252) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050849) (lf 972885278631592004) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161207443) (lf 13690732560) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 117661569302606) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 7305757411287486660628) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 51131384569869) (lf 109961363914776) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634004080183119200394) (lf 909808494965243924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 107759119400996) (lf 16846315699) (lf 16846315699)) (lf 3408249)) (node (node (lf 56628540203047) (lf 13825065006) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798002144061571222) (lf 891820484734795844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 9002857882564526833714) (lf 2072701) (lf 2072701)) (lf 963859940924637212))) (node (node (node (lf 1138699) (lf 1008926174237950042) (lf 1138699) (lf 1138699)) (node (lf 67623924949035) (lf 1117004871196672072) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321753) (lf 1062926485121597452) (lf 6510321753) (lf 6510321753)) (node (lf 3326221) (lf 9003074076237361938520) (lf 3326221) (lf 3326221))) (node (node (lf 1677910023) (lf 113263388508176) (lf 1677910023) (lf 1677910023)) (node (lf 98531217821735768226848834) (lf 136354072559706) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 9002920916466635718676) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 136349643374616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707854107422429315212) (lf 111057050353700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 129749620686884) (lf 8121147479) (lf 8121147479)) (lf 3506559)) (node (node (lf 15906349197) (lf 7896107283534492270646) (lf 15906349197) (lf 15906349197)) (node (lf 123709622509769) (lf 108858631249990) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719069) (lf 891820483057057848) (lf 141304224719069) (lf 141304224719069)) (lf 981884785264377910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094058533) (lf 13691732026) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 120953259155548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 1098997064119550008) (lf 974959) (lf 974959))) (node (node (lf 1206980094371930116) (lf 963853888912556048) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8389107771) (lf 1008916275210747976) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 81370840072212) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 10268893333) (lf 1135026961187029008) (lf 10268893333) (lf 10268893333)) (node (lf 57729259987013) (lf 1135043453861691504) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 97860293378084) (lf 139104127590605) (lf 139104127590605)) (lf 3375457)) (node (node (lf 1564827) (lf 1008892084880932892) (lf 1564827) (lf 1564827)) (node (lf 7583899665) (lf 882810542271004722) (lf 7583899665) (lf 7583899665)) (node (lf 113643749955258445950943320) (lf 801734195918815274) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 548880))) (node (node (node (lf 1089541) (lf 1671363) (lf 1089541) (lf 1089541)) (node (lf 11363716799950966112292) (lf 1117002666804314176) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1567320846489067610) (lf 7969660049559096819724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105473) (lf 972880880585080892) (lf 2105473) (lf 2105473))) (node (node (lf 113259295359110) (lf 900819985864507408) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564855) (lf 16913105020) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 9002812830075578630164) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 14698127515) (lf 8264961083723387158552) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 990868890211549196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 134148203675684) (lf 1990771) (lf 1990771)) (lf 3178861)) (node (node (lf 15100813469) (lf 138548935098396) (lf 15100813469) (lf 15100813469)) (node (lf 1761367) (lf 134153237332024) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 945853783786061874) (lf 8389615675) (lf 8389615675)) (lf 107212585173016))) (node (node (node (lf 1171591) (lf 1335408) (lf 1171591) (lf 1171591)) (node (lf 3825655833) (lf 981902372551442496) (lf 3825655833) (lf 3825655833)) (node (lf 1135028616763637916) (lf 1062926485121433612) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3187075) (lf 9003074065242245660740) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 123151745286160) (lf 1220629) (lf 1220629)) (node (lf 1459205866317692932) (lf 136353267253326) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642313) (lf 846758100785922068) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 86322065875085) (lf 900803495874592792) (lf 86322065875085) (lf 86322065875085)) (node (lf 130305886871749) (lf 105013293416468) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389599349) (lf 108858631045156) (lf 8389599349) (lf 8389599349)) (lf 3506553)) (node (node (lf 58827831894059) (lf 917550) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332287348809) (lf 990899676537126980) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329366077) (lf 9002920932959310135346) (lf 68727329366077) (lf 68727329366077)) (lf 1116982328255512604))) (node (node (node (lf 2885902347) (lf 1135026963804553306) (lf 2885902347) (lf 2885902347)) (node (lf 94905178124558541550600218) (lf 927851481917931592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474209) (lf 7305793435686459179020) (lf 141302345474209) (lf 141302345474209)) (lf 3375385)) (node (node (lf 10268893331) (lf 13691125776) (lf 10268893331) (lf 10268893331)) (node (lf 118211393167559) (lf 138553498501216) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 990873288862040084) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 8117414157133615890572) (lf 9150548914451132366872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 131405532717255) (lf 120959097602084) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 846774590507466790) (lf 7986667575) (lf 7986667575)) (lf 89620667195420)) (node (node (lf 11142328850567594852366) (lf 9150512902146787754038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441666201) (lf 945866978798223434) (lf 119311441666201) (lf 119311441666201)) (node (lf 139104664527069) (lf 107759119401016) (lf 139104664527069) (lf 139104664527069)) (lf 107214598438966)))) (node (node (node (node (lf 1335429) (lf 10939662400) (lf 1335429) (lf 1335429)) (node (lf 7852154917) (lf 12483166266) (lf 7852154917) (lf 7852154917)) (node (lf 121510733373595) (lf 134153237332072) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 129749620686904) (lf 2105595) (lf 2105595))) (node (node (lf 10537246853) (lf 837755296490422288) (lf 10537246853) (lf 10537246853)) (node (lf 68723839311901) (lf 1135017065582559304) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 846758097832951828) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 119307817394325) (lf 136347495825424) (lf 119307817394325) (lf 119307817394325)) (node (lf 5973286981) (lf 105012755988492) (lf 5973286981) (lf 5973286981)) (node (lf 1135037413930598604) (lf 990889780730806308) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3514795)) (node (node (lf 8191210140627507527822) (lf 8043681221830785957916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 97863514972210) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 882798990016839722) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 123158389325840))) (node (node (node (lf 2483200005) (lf 136353133387896) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508519) (lf 123158993305664) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218715) (lf 76968364376076) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1098981670956892220) (lf 8658067521) (lf 8658067521))) (node (node (lf 1543675923) (lf 100063074762768) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705601568) (lf 1135024767532761174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 909808493555810324) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 14698111115) (lf 900803493190172696) (lf 14698111115) (lf 14698111115)) (node (lf 129206509478091) (lf 1098955282677751820) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 990895278289027108) (lf 7718199347) (lf 7718199347)) (lf 3309933)) (node (node (lf 303139) (lf 9298167905236374257692) (lf 303139) (lf 303139)) (node (lf 119311441748167) (lf 891816086688284732) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 1062947375842525234) (lf 16980599019) (lf 16980599019)) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136281) (lf 1117015860944044096) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9002812825677532119052) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1098987168515031110) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 112163608395792) (lf 86321931657349) (lf 86321931657349)) (node (lf 125907840344261) (lf 9150593980134220103758) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004680) (lf 7969876226739257507860) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511)) (node (node (lf 88521223348365) (lf 112160387498008) (lf 88521223348365) (lf 88521223348365)) (node (lf 130306960629957) (lf 105014769303588) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028069) (lf 111057654333476) (lf 139104933028069) (lf 139104933028069)) (lf 3375485)) (node (node (lf 15771984011) (lf 112162400370742) (lf 15771984011) (lf 15771984011)) (node (lf 48934106505241) (lf 1062957277017636932) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658288700) (lf 1098976173398753330) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1597486))) (node (node (node (lf 13624254603) (lf 1117015865977405536) (lf 13624254603) (lf 13624254603)) (node (lf 102816351084699) (lf 119860189937736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 1098955282677825548) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 12282159251) (lf 113257214492688) (lf 12282159251) (lf 12282159251)) (node (lf 118210990497927) (lf 8265123247394833252438) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 3758407716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178841)) (node (node (lf 221207) (lf 9150593950447406153752) (lf 221207) (lf 221207)) (node (lf 1071978770998051014) (lf 6980100132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 118753161838630) (lf 16712130743) (lf 16712130743)) (lf 10939662403)) (node (node (lf 102816619585683) (lf 8043744286519220420662) (lf 102816619585683) (lf 102816619585683)) (node (lf 136904298930329) (lf 1098989367538212938) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445872513900345131228) (lf 108858631045176) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 112162669617210)))) (node (node (node (node (lf 1335431) (lf 13422362659) (lf 1335431) (lf 1335431)) (node (lf 7852236857) (lf 1008908578629353530) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 666609713080860684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 7969876248729490063420) (lf 2056439) (lf 2056439))) (node (node (lf 918820095354028164) (lf 981870486713761808) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 139100906021021) (lf 1008919579919646798) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 7231889370199221420052) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 119310502125765) (lf 105012756152332) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 103358120001572) (lf 16040943823) (lf 16040943823)) (lf 3309923)) (node (node (lf 6509830173) (lf 13691486236) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222074355730) (lf 107758515421240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284696) (lf 1062942977796014122) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 819744752580083736))) (node (node (node (lf 1220741) (lf 13826023502) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 13825065024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 846753699786424332) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 9002902928456405270596) (lf 8657969249) (lf 8657969249))) (node (node (lf 10403094675) (lf 12482723856) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 123158993436768) (lf 614467) (lf 614467)) (node (lf 134156258156740) (lf 81370840236052) (lf 134156258156740) (lf 134156258156740)) (lf 3522881)) (node (node (lf 51129505521677) (lf 981868287690801176) (lf 51129505521677) (lf 51129505521677)) (node (lf 129207314800843) (lf 860290892853379092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 891820483057057828) (lf 16443662515) (lf 16443662515)) (lf 3482023)) (node (node (lf 1400995) (lf 524334) (lf 1400995) (lf 1400995)) (node (lf 135804116164807) (lf 972880879981101116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 7969840214434912895026) (lf 16846315707) (lf 16846315707)) (lf 112161126055964))) (node (node (node (lf 13490135173) (lf 1008923975214694486) (lf 13490135173) (lf 13490135173)) (node (lf 66524816023577) (lf 13691846728) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 909804095509299212) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 9003074068540780544074) (lf 3178765) (lf 3178765))) (node (node (lf 83572884127876) (lf 1008916274136809488) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412634141899923931268) (lf 14362214486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 9002893894868871446548) (lf 7449976939) (lf 7449976939)) (lf 3244363)) (node (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062970472097464516) (lf 107756703440932) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355885498596) (lf 1062968266563715108) (lf 136355885498596) (lf 136355885498596)) (lf 3539325)) (node (node (lf 1941675) (lf 1008906378532094006) (lf 1941675) (lf 1941675)) (node (lf 66526963769369) (lf 909835982755938374) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067245757) (lf 990895278289027128) (lf 139105067245757) (lf 139105067245757)) (lf 112162401181750))) (node (node (node (lf 13624369291) (lf 1135043456478969976) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 138551887888456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 81367618846740) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 14429905047) (lf 15033171984) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489772093634) (lf 1008923971792142422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 6979633188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 778255) (lf 837755296893321244) (lf 778255) (lf 778255)) (node (lf 6510207049) (lf 134148203995172) (lf 6510207049) (lf 6510207049)) (node (lf 16577781943) (lf 882808885621522470) (lf 16577781943) (lf 16577781943)) (lf 100066497314832)) (node (node (lf 1089973376620322978) (lf 9150593966940080570422) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117015867454570648) (lf 1062964968028889170) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9335178535360133824700) (lf 1062960569982206008) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 981886984287633466))))) (node (node (node (node (node (lf 548869) (lf 109962102112320) (lf 548869) (lf 548869)) (node (lf 3825623077) (lf 102262098100282) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978131) (lf 1062968266563772504) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007735) (lf 990910671452045368) (lf 1007735) (lf 1007735))) (node (node (lf 1206973497100812292) (lf 900803493189845008) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35738222026781) (lf 8265123239698251857992) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 945837291111481364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 1008926169741606928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1646665) (lf 1135026961187209306) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 972870983906312228) (lf 139104127639757) (lf 139104127639757)) (lf 3293533)) (node (node (lf 1564833) (lf 9297996768450533867548) (lf 1564833) (lf 1564833)) (node (lf 7583948817) (lf 93465468461098) (lf 7583948817) (lf 7583948817)) (node (lf 66528306077753) (lf 1062957271447273510) (lf 66528306077753) (lf 66528306077753)) (lf 109964249595920))) (node (node (node (lf 1335443) (lf 109962102440008) (lf 1335443) (lf 1335443)) (node (lf 7852236837) (lf 981894675969933376) (lf 7852236837) (lf 7852236837)) (node (lf 53332555816989) (lf 7305577262904345001996) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 891816087292264508) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 376848) (lf 5301985295) (lf 5301985295)) (node (lf 516151) (lf 15034056800) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 7969795161945964691476) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 10537361555) (lf 7600878297068635340824) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 945832893937762316) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 120952453529636) (lf 7584194665) (lf 7584194665)) (lf 3260777)) (node (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 12818645048) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140754200461528) (lf 846774590507515954) (lf 140754200461528) (lf 140754200461528)) (lf 13087473688))) (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161174) (lf 917568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232520908) (lf 972854491231846412) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249018081) (lf 9002983993249698086980) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 524304) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 7453331363877431509012) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 85835946946058649289785356) (lf 7896107267041817853976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058123378647646346) (lf 972882532805312532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 1062957271447273508) (lf 16309182643) (lf 16309182643)) (lf 3424633)) (node (node (lf 10847144907794593103878) (lf 14362001454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061472918) (lf 909834883244310596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 8707746006181656166450) (lf 68727732084845) (lf 68727732084845)) (lf 981874339434151964))) (node (node (node (lf 1812045835) (lf 119857707090010) (lf 1812045835) (lf 1812045835)) (node (lf 67623924883483) (lf 1135019269706186824) (lf 67623924883483) (lf 67623924883483)) (node (lf 106390194929471084095537184) (lf 1098955282677432332) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408145) (lf 1098999263142936668) (lf 3408145) (lf 3408145))) (node (node (lf 3691192343) (lf 1671184) (lf 3691192343) (lf 3691192343)) (node (lf 98530627489893313900199942) (lf 138553095848026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1062970472097415308) (lf 115455096930340) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147447) (lf 134148204068900) (lf 8121147447) (lf 8121147447)) (lf 3539327)) (node (node (lf 129754989936780) (lf 9150485880549023481910) (lf 129754989936780) (lf 129754989936780)) (node (lf 136904298930391) (lf 1062958370959122502) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224719037) (lf 909834881834975288) (lf 141304224719037) (lf 141304224719037)) (lf 1008906383028650038)))) (node (node (node (node (lf 1106053) (lf 1597504) (lf 1106053) (lf 1106053)) (node (lf 4094058517) (lf 112162669199418) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825607806998102042) (lf 1062970465587028060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 974943) (lf 120953259130936) (lf 974943) (lf 974943))) (node (node (lf 10537246859) (lf 1008889885857349648) (lf 10537246859) (lf 10537246859)) (node (lf 68723570860061) (lf 9150593976835685220424) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1062930883167944724) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 119307280507029) (lf 123152819290128) (lf 119307280507029) (lf 119307280507029)) (node (lf 5973286983) (lf 107764958093380) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 846774590507466788) (lf 16980484325) (lf 16980484325)) (lf 3408225)) (node (node (lf 1237135) (lf 85769423683612) (lf 1237135) (lf 1237135)) (node (lf 7584096273) (lf 882803389875388466) (lf 7584096273) (lf 7584096273)) (node (lf 113643749955258445950943288) (lf 6936777505910978658346) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1597456))) (node (node (node (lf 1409392645) (lf 119860458971226) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 1135017065582231616) (lf 1499191) (lf 1499191)) (node (lf 1567305453124927516) (lf 8117234002149041668108) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067577) (lf 8707836083671761879100) (lf 8658067577) (lf 8658067577))) (node (node (lf 1140973581) (lf 12214255632) (lf 1140973581) (lf 1140973581)) (node (lf 11806208975238779568160) (lf 981902380201885782) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 846758097833099284) (lf 7315693605) (lf 7315693605)) (lf 3522875)) (node (node (lf 12550627475) (lf 819738702581776408) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519691862294538) (lf 76972794044428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 882808885621522468) (lf 7852679251) (lf 7852679251)) (lf 3195245)) (node (node (lf 15100813465) (lf 8043744272225569259548) (lf 15100813465) (lf 15100813465)) (node (lf 48934106587207) (lf 134148203995192) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 972875381952938034) (lf 8255332411) (lf 8255332411)) (lf 1116982327987077144))) (node (node (node (lf 1237127) (lf 917571) (lf 1237127) (lf 1237127)) (node (lf 8120639543) (lf 1008926169741606976) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232406172) (lf 1098955282677268492) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3219847) (lf 7969903275824812474438) (lf 3219847) (lf 3219847))) (node (node (lf 1946361877) (lf 7516717072) (lf 1946361877) (lf 1946361877)) (node (lf 11953940559313576148996) (lf 8265123242996786741326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 8707709960891962720276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591)) (node (node (lf 103914386186389) (lf 9150485864056349065240) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713566560397) (lf 81370840555540) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131109) (lf 1062958370958917668) (lf 8121131109) (lf 8121131109)) (lf 3539321)) (node (node (lf 10994736881380117200906) (lf 16643981358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769431) (lf 107759119401023) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329235005) (lf 9002983983354093436978) (lf 68727329235005) (lf 68727329235005)) (lf 1116999920441557020))) (node (node (node (lf 5033517067) (lf 123156241973344) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648939) (lf 9150512912042392404040) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942040) (lf 882782499758440460) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424537)) (node (node (lf 10268893319) (lf 136353133035536) (lf 10268893319) (lf 10268893319)) (node (lf 127007486189767) (lf 16643981424) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 9003001981259928535060) (lf 16040943787) (lf 16040943787)) (lf 3227987)) (node (node (lf 270359) (lf 8265123213309972791320) (lf 270359) (lf 270359)) (node (lf 113813078204559) (lf 120952655151140) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 1098976173398310950) (lf 16712130803) (lf 16712130803)) (lf 100066497421366)) (node (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903762043033) (lf 972888583004946506) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104664527037) (lf 1062957271447273528) (lf 139104664527037) (lf 139104664527037)) (lf 1116992774085738550)))) (node (node (node (node (lf 1597573) (lf 136350381572160) (lf 1597573) (lf 1597573)) (node (lf 7852154901) (lf 138550948364346) (lf 7852154901) (lf 7852154901)) (node (lf 138003407855819) (lf 134148204068959) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 134148204068920) (lf 2105591) (lf 2105591))) (node (node (lf 112710479093893) (lf 85766202163216) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107741) (lf 9298276015816687157320) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 882786895388786708) (lf 1892515) (lf 1892515)) (lf 3309867)) (node (node (lf 14563877013) (lf 138546787516432) (lf 14563877013) (lf 14563877013)) (node (lf 7047028805) (lf 76972189581324) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 97863514603556) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 2214830105) (lf 8265042150715703230492) (lf 2214830105) (lf 2214830105)) (node (lf 12470512453668972421186) (lf 1062947375842844722) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955257345633878072) (lf 909820588183715882) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 10939662352))) (node (node (node (lf 4630683653) (lf 136353133650040) (lf 4630683653) (lf 4630683653)) (node (lf 30239992635415) (lf 13691125824) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 765688905285795852) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 7969885260326791331908) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422724115) (lf 1116992771199516688) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 1008926176989413466) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 945837291111645204) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 14698373275) (lf 112160387104792) (lf 14698373275) (lf 14698373275)) (node (lf 113813212455051) (lf 105013292859412) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 103361072824356) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 319523) (lf 1134992876326748188) (lf 319523) (lf 319523)) (node (lf 119311441748119) (lf 909830485197799484) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 1098976173398360114) (lf 16980599003) (lf 16980599003)) (lf 837759151358033948))) (node (node (node (lf 1253511) (lf 16913031292) (lf 1253511) (lf 1253511)) (node (lf 4362543129) (lf 1135030259721961536) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 846753699786588172) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 9003074066341757288518) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 927851479636181008) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125907840311429) (lf 1117005965339525198) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044872) (lf 8117450179329202356244) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342663)) (node (node (lf 103914654638229) (lf 1117004867975446552) (lf 103914654638229) (lf 103914654638229)) (node (lf 121509793800333) (lf 105015306240036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982863588) (lf 972892974139195428) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3391869)) (node (node (lf 1053944578863022218) (lf 927841584031465526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882073) (lf 1062957271447494724) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 9003074055346641010738) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837769597188259894))) (node (node (node (lf 11476787339) (lf 136350381572208) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109995) (lf 123158724870216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564909216) (lf 9003074034455920082956) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3490077)) (node (node (lf 14429642899) (lf 1117005965339246608) (lf 14429642899) (lf 14429642899)) (node (lf 127008023109831) (lf 981902374027870294) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 103358119854116) (lf 1941613) (lf 1941613)) (lf 3211609)) (node (node (lf 221199) (lf 1116976278525575192) (lf 221199) (lf 221199)) (node (lf 999912930287337614) (lf 129755190755364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 120952453529638) (lf 16577880279) (lf 16577880279)) (lf 136350381572163)) (node (node (lf 133603213631667) (lf 8265123229802647207990) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903761928345) (lf 972892974609006674) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445872513900345131196) (lf 1062958370958917688) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 927843788759089210)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (node (lf 3825508373) (lf 9298167921729048674362) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 6567707499954620760076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 882808888037507132) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 1008892084880637968) (lf 1171471) (lf 1171471)) (node (lf 16980091037) (lf 113263388786766) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 9002776801278559600660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 3959660571) (lf 112160386957336) (lf 3959660571) (lf 3959660571)) (node (lf 13490512069) (lf 882810539720867852) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 107756703383588) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 2214797329) (lf 963882480913006620) (lf 2214797329) (lf 2214797329)) (node (lf 133605361377491) (lf 115455096930360) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477940) (lf 1098971775351849002) (lf 140754200477940) (lf 140754200477940)) (lf 837759151089598488))) (node (node (node (lf 1613957) (lf 1008919579315667022) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407757334) (lf 1117005965339246656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218701) (lf 882782497342259212) (lf 139103322218701) (lf 139103322218701)) (node (lf 8657969217) (lf 7969903274725300846660) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013707411) (lf 1008908577555300368) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 1117015866581385312) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1062930883168108564) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 33537050976269) (lf 1008889885857677336) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416439435) (lf 882810540257738772) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 909834881834975268) (lf 16577880275) (lf 16577880275)) (lf 3539313)) (node (node (lf 1466531) (lf 13422362670) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 103361073111100) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 8117414167024857743410) (lf 16846250203) (lf 16846250203)) (lf 927831143905607708))) (node (node (node (lf 1646725) (lf 1008923977362178134) (lf 1646725) (lf 1646725)) (node (lf 1531963) (lf 981896882375311432) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 972854491232010252) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 990910672257384536) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 109958679560208) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 136353804124246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255283307) (lf 7969885233938512265236) (lf 8255283307) (lf 8255283307)) (lf 3260747)) (node (node (lf 121508719730837) (lf 119856968712216) (lf 121508719730837) (lf 121508719730837)) (node (lf 990904631520952460) (lf 107764957872164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 138554908754148) (lf 1098997064119549988) (lf 138554908754148) (lf 138554908754148)) (lf 3359103)) (node (node (lf 1548429) (lf 100063074844726) (lf 1548429) (lf 1548429)) (node (lf 66526426767385) (lf 945864779774967878) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180253) (lf 103361072824376) (lf 139105067180253) (lf 139105067180253)) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 1135043458626453624) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 8043744296414825070664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 846758097832935444) (lf 942183) (lf 942183)) (lf 3473695)) (node (node (lf 7896026202252887867526) (lf 917520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7896134315035445444742) (lf 9150593984532266614870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639371844329750628) (lf 129749620146212) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 7379535384781250838556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7583948873) (lf 129749620613158) (lf 7583948873) (lf 7583948873)) (node (lf 16577650871) (lf 891816085010481190) (lf 16577650871) (lf 16577650871)) (lf 107214597963792)) (node (node (lf 1089971177395601554) (lf 1116992771199991862) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1117012018962432152) (lf 990910671653404760) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445872510601273245884) (lf 1098989367538040888) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1008908582051905594))))) (node (node (node (node (node (lf 90119) (lf 13691543616) (lf 90119) (lf 90119)) (node (lf 3825623061) (lf 9150485882748046737466) (lf 3825623061) (lf 3825623061)) (node (lf 104575551798932480008470554) (lf 1098997069152944216) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007727) (lf 118754235842616) (lf 1007727) (lf 1007727))) (node (node (lf 1206980094371930122) (lf 112160386777104) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 68723839311931) (lf 981894677446475848) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 972858889278357524) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 10330573028833030774806) (lf 119854284357648) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4899528773) (lf 1117015860944175200) (lf 4899528773) (lf 4899528773)) (node (lf 16980484331) (lf 93465468026916) (lf 16980484331) (lf 16980484331)) (lf 3342685)) (node (node (lf 1269911) (lf 900805692213428252) (lf 1269911) (lf 1269911)) (node (lf 7584096329) (lf 105015306289202) (lf 7584096329) (lf 7584096329)) (node (lf 66528305946681) (lf 990900775847247910) (lf 66528305946681) (lf 66528305946681)) (lf 13691543568))) (node (node (node (lf 1597587) (lf 109964249923656) (lf 1597587) (lf 1597587)) (node (lf 7852236821) (lf 1008916274136809536) (lf 7852236821) (lf 7852236821)) (node (lf 68725718605853) (lf 7453151215494289850380) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 7969903270327254335548) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 123151745138704) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 1671280) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 801722104512135188) (lf 7047258149) (lf 7047258149)) (lf 3440955)) (node (node (lf 10537361547) (lf 100065759117336) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 972882532268441612) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8657969257) (lf 6979780644) (lf 8657969257) (lf 8657969257)) (lf 3309929)) (node (node (lf 6510092321) (lf 10469900316) (lf 6510092321) (lf 6510092321)) (node (lf 1089988771729391762) (lf 6980100152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 882803388063350834) (lf 2056315) (lf 2056315)) (lf 981874339165716504))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (node (lf 135252682399894) (lf 16643981376) (lf 135252682399894) (lf 135252682399894)) (node (lf 1008927827197264028) (lf 990868890009763852) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304157634784) (lf 1062957271447568452) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14161436819) (lf 117653516058640) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 123159127523406) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 7969840197942238478356) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 8043681219631762702360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 972858889748545556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251)) (node (node (lf 10847144912192639614982) (lf 14630469678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798001593970114710) (lf 945863680263340100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 9002893911361545863218) (lf 70926889492541) (lf 70926889492541)) (lf 1008895937198424092))) (node (node (node (lf 2885787659) (lf 1117012565295038554) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665770) (lf 113263120072776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345474265) (lf 7231970430594467725324) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457297) (lf 9003074078436385194076) (lf 3457297) (lf 3457297))) (node (node (lf 5838675991) (lf 119860458373136) (lf 5838675991) (lf 5838675991)) (node (lf 98531217785703672605851654) (lf 15033303136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 972858890352525332) (lf 16846266603) (lf 16846266603)) (lf 3260753)) (node (node (lf 8117414157133615939724) (lf 8043744270026546003992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 118760074313764) (lf 1695823) (lf 1695823)) (node (lf 7986896951) (lf 1099008059235991588) (lf 7986896951) (lf 7986896951)) (lf 10939293712)) (node (node (lf 25841409253391) (lf 13691699254) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509721) (lf 1098987173548294214) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224653533) (lf 972885277557686328) (lf 141304224653533) (lf 141304224653533)) (lf 1008913531129298998)))) (node (node (node (node (lf 1138821) (lf 119857706909760) (lf 1138821) (lf 1138821)) (node (lf 7852236851) (lf 113262180548666) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 1098999268176199772) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 1062970465587003448) (lf 909407) (lf 909407))) (node (node (lf 112710479093899) (lf 83570400100368) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362575901) (lf 9298167929425630068808) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1098959680723779604) (lf 1876131) (lf 1876131)) (lf 3309863)) (node (node (lf 14563877015) (lf 1117015860944044048) (lf 14563877015) (lf 14563877015)) (node (lf 7047028807) (lf 12818645087) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 882803388063301668) (lf 15906676941) (lf 15906676941)) (lf 3440993)) (node (node (lf 1564823) (lf 1134992876326354972) (lf 1564823) (lf 1564823)) (node (lf 1513271053890732104) (lf 972882534818578482) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 113643749955258445950812216) (lf 7231925411090868355114) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119857706909712))) (node (node (node (lf 2483134469) (lf 123158993854560) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796967) (lf 1671232) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 666609717644263436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 9002983988851651575868) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224996691971784716) (lf 963870381587218448) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705601592) (lf 1008923977966157910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 882786895388934164) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 14698111123) (lf 9150404799263056248856) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 1062926485121916940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 891816085010481188) (lf 7852679219) (lf 7852679219)) (lf 3244397)) (node (node (lf 123156108116120) (lf 981870488190664732) (lf 123156108116120) (lf 123156108116120)) (node (lf 48934106488855) (lf 882810542942093372) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 990889780730855474) (lf 8255135803) (lf 8255135803)) (lf 1116999920173121560))) (node (node (node (lf 1630343) (lf 1597552) (lf 1630343) (lf 1630343)) (node (lf 35737953558553) (lf 1117012562409111616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 801717703244398604) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 8117540278809540624454) (lf 3227907) (lf 3227907))) (node (node (lf 1677893637) (lf 136347495432208) (lf 1677893637) (lf 1677893637)) (node (lf 11953940559313576148996) (lf 981897975981359182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 9002857866071852417044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227975)) (node (node (lf 121506572230805) (lf 13691453464) (lf 121506572230805) (lf 121506572230805)) (node (lf 130306960629963) (lf 1062930883168428052) (lf 130306960629963) (lf 130306960629963)) (node (lf 8389566565) (lf 1098987168514752548) (lf 8389566565) (lf 8389566565)) (lf 3187075)) (node (node (lf 12550758539) (lf 16912449582) (lf 12550758539) (lf 12550758539)) (node (lf 53332287348761) (lf 107764958167108) (lf 53332287348761) (lf 53332287348761)) (node (lf 68726792364093) (lf 990889781536456754) (lf 68726792364093) (lf 68726792364093)) (lf 1134996726765027356))) (node (node (node (lf 9597722763) (lf 123158389456992) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648923) (lf 9298086864632337252424) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714764448) (lf 972854492306014220) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490073)) (node (node (lf 12282175639) (lf 13825064976) (lf 12282175639) (lf 12282175639)) (node (lf 113812943986823) (lf 16912449648) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 1098959680724336660) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 270351) (lf 9150566928849641881624) (lf 270351) (lf 270351)) (node (lf 131405532717199) (lf 6979837988) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 103358120001574) (lf 16712130791) (lf 16712130791)) (lf 13691543619)) (node (node (lf 1466419) (lf 12214730806) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 972888576562495562) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664395965) (lf 1098986069003108408) (lf 139104664395965) (lf 139104664395965)) (lf 1135007172595253302)))) (node (node (node (node (lf 1138823) (lf 138549404860480) (lf 1138823) (lf 1138823)) (node (lf 4094107685) (lf 8043744288718243676218) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 1099008064269221996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1099008059235991608) (lf 2105583) (lf 2105583))) (node (node (lf 13758472325) (lf 900805692213133328) (lf 13758472325) (lf 13758472325)) (node (lf 12685107357) (lf 13826097230) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 765693304271880212) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 14563942553) (lf 1135043453861691408) (lf 14563942553) (lf 14563942553)) (node (lf 57730333745221) (lf 765688908842614796) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210991) (lf 1062947375842476068) (lf 7584210991) (lf 7584210991)) (lf 3228003)) (node (node (lf 2214830097) (lf 9150485866255372320796) (lf 2214830097) (lf 2214830097)) (node (lf 12470512451469747699730) (lf 1098983324385181746) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554777) (lf 972870983906426922) (lf 136905775554777) (lf 136905775554777)) (lf 13087146000))) (node (node (node (lf 4630814725) (lf 138552156643452) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258023) (lf 136353133035584) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766861) (lf 801717702841630732) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034785) (lf 891820485338775620) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 102258876825616) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 119860458553434) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 972858889278521364) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 8043618171440365453450) (lf 927825091357048856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314784459) (lf 860285395295158292) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 1062952873400696868) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 352291) (lf 112162400288814) (lf 352291) (lf 352291)) (node (lf 135804250415303) (lf 945859282216828988) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 7231970451485188653106) (lf 16980598971) (lf 16980598971)) (lf 89620667170844))) (node (node (node (lf 1646727) (lf 981902377450422358) (lf 1646727) (lf 1646727)) (node (lf 8120705081) (lf 136347495825472) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 882782497342423052) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 972888577166475338) (lf 3318163) (lf 3318163))) (node (node (lf 702645114753925252) (lf 13422362640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026932878649893058) (lf 119861129461846) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196226605860028488) (lf 882786897804951572) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162443)) (node (node (lf 121506840682645) (lf 113259898847256) (lf 121506840682645) (lf 121506840682645)) (node (lf 130305886822541) (lf 12818251812) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135043461982863588) (lf 990910671452045348) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479)) (node (node (lf 1548459) (lf 12214337590) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 1098986074036666436) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105067245805) (lf 882808885621522488) (lf 139105067245805) (lf 139105067245805)) (lf 100066497396790))) (node (node (node (lf 13624270987) (lf 136352529055856) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 13422690376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 81366410887188) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 12282159239) (lf 14362001424) (lf 12282159239) (lf 12282159239)) (node (lf 118211393151111) (lf 9150566962934502342742) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 107756703236132) (lf 68727060930667) (lf 68727060930667)) (lf 3227993)) (node (node (lf 778267) (lf 10469359644) (lf 778267) (lf 778267)) (node (lf 1071978770998050958) (lf 129749620613156) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 6979780646) (lf 16577880247) (lf 16577880247)) (lf 107212584452112)) (node (node (lf 133603213598867) (lf 9150566945342316298294) (lf 133603213598867) (lf 133603213598867)) (node (lf 1117015867454570696) (lf 990907373118521426) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445872513900345000124) (lf 972888576092618808) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 981894680869027912) (lf 1204363) (lf 1204363)) (node (lf 7852204069) (lf 1135009369001164858) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 666609714423037964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8707746011679214305340) (lf 2056383) (lf 2056383))) (node (node (lf 3154255887) (lf 85769423388688) (lf 3154255887) (lf 3154255887)) (node (lf 138551150198940) (lf 1135020369486250062) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 801722101290909716) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 6107144219) (lf 10200924184) (lf 6107144219) (lf 6107144219)) (node (lf 14564270279) (lf 882782499154460684) (lf 14564270279) (lf 14564270279)) (node (lf 131407344877774) (lf 108856349229092) (lf 131407344877774) (lf 131407344877774)) (lf 3178857)) (node (node (lf 4362346521) (lf 113260167282716) (lf 4362346521) (lf 4362346521)) (node (lf 120410953375891) (lf 118760074313784) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284696) (lf 7231970447087142141994) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 89620398735384))) (node (node (node (lf 10000375941) (lf 113262784806990) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418967) (lf 14362001472) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890863261) (lf 891789696731217932) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657838145) (lf 7969939303522319876164) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161191059) (lf 1135009369000722448) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 1135030265090900064) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1098959680723943444) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 51129237020685) (lf 83570400428056) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478226456770) (lf 882786897200971796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 972885277557686308) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 1315106069256880132) (lf 1008916274136809518) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798002144061571270) (lf 1062952873400983612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 846774593460338738) (lf 16846250171) (lf 16846250171)) (lf 10940022812))) (node (node (node (lf 1646745) (lf 117658683834454) (lf 1646745) (lf 1646745)) (node (lf 33539064487979) (lf 1008918480139583560) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 990868890009927692) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 9003002018643323879512) (lf 3244301) (lf 3244301))) (node (node (lf 85772108734596) (lf 1117002666804314128) (lf 85772108734596) (lf 85772108734596)) (node (lf 1026932878448541828) (lf 123159932829786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 891794097059708948) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 121508719730829) (lf 123155503644696) (lf 121508719730829) (lf 121508719730829)) (node (lf 1062962225558880396) (lf 107758515421220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 138555110105316) (lf 120953259130916) (lf 138555110105316) (lf 138555110105316)) (lf 3383707)) (node (node (lf 1941693) (lf 1116992771199598646) (lf 1941693) (lf 1941693)) (node (lf 12691900407449987498056) (lf 972886377539240006) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139105067180221) (lf 1062952873400696888) (lf 139105067180221) (lf 139105067180221)) (lf 13087719478))) (node (node (node (lf 7453250302387237781643) (lf 702645106632753168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 8265105225299742343240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 882786895388770324) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 1253401) (lf 16643981328) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 1008926170815397978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441600868458) (lf 93462246801444) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3539291)) (node (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 5302198289) (lf 134148203995174) (lf 5302198289) (lf 5302198289)) (node (lf 9150697582724241866934) (lf 972880879511109670) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603152)) (node (node (lf 1089973376418857106) (lf 900822184887844922) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1117015867454455960) (lf 118760074444888) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1056891) (lf 972892974139195448) (lf 1056891) (lf 1056891)) (lf 102265521045562))))))
set_option maxRecDepth 524288 in
private def p23744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11741e343c588ba0f121e1c45d078509061558240848b0aac1224201837a08020fdc1bd03f507fe0de81fe83ab06ec0ea430385820c0a17fc2c105fd0bee16082fa85fb0b0417e434385860d0a1a2c2c306890ea616283a8877f11741df43c188ba0f02238c45908e1107e22d841e8837116c20d441988b6106220ec45b083939fe1618e7e88df1164237446d88b211b2239c45908e53aae22e8eaa890706f42414ebf85563afa789c0431d193c460ae80d88cdb1d1c3364f0f8926155a350c7470d413c360948160859f0adc1674f0b855615cc07782449e13114431f84649cf704c473d43a7858a0e9a783c199050a04740a346778d7a19da77ec1a71df93c162db827885bb00f416e4f03855603bc12047458e8e1d12780c6150c3617ca1d3c545074d3bfe093808d02c10bc622e857905e20f121d3c0c7074d3bf6228863f08ca16941594ead80823ab213dc2a904f50b7e1a482de9df702fc1d44ef9858a02fc1d3471d8b6e09ea32cc2c5074d14c604f81ec898313042988237090a071c32c871c84fb0aa413e4ef7855216dc13e4ef58252059a779c4a509a50b2e15b82ca9de306dc03381cc9ddf0f7453f4eed87aa0f3c1e98a8c9dd7186c30985a29dd318bc2e94ee781e20f0a34ac2bb09c61a547704ee580620b42771c2a90a6e14ec13c4ee1836e01b40e642d189560b4276fc4ab09c20adc0db80670062073475e82d08d8f1c243634edd8bde156276dc517054e027c0f54ed58c660ac2166c2b709560b32767c4a90b961402762c7110c8218a2760cec1096212b47254ec19a8a12a46a34ebb893a1544289423b854a08ea6ffc3cf129d0d0603983409ae704ac093834091c70e341c088e28e1b1ac434bc75f0d2d19ce38687570ce51c462d985b109391a4e275851e8d1b16d421d85f88caf01cc1a2464b88760a742fd45a58d72168638987108a5f16bc09182688907151406381fc82d714d424e856f0ab505a60b4817f02d512062428ed50a0111f6261804905d1008e0118e0685b3169430a85a0859339cc23c81bf8c9a1a12011cec51c16123c246848b090e2e7c0df8017003e018c011847d08fe120c296852f1bfe36b41648de71a460b646fb807d00e6365c62e802f1d821a04325868d0d26073412e8d73040208b40e380491be20c7418083bd0776091a16cc1bf0592379c25b8e091d8a382c011852d1bfe120423f8063003e127c246848b07521004292832d1d1e13f2164c023090211fc24f831505b20b2475d8e088047008c70482d9893e12dc6f38eb71d661b1c32b86891a463b3c73940239a4613d40df8ec5093e06cc25d82d90576137c011831d1be2149425e84fd1db3121476ac72b0e9e1c52011c4df00450b666fb8d73037e01cc62e802f00fa365c27084f51d8a12ec0d98017001e127c2468487097e39cc340864b0e2a121415c8df1063a0bfc19a82d8837f3b1470581bf1daa348a76bc4df09f93b56247848d0452084c65b8dad007602f40144ed3856e0b42768c4e109f93b360d48118837f06fc691802f18ba3b340ee8dd89d9f12dc69180371bcd3b367628e0b044a348a397c2cd0a021c86361864d8e7e1cba0dfc64d1a4635cc0da849f037d19360278df10d12195c36382b9093e193470484b71bce0c2c166464d809e37c424f830f0d061934390804f1be212f429284d09d8b3b1469184b91bce00dc7604ebd9d7a1a4a765c72b09f93b2636386571d8f1a247394ec58d12195c3638d230972379c01b82b7093e0b3425c8ec39d6e379a760c49f1ce53afe2be80fb04891b5e36b8ebd8e9e1afa75dc6c30ca319443978eb98a4a13f275bc3151c0d008e25b8e091c0e127c24380630576149401184fd1d1e0caa011c023002e0d9c1b482ff1be13ad636b874f0d013ace15b82c89d63044408581929d5f12bc01a82d09d5b0d5416f4eab8afa03ec1e14ea9833605f423286790ebe1c2a753c6d70e9e196a751c1070b26140e33787130e95037e2da841a81b3037c00880d888eb116423a44ff85863a8a23cc50308f213fa752c4df0a013a8e278807d06853a7623d84d09d2702ec05c81929d073a7434645fd857e0b622fdc5fb0c2617f2348c1bd1d05001600280031d250dde22f83768cb31964348468f8d1e1b4e38486d29d431d3c36b4e9f857e0b7a365c64b0d953a763a7871e9d1b0afc7464e9b8e9e1a4a377c6cd0db1194e32986ee9d3300140008e97897a0b9a74ac64d0e411b3632686cc9d27137c19546df857e0b7234ac32b0dbe1a52748c5011d1f1b5c3a7872a9d1b12e416f4e8b817a037236fc6570dbd3a263a7868c8ccf1cec3334e8781ea03e40144e8581ee03cc01449df81da03ac01449418b6a04ac20d492f88b60cc41bb42b385420aca2afc07503a915662af848b0ab12486497894104b209344904941925e277c1258940925f095c1248255125d3a0e05e853b03f93a060c0818702cd39fe093812b068939f60c1818902cd39de70882251a4939d618c8e1c9ce706cc0df4dc39cea39cc73b8d39040a370a73dc6190c26073c13e4e759cea086c10182171a3139e630c8613025209ea73bc209043e3432739ce731ceb39d410782251a1539d6695820b1b6939ce68d8da504263782738cddd0a4a377a469ca5f071a234a736c0411cd939be24d849900ae01740144e6d869a0b7a735c1a70561) (q (ReplayFast.packedGroup 6 0x3f9630c86230b393f8e29c8efa9fc30a443844fdf854616ac38b4fa7830606247d34fdd85160a444ff469f850e03a42b581f1049208ec384869f0d613f6e35d861091ab3f6c46a8a69070a236a46ac38d070223527edc8dd14d60e0c5454fd9806e3b267648eb29faf0e841e34f618a863d827eac5ab0ba9162e2b183d10b153f4e0c3841e8b3f19142cf4fc18c8a3f027e8c1ad1eef190c7bb4e979d2e0ad27e7c11d1f9b16ac1344fcb887a190c28882990bf13f060d58470847b15ac074823c8e371a8435346a58d4a1c6a777c42715d519ce33984649ddb3bb470985871cd13bb62c185891c2d2bf61ea8ad892d32bf44b9894907a225a257eceed1dde2bf24b5cfc112c525164a283d912d53f2607d83c6928b3f2454183db12893f261e683cf129925ae1eb83cb12d53f1e2b1858e9f8b04940b04fc387b229e27e0c3d7128528662d585a914312b560cf82910c6609541584a6d855204a40c948f5886a11ca37fc12904f91bee37d86ff15220e1453646ff86fe0e2c56a46fb922623d41be88de881704ac19b841c876316a431f812308161bfc37d86bb0d5a1d4c35e852f0412174a170c18905c20db41d8839308312b4e5698b0712260e0c56a4ad39f820e341c28ad29f83243c1c088f49e3b049c0538f1c9f3303a47cc4fbf871a2a327decfa11b853eee02180da9f0f3e1c1674ef785363bda735c1a71cd53ede7db88ec9f7304a438e4fb7957a0e345604fb5849222d27d9c53b0ab5110622081ab1de93ec60d18edb0c7a1a5c35882b49f5f03340ca81469f5b00ec0304fab81e609027d4c099052e3bd27d3c09902c13e960f8852e9f4707c41344fa1817a07e27cfc0fb07893e7607883c49f370b1416184189f3315ac11d4f97803203527cac3311f27184c30b8f91883a3e3e0c483768cef19dc0a44f8d81e21d427c5c18908391976366865c9f13198c3644f8789a63e1674a86c09f0700ec06d4f8180761d5c0144f7f807a17f27bec66d0d6a0ad2790c5b51e410bbe17783749ef7122424b855a9edb073c7b64f7985d60c8a7bbc43d08e53dd624486569ee70acc0a48f718cea1ae27b7c69508153db60f980289ed7049409380289def04a477b4f698c2a186c2fc4f678cc61cd27b2c1d503c93d8e2ba86289ec314fc3144f5f8a3207aa7aec4d31eb73a543414f59806202227abc04f00c13d562df827c9ea716d421985f89e5b0a4c7964f5183923b6a7a7c4b90dbd3d363198f4b856617547a4c7370d653d1e06980d100513cae3218f2a9e8b3a543964f43808217f27a0c1ad08e13cfe1588f3d8ec2041a79dce85048d3ce62e0841e8eb703bc12246778cee1d6a79bc1230b5e09aa79ac0ef048d3cce25b82d69e633a5c1594f2f81ce041a796c63305653cae0d5844108e53ca60d5843f08e53c9e095841c9e4b047c2138f238b52102a790c33108393c7e0df85009e3b0cd403f4f1b826a170420e4f1985d60de476ac62107893aee0cc8ea98c7a0aca74bc6690d7139ae31f82b28ce719cc0a4476583be1d8e0ee83648e7b1aec39e47618cde1ae23afc6530d891d761b2835f066211223abc04b009a064a005c00b0cf91d560be87188ea30bac1e2474f8c6210a42324747818e15140ff473f801a006406e473b8ba612a42ea472f896a3aea389c4511d51130615b872e836b06d4260469580da1a5216fc2c305bd14c615385308e130a8476a42d1856e0b4237ec2b91d2d0ad615082b483d70a9c0f541cd836e0732197c2bb065d0b8e15c82e285d30ae4174423d854a08f20e3c1b5038d07160da81c483db0a9c0f6432b85760caa133c2a304cd1af61508e6a85630a8415842af85420aba156c2a105590e5e15e839685cb0ae417242e785720b9a1cac2bd07290e6e15e839a880f114c203440b88a6102a35dc6bd0d751ab635e86ac8d371af434d417d8e2605f233ac7130ce91abe38986fc8cd31c4c334466f8e2619ba345c6af0d15198e357866280171c2400547058e121c12374c7090dd1198638486608e731cec39c46998e761a6234ec7470d391cde3ab87548d4b1d5c35247178ebe1c5a32ac75f0ca91bee3af86fa8de31d7c37846a38ebe1a8a34fc75f0d3d1c0e39b87028df31cdc37c47018e7e1c02372c73f0dc91b6e39f86da8cbf1cfc32f46f58ea21bd2371c7510dc519fe3a7867e8c931d3c32446eb8e9e1baa308c7650c211c6e3b086108e331d8c30847178eba1842242c71909091c5638b84848cff1c54242467d8e3612120bec67f02f919ee33e817c8cf319ec0be46558cf205f2005c6550015193e327800a8c9319240054f1786ca0d1278ac0431d3d09a6151826884d70a8c135440d88a61032204c45308110ec622a83b086530aec194432d85760cb2193c2bb064d0e6615e839888cb11442324f09834e3c22782c2a91e090b7615f82dc81bf116c06f4ead857e3ab2773c45d1dcd1c76154871c9df70b1477d4ee189c63b826b9c2c31ae50d0616183408caf0b0c32b4eaf856e3aba297c2a30a5d11f615c847c928310ec4a04e6d858639b216dc2bf05b5105e22d841685af0afc16b434785860d1a19fc2c3067d0dd622f837486e7117c1b9437988be0de2121c2ab0485091e1558246874b0b141d2427f855209fa13cc2a904f109de15482768abf06ec2af41f9837a07e20fec1bd03f90c061608300878f) (ReplayFast.packedGroup 6 0x295a886c3d112b53cfe0cf8f3e9a9f0d542fe4d119a9e320410a8d10a21700f40305109809a0f1a883c4370be544168808aeca207413c2c9510192c20f6c57350ff8a962bba87ec05307720c02137c26f03fd25ae7e1896aa1f716a438b50f3801e43ca87cc3e71f3943de05e81fc8b4b3c242d286bca1eb1614731408b8aca164a043c08b0006021a879c01700c143c602782fea0eb41d41674125824a03221d8c2910761130625584c0a1a7068c8694b1983c62c6282fc4ad20bd43be0179066a14f019c8534eb989423ae2865c19b219541ce25f9072a08b128482250ed89563a92875c4a120bd3bbe2128eee9f870f6c7e14fd7896643aa7e7c0f7048d3f2e2ba8fd69e5b0a347e74f218b6e3f2a47ac1ab11e9102e21c840a9dcb06647964941886e3c8215bc2b71dc91af631f86bc88b7116c4a050eb806e0b3a874c30f062a34ea873c40f0689439674980dca1c70cd40538374a1c300ec08a80da9f3f00ec25c831d0dbd23562be8f9e86f70dec46a50df8256106a86ec1ab08dd2b462dc8ad0a1b7014c17e50d9830e06040b14ad182560e7421c841a86f70dec478c8f106fe0e2c56848f186f623c41be890c91e713ac1a3437b87120e1c1bd88f2a1af01440c950d5a1aa0e241c388eaa1ab23a41c58abaa1a70ab438685309ca70c1c18a8e52a1a34344109821119c1434665182291b91433e8678dd30452329a867c213042233ba866cf6103fd040e0cf8102a1971094232487f8332068c0cf887e8ddb1c0437650c99312033449c50c789e201f4221843b0689431628d849ca18710c41988f9508e605fc0c1841d0c3a0dda860c6170c3a17ca85fc6410b3542f60cd8148a17709441278972a173109447c50b794e20f3c53a49ab93562692845cac921162b9a84dc05f07ed1ca684d8728a16b0c1436f50b38d86193427d50b1817a42be01f80daa00712dc0209002a15b010436f50ab8e3e1332854c36914d52c1658289b4a14f050c044509f88522b7a328c4e1094e194484f4b05960a1094584509f805e427a852c0bd01a9428e1b4908c9f133e2404450a186d21cac750905ca13f128473946ef861e1bba84ec4bf09a1426e2539028a13300bc8365097834e18fc15a85a51e1142561c68385158d424e0178e72a12314ec847c0bd03fd423602484c305cd402e02084b72015422632786db20b92bf61ed8afc88bf173c280445988b2117c8448ac715ce0e1447d5089a1120e04845c38311f9422622f8ac9071a23ba843c353096e3c52842c07d09e20d1a841c53b03fd420605e80da92cb257c21189649ebf02947af46f58dea1b02352c5af0d4a3e9283fc63d055d41f602782fc935726ac21189a2a0f7170409a827c9e9718cc2d48f4aa0f30a0c10a852ea0ef3acc83acf8509a141ce18b84a52085071602481c4a03f01a426f901e9d8f198476342c98b920b22838c58307bd41be2da8416a0db129c739506b929e0f6c552506989e20d12833c4a1208a3d6c739408580d20212832c44502561132831c445089a04ac20f506187fe15c41fc505f89be3ae282ec06909be0caa7e4c57d1f91416e02783029d2301a426f8e910655110614d8440a0b3073c098827696332c641028b1aa0af04541ff4b378562413c2c74b11966e2cd40f181dd163208445884f739e5a19543584bff83323dca59dc4b3006e39ca59bcb3503c62cdc5c4821116751c665ff8718a0ab17ac829c4b50ab92cde59a81e30446082c59b505189c214027fcc4b51ff1413e35d874c966b078c59a8b56a02b0d4480a504d8c722f5e2c7874d0d760ad25e7c63905692cd65aa8b1304062cd20f1cbcf17ae078c5894eaf851a280259ac1dd16b1078e5ae82a9055607e47d081fb003e2cd424b853b03aa2de45a9904d209e0a7c0af81e31d5e2dac2e48b74a09f2de45ae8b350b863abe0f18b7509c23abc3998500a09b2de459a822716b12f5e5e78b5d094a2dc25e7cbcf17ad3abe3638eaea0970aac1548fa0a0930c541674bd797ae411e01b8e730d121b1c7694bd783de0aa41558b3d9f422f5c1148b3c837f06fc27e5045897a149418784d0a087162426946ef86d200143778e98a08312f4268503f89c240f625084bd061e14942688f4509f940ee377832aa073097c5c046d393a2094c515467d8da619f25e7cbcf094e12945ae4bcf979e12cc5b850378922144a81ac4b50aaa125c2894557892e155a819cf891ff940c6006801901b52f5e15482ab17ae3ffc5c5502f81ba0a742ae502d80ce0212815ce9509a140a63458e72a04f13c403e81d4a04b138c19550238ca61b425ffc457014a05f2440c88104a2220a5cfcb9f2046301c2c28bfea04716242c38c12973f2e7c5d285831755408618e82dca03f1a0434486851d421984326832b010a0e1427e501d9ee2051a80dc06920331a243308088a02f12f41715015881e195a809c3b32023013c180500f80da138c19646518ca21a12806c4b91d59402e1ab8e9ea01314e42aa500789d2144a802c0411d3d197e32f8084a0070d5c16d500194ae094c4ee4fff8a7607ea7fec06701113fee2708ef08cbf197c3424ff98a7217ac2ae44cf89fa11ec2674ff7896e0d4c16b4ff589720b727f9c59d1fd2168a779c30b097a3bca7f8c3b31df13fbe29980b7072d3fb630c86230b453fae05f80da9fd312e47f3c32105b9))) (q (ReplayFast.packedGroup 6 0x18a2538c5750c5215041e34a599556152c5544a078dca1b0a48bc5370a6a18a22dfc5b704fd13c632b85bf09e209f22b6c56f0ada127248ac5f511bb141c8ac48d18ac60f542c948c78ae222e61758751116f06341bc4085810a3a9c82e4107833a041a455c6410be5228e1498bfe87470e8c20f47438c8a0fbc23640f9890e122c07c8ce70752006417f4741898e18a2315c36106ba162e25b86de89970fc423744418c8a0fcc23842af88062a1a045c1ab087e022c237412785160a44500408b813210fc0d5808b0c86110414e85110bf2059c2d981271ec9022e1f883e707e60f2421f81ab08e618547d482af09960a04455858b11a2245479a808a8b23068c159458b94f60e2c57744cb87e20fcc45583f30ab20fc4265858b14f5132e50f8a5921fe132a2c5c3f30ab20e2c46888bf22ae132e12b82831bc10abe21f81ab1f5211cc31583f107ce0f2450388a3055e0e2c8d38fe115b50abe47e82af05160a4445b42af8a96132c2c588c704ae1644157458b8a96132c2c5874d0d761d0448b88b68e83152c265858b0e861cdc2d587410a461742451c43f03563ea4239862b11ba3f7453888c111b222e445182a104ae11542b185ab0a2e3f6c1574a7194e23f845114a07887e06ac7d484730c2a0fc41f383f3150228ac46f8a83140e068c34f8f3513c92a061f98aed071623fa48bc257055d22ae48b8a9507162c2a045c6351f6a0abc35a86a10e8a022c26588d9115622e42b180e903e208ea46eca29150223747f08a929e63068c79880aea357121c8d1d1a306e546a629c83a4a34f288c1c58a44a34b10fc86e51a3860201441bb5103a2060ad28d0c29d233f14442fd519d808617f219fc4ef067d45b635a86b10d421a8c8b6823aa33706b41f9914d8c8a11d24dac2871369287650e914ca33318ec3188a58a32f2bfc5848427136146565478a27052626528c9d10d1bd60c1c6f9517f896645fa8aec19d22b946462569092a25716d4895518f8afa03ea7e5c0f51f95102e2de840a9f730a6c7dc5109809e44228c6c63708c9462e3908eb28e7b2bf439e8ae884e729d453c83cd14e104de03c8273018a04da8c4ce2b062a386a88ed11d15cd189601d8624a30f0c1c18a8e24a30b12dc16e4761820e1d84156518387a22b6a88ed11d12c1365626f84e11b29345612f8d14a04b01b48125181894e39a28bfc4ab094a358a492c4a7095a12cc72348cf84a224922a2c545119d45f671c908d1b0945ee38f90449f8712ac7604a05940a3f0a8bcc25b12a145de2128aa293ab094c4ea510d862a0c3c6f14fc39286443453c4ec7894e3b1a4b5c96b1f86257a8bac63d05693f662598fd8a28327e412789708e7b2b741e789628a5318f4294873d1d5142ee31c85810aca42ec5eb4afd95fa45044af5173899614a250eca1d050e0a4c4c04a1d943a0a144d951718b52047c2138408a2df224c468516d82e609a22c8d04f0b2145ae14a88d0a2d31d1c7e451678092071a8b2c5110bf1224e4498895051a22da8b1c18108e1263e144828b131d224e143829311253f862a5862d0346095c7f0904f1f8d45861f38118a2bf0f1c1fe515d833e065444a515b995a36941088d1aa2b3143424e4f8d87d63e32888c2591265233e06383a89123224446782591105224612a825711213ed67da9111119d3ed612b8fb4a22f445c23a48b5871a28d2454c03900c1220645a888104b6094c45448b5919e224412788b4a2af152c480515585220a3c450474188aa1d02457c1ab08e9022e2c9808b0ac622ba7e1c0ff12d63f0c1ee8a74a2a7004c010809aa2a30604123514f871a2382898c61d0c4244c2615cc87005e30aa6e7cdf11c0e0c2c6f34ceb99d6357c1088dce8e83158c2a58fdf0e82162a8a6c98b14060a3452a514b817e035a4bec28712f9452629d81fca24b24b4128893ea0034494800510d87aa29c2502ca0507a60f7456e4a05a21a258a276c4ed03a926362128a7289d7121c275496994b226341468a04928b25144b449e381ce03944f1498585060a3c1488984a28f095c4f244eb8912147a1a1c4eb06854516038806f0325450e0f88f98a2830f344ad4fc39f862ba272fc5851cbd25e60668978a0b7416c191513f8926125c28f513d83020f0a89dc2eb077d44e60de82428ea73f7c2d5828d0ea6174a862c51d2189189631386251d26035a87cd0f121f144de01f80d681f30f0c1df80f905fd165616282c1077d16462ca86010b2144d60cd889499cf0f1467383bea267196420f5131883e061c1e34f3f81ce3cfa897c54b1399099e2d582669ca71d1439b854b225d3926350823a9c77394c724830f1c7544ae21d8f26854b114c1525123803e006405550d1819a269a352c6170c42448a152c2a50d49433e86790d122563592897c5d10c0a163a896c04f06e944ae10a82291a2944a61838d42a24f05fc20d512584b6093c4fe512387de166a673c0f5075133766698cdd0616339a890c41d082e04bc32c511f9df63b9a868d0cf191534468688d10a23b0f3c56d45c58b8a1c5a281c1070a06163a07dc0fb048d446e1f285a2a233006403041c58986071288bc181078944560c0847484df03141374ec7805e3b1c8164eb5805e3b1c0434101819a04020b6ceb5065904260198e72820b04240b68104a227107c2245111849a22a2887c93f04b2) (q (ReplayFast.packedGroup 6 0x1c1455c8a5f086a2972382cb2f02723034849845308a21a24382842c8dcf0c6c29284b716ee2c5409c845308a20c745f28b330da21c0c5a78b4c863712dc24f845708a21b9c1c786e10dd21b2c3938b33165a2f9418d8c050b06135a5a7c225177e08a40ae8b4e8dcf3dfc58a8139096e127c22b845308a20b4c1c78ab90dce1c0c5968b4d885a303258ac4b708ae11445a68b77162a14941c786e10dce1b2c75087031666281c5b08b63063a29841a48b7f16d92e1625e8b330b062dce36590aa969b127c59684b70452084c5a78bbd17292cb622b84510a4a0e3c37186e90e5a1c9c27e847908f6152c266406382f60f840318b2d096e2dcc5c2822904262d345c98bbd80863a2a5c2cc11170a2ef46054bf1863a17f25dec229044a2d340ae8bbc970b04e4017845308a2172421787070cc63ff41128b8503ae2ef2398c73116e52afe34591909573114c2288439087e2a12398c21f174d018e0bd84b71822127c1f0806306aa0d346058bf10b922d44750872b1d49018e0bd84b71822127c1f0806302722ae43988c0a9573114c228815f18322ef42e58ab9086a2afa398c45308a2172421787030e62076428084e11709018e0bd8041096e30441f0845708a6026c031807317e2137c1978ea10e563b3c0ee8bbc9da700ec51cc11500c105ee0bd83e1147212ea604c45508a241c2592c4e11e3d2a663328a5b07c62a9251ccb5f044a0d660ef8bb085cb115c2288525071e1b9c3818b7e82f70f84604848b093e0b940bd835907223acc35f8a390dd60e5235bc6b70dc61b047594a398d7e1b0436586e316661adc5fd8be5180a0ecc1d286f588ae1154332835b06622b0a35bc45708a214941c743599812127c75986bf0d962ccc1ac466783c22c521accc0908a611441ac8b6117c23f5c3628703085617342eac1df17650d6624f8c0907221754333832906b200dc3af81e116490d661ac8b648ccf0784594466588aa2a822eac49f18120e44018875f07be0ca45b2822503be2eda1efcb69044a077c5dd43298766122c243865900320c7c180417b85ca0f84604848b093e05ec194803107221d7c16786bf0d963a845998a0716ca2d845b18b69081e0ecc1d2432987c2302424f832906b30e5432986c51d650ca61f08c0905ca05ec58a8489093e115c22984bb06b22d9480a8b6307222da41ef8b6116661b3c36586db0d7e0ca400182ce87bf11541d98aa08723115422885831d661bd41ef417b85ca0f8460484bb153210841c8850f09ea18240b8817b0c06143405782250cca199c39b86b70baa0acc51c4c1988a6114421d8f2b15692a6624f8c09006e1d7c16786bf0d963a845998225140e2a640ef8bb495330d3c0ef845708a611545db8bb3081e297454c82eb1559281e22b8453140d0b961f08c0905c92c3e22b845308aa11445398ac515ae2b7c17583e306450b965b98fd70d7e1b2c22b845504522d345878045009e0b945f14b0f893e00dc3af8bf9017e00ec5878fd70d8a1c0c35f8ea1091e123422b8453089e114460c80291816018c1948bf100f601dc2168eb10272452a60cc48f091a122c22b8453007602fc77d8029081e018c1948bf08ebf0b3c3af839588a6115429683949813127c243845308aa0c14604831506260c1c6008be3009e40441d98bf90a5a0e5432986c5183204545a68221174d3066030802b1da53026182848717a20c3c18c8bc31792013c8088c0900c2305601d8b3f04522d7a604c45107da0f9c5cd858515d12fce01c91568ddb114c22a852d16fe1bb41ca4b7f88a611445bf4be980e600a25ecc52d08a611548c886810dd60e525d6c0711d6222a25a0c229168202fc8704b7f8b9210aa5bdc06f00e60dda5a8c45708a6137c1934b3388ae115480b43e1975a0f845a8821d16f5281e03483288d0f1a1c73943e1982a0f845ec8a0717e642d4370845708a22ccc60c852516fe30241c74b3387c22f645038bf308ae114c22a84b720163024599806906521b6481086cd202e2fa285ac45708a63a84193832909be01a460c900b166530261f08bd9008642d25bfca0717e60f845ec845708a612dc60c84df064e2b3e750872b21d5281e1f08bd90086281c8438349183246745bf8b7b0d0646448ac8b32940f0f845ec804308a6281c60c8acf233a30542928321154611446048abaa34302fc0144acf940e2b3c1988c19182a149422b8ac8981311b475390dd08de184c8a59126959f0f845ec804308a611546048acf08da3a9c86e846f0c2a452c0c083c315ad2b3e5038c1908ae114c60a8525159e281c60c8c150a4a3024229845515ea281c60c83e117b23054292804307c60f9c8d082f700c146862298be9061e2a1a604ca071832114c2288c150a4a2bfa5bfc30508ae1144371838f0a4a3052503c3e117b2010c25b834b1d3d0e4622b845107210f861f0831518290f8601d8b7b08aa11447eb86bf0d8a1b0436586f91d2a281c07f8115175a30241f085891829281e503845500c230545bf8bad08fa41cc5f4831f1811281e22b8455008a013c1728be887233f5c5038390a2b3056c8abc073013541a622191a0865b137c1964fe18aa2154c8624fdd855615cc3144fdb80fa41a2753c1ad08dd339e2b8859c96172a9c1c588e4950715e41e2440987261022540ca7b0a9629e22a0c8550a96214a29ec5410a7a) (ReplayFast.packedGroup 6 0xecc17a81890946107a368d13106e5173647c838b15c1128e2dc85bd09390f7e1f2815108ae17341ef8acb21862aa21efc15107920f9c1f285cd08ae0f7c86184a287bf0f8c36e439b87920f7c36886d707ce0f941cd46dd9616296a1cdc151145e2aa41cd894e8daf0f7c0bd46d187be199235bc45708aa2b0a1efc3df0662115435b845715851ade35b83df0662057c22b83e515951ade1ef83310792054422b815f07ce128e51d839b12ad0f7e0a88357094617341ef4687960617561c589088b9b0f9c1e4860d08a605c43018ae312ba290412d91028737096c1cd459397c60c1c5e843df88a611442518b0106ae0f240a883df07d625b4228845315fe293430681710c06096c2c9904f22e9128e1ab845308a20f9425189048b97010c36f44a388a20d5c1f4845307ca2a141c58afe8857114c22a8aac87bf114c228835986b22bfa1dcc45108a62b7a1cdc60d02e205e43018ea2872318841b583c686b32a141c58904865f094c75f89f486370ee41b6819285cb435452f417b88a22a920afc45708a22b1a0a8c39b06b20c6c17283e102f60e441ef8b1f0d0e2f140a886e10dd617541d9832e82a30e443438bc500e60d44586852508ae113c228838f060a013c01c88a90136045c0878c1902be05440c98bb106da172c54f43df87360c6c17283e102f60e445af839117b228e45e3435986b20e6e215831a86b30c6c17283e102f60e4429284a308aa2f2c37685c9178e2c541d98bc506b22ac218dc17b0a4a173418d83e108ae11441c786e10dc61b2c39683df07362f822e6c2e507c205ec1c880630b990c6e17283e102f60e44031831b0b9b0c3c2e6431b85ca0f840bd839100c60c6c2e6cfe717850c6e0bd852506360b941f0839100c62ccc36886530b9a3f9c2eac395178d17367f3875f17890b961f0817b07221494031845708a217342ea831b05ca1adc36b8b330d9e1b941c746d797862f6c01e82de85cb175417246b789462ff45c28be08bab0c3c18c8bde8b9b05ec29285cd06320f842c184a318121be439284d68b9b0f840bd8391179210ae03190208737172423c439189460c5435b432f88a611541a8840f155905ee1f0839b065e05ec2518bd5062a0e44602845508a23acc35f86cb0dd60f7c1ca8be517f60ecc1ab86f508622b621abc45308aa2b5a0bdc1e1065e0f841ab817b07c20c5458b8b3f07c10f7e1878b3286af0d5c1cd83e10946114c228834f07be0c5475986bf0d8a1b2c3818b3308562f84590842d02861752215c3e1062a128c75986bf0dd60e541a7842b06b22fda215c31508a20f842518eb30d8a1c0c229842b0b9a0c542518eb30d7e1bac1ca81df06b22eda1efc3e1065e05ea1acc31f08a611541d9907d06622b5a1abc32f07c207841ac84a306ae0c641c88b1f178a281c36e86f918110d661f083df07360d3c19783e109460c641c88c09163e2f2c37b87010dce050c1ac435797922ca45f783150dad0cbe1cd8063065e2c3c1ab834b0de62ca45f78a070db21b3416e9021060a2cba587c32f180a1bce0318fe6865f0e6c197831900c60f8460486f30d962ccc8108be4865f0d5c1a5831900c60f8460486f30d963a84599832f140e40845ed432f865e2c8a54cc64508d90e6e54c839a959f0a4c7a64a9980c6199e01e8e9e87370e6c567866707c2128c1c88c0508a22a623afc40f161d199e3af80370062199a3afc3e109460e4458b8b3f09d2018c3af82cf0d7e1b2c599851303be2d0c5a38b4116ca08945db4b4187662d025a3cb69044a2eea5a1cb61044a2eca5a0c45308aa11445568aaf0b6a103c32185f6962f078425186d71d661afc750832f865e076c58b46d78062281c36b82ce967f077c5b1822517692cb618f9012865f115c229806d09c60cba595c45708a611542288af305d62b32567c3e102f705ec5af4a87809e3b4a1cdc06307c20c1418a830f06320b5c5e18bc907362d7a51cc3b3074e084c5c6439b982a013c182822914722cfa0bdc21f1735018e1f0817b00c60e6c25b8b77043e2ea2398c64308d90e6e3988305061e0c641cd8a87007a2b3c5b18bdb17de013c1148a3916852b3e5a886dd0ca60e52543c487150e2b3c5958b511d421cac82f4b2b97de404c5ed4b1589be2d4474784fa959f2fac343cacf16a10e6e18c830f060a0e6c7bf8487150e122c3434a8796c22da48098b648d0f2a1c87883310d0d2a1e5ef8b4117b91a1e808868717ea3bec1148b468d0f0ecc10f8b9c87372a1c1878305091e123424f848708a61154296803d0dda2c541a48b2b16da2f84017804f21e21a1c19a8653073600a258ac3050bf92a1e1828a6b869a3d0a352c04101350c6e22b845116a20e3c37186d880c705ec1f08063165a018c1f083c902f62c54292831b0d4a115c229845105a60d541a68a6b15162a1c7c9846c8d4b018c1f08583079205ec58a852508ae11542288a6115622a7455d8ac10d4a231a596c31b162a121c5964b2f96662f7a1cdc0b107352cb62928b2d16661b2c8bd4b2d965e114c2288bdf009e0c7459682fe965f115c2298451064229ac596ca8b150e430c7a14b15896e0c6c24f8b2d162a3012596c58318121be439284d3097e2df258ac45708a611441908f4314ea29cc8618a668e0b0c842fe46e788a61144216431b896e127c58a831b0a4a2ddc373845308a2)))) (q (q (ReplayFast.packedGroup 6 0xf86229845505020a4c14389ad1cf2285a1dcc5490c1a05c43018bd6873705ec17282b300c614e430b861506360bac1e18181031a11bc1bb839b01860d242c9439b88a629ca172c4510566114c0bd86150c2e018c29c845515e60c6c175835885670e6c0bd86130c2e018c29c833b06620acc20d818906f211542288aaf05d60b921cdc17b0c26185c031853906760cc4159841b02fe19142378a410cc90bc64ca80cd12910ace0bd80630c26185c29c833b0662115422882f105662aba19dc37308560dda159c2f102f6018c2f1842108aa430c21a8ab31562018c2a4860902e2180c22a899d14620a4c1598f491dd10bc60bd80630a72185c3098615089e0c6c175842b06ee104c198859305e2030c52d42f18bc618642cc846705e2113218dc6f906f10bc6175831b03520ffa0bdc06308a217344fa82f10a7205ec38082eb0de505ee2e6845308a205ec56f42f193ea173422883b90da20f84423839b218a1b5c19d8331093a15e44ec82f0873711442e6839b07722b9c33b8331154919de03184b5097210842a4860902ee05c42288aa5087210dc1af89a515d6020433b8281051a2844373c1d920f50f864fa85cd00c611441f084b907763de453a43e193ea0ee436885cd089e114442383e08da30b1416182c10da10f8686288b707c2128c24e833b06ee06445128628877317341dc439b8b9a114c228839b15bd0eee03184b901850e6e4fa85cd00c611440bd86e70dda0b1429c83bb05d60bd41d9884714ea29f47c883770b7a128c4ec839b096a0d6a53ec0630a360e6c061417b866217340bd49f58dc2173653e845313ea0f8c55b90c30b992ade4fa83e514830f9c1e48aac93eb11d40c081831e3227d42298a732186296a4faca41071627d48618aa693eb0c144fa4ab585d61d7a520c45315691a1e22983e515c60f9c4ae83c900c61524306817102f2180c3438a40956b23e486188e4955b018c2a4860d02e205e4301894f145e1a1c5544a7d88a611540af8ad692cf114c22a8a4b04b6259a129c0630972121c229845514fa40441294a9f8a6e14e486f46778cee3ba253fc1350b8209ea3a8c57107d21d42534c667064529767e485451d7d28e615a904f0b19289630d83bb085527660c8818d089e18a44ec82eb08a20b924ecc3c7082a0dca392d14114a11bde25a85128d0f096c281459389720b5a1cec68715110e6e25c86df002612721cac25b14490bc628e82f506f1094e2c98315061e2f0a0a8c25313b1030e0618bc906322f42061c31506263002031c39502a20e6c1788475030a060c0c080c308da10c437b8063089e20ac41488b70e4a1884862839d07851c96251862906ee15d419d849c872b0544061839b05e2281c23642f18dee0544061839b00c6115c30a86130b2a1c941ca8a3908de05fc0c0841d08360bc41ce8839093a0cdc54b4a39818605443928a0788ae26fe2188a9691cf115c5338ac9071623ba1cac72508ae0e5453347258dee0544061839b00c6430c45c82d707361bdc39288b98c2e185445c48b78926125417a83e08e4b054406190c3140e296a37bc45708aa2b0c061815102bf430c332415182be054422a84510dee22dc0af839b08aa114439248b782be030c1cd806308aa114416288b702be054422a84510ded22de56c839d108e0f82392c75f15b11bde1758ad88a530bac7c6862106e50cf6097802882a3114422b8151072a29a20a8c0c307360544031860f02e2180c228833d058a1bdc1ce8395104243141f082f50946127419d8377137e062420e88db1516297c55c8941144e4654294859109ea1ac427986971ea10f86862837306f20cec0c68a8309390e5603182dd140d0cf622a845115b2030c1cd875f067a188430e836b1fa60f0a19ec0c30e4a06341bb833d01ea0e6c3af82f70582054403183e117f20e5432986c5116e05441f08451140e2f4441084af059e00ac01448b786620b5a392c39b0ebe0bd416080c300c611441e1861b0aea10ac1bb833b0662127400982db140e2082215c18906da107a061c39b08ae114c22a8451018610ac5798acd0e4a1d7e1e083bf031a18841bc442b88aa114c2158ad6889745342b8913c88570e6c061842b077e112c22988e688970e6c06183c3030211d430b846f031a0efc229890905d60ddc5398349140d10ae1cd845708a618543108475030610ac1bb8ac488570e6c061861508ea06041e082c108da22bc2bc85750856018c22989090896210c3af442b8736114c321846d087a10ac45b88e792120bac47340c386ae114c22b89f50736030c45b82eb158922de22b8453116e06040c183c50c420de456248b788ea185430b83c5116e2422503c39b02a2281a473ca5d11ce0e2c55b4a0798020c4c5e849f588a617362e68a729213115c2298ac481871144229835908a2114c1cd8063156a11442298457159a2cac22a8af310c60b148718909018639bc1d4490995061d44310857506e61d7e199849c8e4b2cac1ac470186e60dd431086f9831a0f1a37bc45508a229fc57d838b12051bb61b983750c3a3e2a373c417083218747c743df826a3ce21cdc06307360f7c37386ed0deb1144379ca7515ce0e2c47d46ed88ae114c2288ac7108e2b7c42482eb0dae44c41ce90c48dcf0f7c370c45508a22b621efc3df06ae0f7c22a86b721862a8236bc37306ee) (q (ReplayFast.packedGroup 6 0xb0416280e501ce1f7a503c3c9079e165442049f78f1a21244fac38d109d1f7e3ef8fc9108127ce8418747018a037a4f4c1a914d927662cc864693a70a5c78649bf848e26d6263857d202126c626385712021139627284e70c5126b625a899d8a7215724c7c21f042e38ba4c1c50f0a1212724bdc57312df19042d1496992d225bc4c18293143d25be14289b48aaf12242ab496d818e3aaa49fc645115d24b6496824b127d242607a890892cf188430b85a2924b24948bf8d450942350a4aac5510aa612724a3d0f51cc124fe124893e925b24b412a89dc927700c41674929a31611e2484c5710785239e0d684749193129425f9074916f12fc6ba48099a4e160c69548078c8610f4236475b869e401a3a6c5eb0ded1d2e3a38ebe8e9303c42b883ed07851c6e14581f11f4a1c6c7cc4739897e410a384c53d07511be625c855c8deb103c1d446d7850a3aea35bd1691d7d1a9624484970ab91a1e3438bb90dea2d9c352802f0dae2e0c033901916ce1adc8c88c028daf1a1c0eb8bb88d4b1a1c5dc86a50d0e2ee436b86f583ba2c9a36bcb67095a0aa43438bb902720a7c36b85c30dc3140455f87348daf0aa427084df1706409c5f646d1930a263c4bd46b783be2ee4343cb670d0e082c5c746a583be300a343c2a9055619dc60382291f422d1233bc2a905563ffa339cb251ce519be0f88da488bb11747b145138916144a332d00112e9192601d91a08c1f18cc08f842717fd181630282688c130cdc8904603890e124c2ae45e38ae6168a2eac3211efd173640488070051164e8c783fc8b1b095c12a89548a6f04140cf8f7c8a0713a41a244af926a092c4e944579c3a0c3c70c444f96322c4a215c1bb03c9104e25984a71bd50fae25584a5095e39a21f0c94f15420f5455443bb890e0c021dcc57304890e762b98f3487333dac0b0439596ba0e641ca820b175d0e561ca8b5d03ae07740ef8b81163a2f4c1cdcffb1d361a048c8439587322d741548395163a082c5d781d703be2e045e984ad23221a2434286610c9a0e6c14f85c320a10e6e0eb8b8116ba00bc09c8ffc872b07640ee839487332d7415482ab167a2e2a1cad039175d0d66016813d011106fe25681bf23210d5e749803b21ca036c0a78eb0867b067c0d1888c836f06dc0338648865f18cc12b87090d6a394c35942f38a5a0e62159c34d0d49041e0d6811881f73ee40948ef521620592061c19b0ce5018e031810701f6115c22a80c301f6239a0afc09906c9030e1f18ac280c7041c03180c302be094c21882b284a70b9425c846f08da05fc322900904a50ace06180630972199a0afc0fb1211030e07d845708a62b14061810701f6018c22b82b3091a123c25a833d02fe06041ab846d04a61854309841d065e0e7c54b83c506ca299c179815e86af041c07d8a06867b041c07d8457137e11ba197c0fb0d6d0ace07d845708aa0acc1978ac2867710d486e432f80c614d429c8537020e03ec22b83c3030e26fc20d42b3820e0acc172c643086611b2159c45700c603ec08385550c8a26fc23642538836184c236417b8866037a0b8c1330679057e01c8be8820f114407d8457158d03ee07d817b020e22e40af86f482a326c41c5889c820f057c37040fb82a2041c0bd86170c26018c2cc80fb1f2a0cc42f1837306760ca42aa40fb80c605ec2cc83c902be18542a4817108aa11445578abd1466435452f83eb217603ec4f4415f82a205ec12983c9218619140af83e71559094e0a890c308aa2a84031810702f6190c32281510aaa0eec86188b914b505460bd82e50c860acc0a88581020e018c2aa832f0d0e259c1f88252865f05ec17282b302a2041c22983bb065e259c02f8252865f18541ab88b9072a251a18dcebf0a8a3aaa172c45108a605ec0a882b306b2114c228845515e6185c30a82eb1f1a0c6c4b68545065d0ace0a8817b00c61524306845302e2180c22a845105662bcc1728a8511720f242c7874d0d760ad452642e585660544229845105ca29341cd8afe85cb054417287490e720acc30784530c0611448b98afe85cb018c2a4860d0c06163c18c858c8567054422a845305662bd4525839b00c60b9425a8ba88567054403185490c1a114c0b881790c060acc1e483e70b1e1d3435d839d0a0624ea1cec1710c060ad2159c17b08a622e41598a728737018c2a4860d02e2180c2928a3885cb05ec32181510b02041c2aa8062856705ec32181510b02041c159806282a3041c0bd82e507360542172c17b05ca185c031845308a22c042cc88c706b10e6e172861508a61914527835712de093c8c789f686af0f9c07881ad223e04620a8c17b02a20b96229845508a22bcc3228af682a305440bd861700c6114c2288b010b32231c5428ba706322e820a8c10702f6018c22986450c86054445c8a8905670eec2aa415182f619142298b0307c61754544410782f6185c30a80630a92114c29d853905660b94322864306ae0f241cd831b05d60e74172835700c615240bd853b0566191432183c907360f9c22981071d7e054412d8251125105460a8893a820f05ec17286430c8a018c1ab85490a760acc1e4839b07ce183422981790c06163c3a5866f077224ec08388c887371854306845302e2180c22a8af914962bdc1f08b3708aa114c525841312cd0d5e159839b06ad104e128875b13e5) (ReplayFast.packedGroup 6 0x6c40dd851103ca360404084e1095a05143b38501016a00cc326864e8c0f1fe430385110ce320c41c687868c0f06f43fc81bb03ca02043038421104d181e338860708a206f43e882a703361ea432a46718ce21ac485e8e6b0f6d1c3612284211ed109ae411826b10221f1c3e8879110da3b6c38686d684d7208c135878f8f020e34409426b84d6181e3bc838d0f9109ae3fc87d1037a06ec142811d1ad2363473586b10d2e1a8c13586070b5e07ac04f878f1b221e1c1178511086e1dec413cf690485208e0de81bb0ff23c143fe877f071a1ffa40ec06302f920363d4817c836b1a8c28b85ab04d23f7c0e585d109f206d2118c2311b491fe624d81bd091e15746e147eb8d621a5c35c82a7013e068c29887e7847205f23efc1ab087e1f4a334c6b90cd202ba3dfc2690f7e09aa3e9c64508e51f360de88188f8300c47fe47bf839606d23d5d15303c91ea607082408eab156c2fd4263991a081c68b423784c608d411b87548f4b1f1c14287fc8f471e043bf82850ef11e6642387bf084a210a3cbc1a322e905ee32c817a8f270a1c2c8478d837a06ec14c8f048f0b16d42fb477d8936123c2ae4605837a06ec14b84988857144404c842a8583181411d4135826a0b02081c3cf02051dde2cb85990c511c0623d90b28c632a3c4ca8427150917064da8f348a3312fc25384d28a2b188430b859a882f15bc26443db83ba0592162c1d704fd0b0e0cd8199032e232a160c1bd0376170413f42bf883e10642da844c804f00540c680a70152192408c4015882e1c0440683db004e0b141fa83ef0f52067c42e884f002a3cf48ba401d87e60afa00ac2c507b60074013801507e60b0443783890f2d0b0600e838707b6009c162801507e61e4c1c5801c802b00543d5801d07161dda15fc43d1561007600a82bf0f461e14162851507e6007215fc05f002a0afc3d480150a310afe16282bf05820fbc1914015858a0f6c00a8027101a0fbc12782c30efa1fac1c687e685870b1416082c30e2606341ba878d07b6009c16283ef107e20f41c2886e803b18c44114015803a03fc00a47598c8a0fbc2d147198542047c7b947138ae6091a318c389104d150631884648a331ddc1c687aa858b0b144fb4015802a0182162c7df058914561ed8026858b27dc42a882b00c615043e082c5082f2074427838b0f190b1616282c3082e1fe41ef8845023e109c2d487990c5a1f34415805f0f4a285c0ca851510761f4c15385188a2b065450b82c105860dd43e9809d054e145220bc82b13ee150420b87c08e0327d43c64541857e0b0c5274417906a215409c82c3058a15042108a41084e21147cd841702fe184c2394541851a1e6431685ab106a0f6c3e685410ba61d643a2858f04ae203228ac3db05820b0c16287131092430c38083730e3214543aa483593ee1f7e3ef882a8f9b1e6416082c50f991f7e15f82c3087a297a3e6c5630aca1f7a3ccc7cd10e621dc1c687988f9b20d455c87cd086221a421e887d0b52108415f82c30f32065c42c835f09ea2b3c406485995721f342188869023e10f443e885908420204451880c95730afc161883506b607841ae48278f0a0e3441346378c6e432a081c0e702052166317862d10ed1c6622a845310b1146628c8718956f3924353460f8526183a525c1a902c2214e0c3811890830c6471b43db908221241ed83cb07920afc1608ab890830f6c420805f10a5281e0d68a0690a70f6c420881d07a2466c429484190821e941e9881c90830f2455b45958c2a11d21edc84107b60f2455f884087b70f2452587a50b2a0f6c4244a3185263ebc7b88ad48f9b1f3421f8834940f190c23a47afa03a16422cac3c914620b0416283c10b2a292c3d781810c2a281c23a8872957f165430a82c1058a44541e04ab986462072559c199023e051a525c2c1058a28e240cc573048512660948276891b388c1858e2a84db0c1c2464027804e09b418382c1091b0c54728412b861e390a013c2bf1a7e009c722821f1571009e15f812b004e334c69f821d1bcd009e24c8027091a00542ae80dd088620aa095c2bf05860b1440c8a4b1c7a04ac71f4a4b858a292c2598d54949709b416082c3149639341858e56949704ac40c44b38966411a095c40305860b144228a4b1f3604ac20b885502fe184c2388a40903309b415f82c11c82393c1858e5c84db2afc40c8ab3053a1264246855d04d92ace40c8027002a037440e87c11566017c3d24ab3857e03347ec8cd284db126401382bf05862b0c10f82051b9a396472281ff1fae097413686bf1566368a561c499004e0afc1618ac51bce07fc7eb825d04da1afc74d8ac2958b36b41098e0a958737dc7708d96957f206415f8abf1c363f5c361864d10562b0c1618e27057e386c24c848d0aba170c87685111c592b0e717821f1bb12afe40c82171fb22ae615f8de690330afc16082c31aa235241b4832310320dcc1ba8785104e185c0c1838d08ea208a55bc2bf05820c8a559ce9b1dc12ac63228f40955f130c8b34aad8b3a29f630d85f494bf14441ad4a4f887e02641ae4a4d87f241841e3485d85820b1407280e70fce3f2442e483f87060e3441f4a4b85860b148374a418f8210a44244a3981e20f02518c5710b2911060d68440944b0fbc4034a1f835a11ca095c12b1f35281e1ed83cf140e214c2b88840942f))) (q (ReplayFast.packedGroup 6 0x5ba2a5c6710a9a152c1358561014206f424781df03ba1dec6798d0b1a5230e4828872b0e663a6c74486c71ff60adc0f88d1d155e408468f477b842636cc6278779964a4642338c26b0ac2028469581df03ba385c63284e123221a143268eb91c2915860de81bb1b1633fc1098d9c8a4f0f5479f42a586620d82135c0a10036004c3bd877d0bde09ac8cd874300c109ae050877b03be1df42f781dd0f1a123c24d8013004a40bc14e85e50ed206f43bc86710eca0d84198879919d61e247f38799093600941d4805f0f9a028414087d1063a168c3af85611096202c28b838d0a4e09ac43182a50ff91dee24d848f0ab519c6338882e8ef31de4412886d07121e523bcc7790f220e1c3c1477987160e34410476b8ef60e2c3ec476990961e241c288388ecf04d43c6886a80a7014c86b47618cd2058a3aac0a900511d06049808d085519f633e82e689af188430b859c89ab0a740b4447789ae11dc26a472f898a1d0200ac01512a91c4600a89828e1b005446e4649802a192235dc0151229128e00a84a282e300540b84399802a0e62334c0151ed515b600a856c8c9f005479d4607802a3f822d6c0151ed9164600a90c48b1f00547a34565802a3e02265c0151d89127600a872e82d700540b54481802a1c42228c0151d09112e00a89de885700547434029802a00a2202c01509390ec60d684ca87470a2c7d242c18d6a1ac435086a305810cf6012801301b505be0de816f0fad0b9618a893a859706f478142b3833e1d82135c0a105021f943f0879b079e3bf2132c031059508d60d182b4846318cc3c941e987d2231a0f3c1a7067905ee03982b2828b0f94225412f825e0e8a070c63f233102d621183b0814302843c380b510620286050842b0ff102d605081bb0ff202d41c6882f013214440f240b581423cac3fc40a1816a1de43fc80a10936123c3e4838b0f761ee4288843d0e861d5205ac7890fa2202c05a8197013e1fe405081bd03763c1415380e11d7e05140bd87ff10be047422a81e70caa1ac40f4417b837a3afc3e88197013e1fe40dd8f05054e126c0128ea90d62018c0f38655023604740bd87fa83cf06f43d44145837a03843e8880b016a065c04f82a708a6047c0f381451d51079e3e8809f037a079c0f4c5910c72206443a41e7837a114c3e882a7028b203435c40e18fa2202c05a8197013e02840de81bb0ff23c1415380e1028a114c08f81e70ffe1fa443a85af0c7209442b285910d7245b40be82351add079e08f845308021f440cb809f037a06ec3fc8f05054e126c01285170c7a3aa435c86b102fa1a5c3518edb0a62079c0f487d50fd608d438b8dbd080a0ea46dc41e98fa2145c75486b10d2e14c476d86a30c7a114c04f87f90c860a9c2d7852f0e2e08dc3f6856307161f8423683e30fb1079e08f8453032e1f4404f81bd03761fe478282a7087a1fcc3ed82370a5d0516070880b016a02843fc814500c6079c3e88197016a3aa4358863d0a2e1fe40508643054e07a443387e30aca1c5c2d385f90a2220b20f4c7f90142190c24d848f0b6a156c2fb41458ff2190c3f4887510ca18e412885650b6a10cc2c885f70d6a15243a2858f07920b92070c7f901420384425838b028a079e21e843310590516321849b004a11b423983ef07ca05fc40f865901bd038607087d1101602d40cb809f0ff2028432182a708a6047c0a28ea90d720e2c0be919b03ce11b41f783e513c61e820f3c43d105105163fc85111061038640580a10ff2051407081e910c9038640581e7023a018c07041e983ce047422980e11095079e3fc80a1028a06f40dd8f050ffe1fec229811f01c105163218f5281c3065c05a87d11d521ae40f3809f054e05f4070814483cf02843fc81bb003a1eaa0a2c7d10a2e065c05a8ea90d621a5c298809f03d61aec31e81bd03761fe478285c3054e06c43ce879b0ed2072c3f581c3046e18446868dc10b5a1202070c0a103761fe407280e70fc20f940f2880722a502d60de81bb0ff23c14144828f0fe102860708145102602840de81bb0ff23c1405a416f9e061e7a0a2c0a1037a06ec3fc8f050f4a051405a87c8828b06f40dd87f91e0a028414287a50ffe02d61c687a28143028407080b50fd20e343bd40b581c202d40de81bb0ff23c143ff81bd03761fe4782838d0efd02d60de80b503e235aa05ac26b0fa2072c070816f08a21fe42e182a7037a06c40f481e703860514686878f0c7e39ac3588231016a047413285110ed61c5c6e08567090312b424042319cd61ae40de87d102de1144153823102f905163e881e703d211441538261028a08da0b7c1a703361eda0a2c63f0c76204a070c1bd03761fe478287fd0f8e03843e888110f220b0c43686d7013e19a2070c7f9037602040f28511105d028605088110f8e20bc0de8ebf10b611540cc81bb0ff23c143fe811d0fa214440f280810f22027c07086b90b2218e440c887081c31fe43e882a7037a19d40be814901c21c32050c1bd03761fe478280a1023602d40a287b50ef2048c1c187c512821ef20a2c11b037a06ec3fc8f05023a047c3bf87fb070625043fa40b5837a06ec3fc8f050fe604743dd40a38fe204743db40a18fa2181c04f87810fa2181c04f87790fa209ac3038e6b0d7219d40f380a10146027c0b780b50fa2027c3c340b599ea06f46b587f90b86) (q (ReplayFast.packedGroup 6 0x38741888e188f770c2418b8e2488af461c22b47b99b260c546cc47b794ea26344c847b58ada1672089c10d0226064a3d9cde11bba160c6ec47b19166093c46647ad897e1e9a223c5730b390afe15f84468f5706240c181648f53186c309859c8f4f00d43cf47a5897e35f23d1cde1045232b23d0c1f708091e7e25290748f3b0ddc1bd479b821e045c0c94799844234e23cac66903251e4e05e80288f23012c896478f897226723c6c889019a22623c4c4810be51e1e2258ecc8f0709344ed441b82e2106a3c0c18b030a058a3bfc21d044235723bec49103a9199680091250cc91dee51e824f13d51dde30f841c8eeb407c8c84715869232ca32dc42b0781194e26f81be82db137c0b6407b80f601dc2e645afa05a06dc32d452d8b5e07f2277c4ef068d12a62e78478890b137c15d84a90a5a3b6476b40098952137c15d84030a5a1c5424286db0ca6002203fc171067201fa3b9c4290846264a098c1310ed704b401444779d2a11da0a5c03f02160444314876b0136052c2cf477180f60d123b7c2ab01de064a3b6c57307ea25ba337c24b0cdd1dae0058629007e163c04d47698c8610f42384767835a03c48b0451b831235cc73f851b06f11d5e1b4838e8e67007c06d40f587863b9c07a80da80f301e40c944598ae20fa42d1405388b2014a397c4590e5d1c2622c877689cb116427246ad88b21c22355c45913d11aa622c8bac86af11641ab46a788b229c2338c459219918a622c91448a7b116429e460d88b2245a305c4591fb9181622c90e48b9b116475845af88b23d822d2c45914d9159622c85648b3f11643ab44cb88b2132a2c6c4591d2515a622c8628832711640c945678352436408c456188b2014c17f454f805e00b463d454d8a4a3b422a5c4a5059d14161e58adc8963124c2ad449b801a3e5a21bc0bd05e50cb601d805f21490bce01d80dc858b0eb411c90231fdd09ae12589da84cf00ec06a423b858a0a7a11cc3ad08f90026196800905e5072e18790a88387228444d8423113903a60748998838326944d3838d113106d61e88ad883632a6c1c28aba82fb163451b8259126905e66ff8aa082ef45dc4cd4135813205a2074c97d130d028e14385a480d71414285856c804b3ecc05e8691073a036a009cc3918ca084c627400b8f12004c00587c9032e19c43f4854b04d61da41b380a1050206f440981df03ba0ab435c86b10d5e1a8c2b0802503e23cb46da8d0b09621dea012c7ff026a1e3443288790d2a3c92005c67100261fa43b9854b0f1209ac05082810fa2204c0ee8297053a068c15687ff10f21ad435881f10b561a84351916d04ce09a4305856921a60704005401b8452327a009c0130c7a202a009c0e901421f440ee81df0a2e01ac338854b0f1209ac3b480250036008400981770fae17340f8825d014205f414e864101461edc0b78197101e16bc0bc417d83e20974050829f102e16ac0be8179024610dc40741798fa2027c0508281054e09a435386ab0d521ab435086990a6206c40bc860d047506c63f3861082fb06940ce881101161e7a0bbc0e904ba02843e881dd03be145c03586710a961e2404f826b0ed20a0415381a320fe3ec486986b90d621acc351873702ee06c414f81c30eda1fbc2d587db086e1f8c229812302fa3f7c02387bf0a9e06d20e1c0a101d2097413587890a9619c403587d103be0a0483f86b10d4605dc0d8829f0d6a1a8428b90d31f6207743b481f1038607047d28239086e21ac3b881ca886f10e4152423981420a040f8876f106e072e2d5800b04d106c60508281053a19043d98fa50f8a05bc3dd41778a960284140907f0d621a8c12e81df0ce209ac09c829f0c821f7408e80a1050207c47d282690b4e17cc4148437108503a605080e905321fda0b7c5b5220d03a63e8806b0ce2152c3c4809f04d6028414082a702de205c3f78803034641fc30287670d721f3c229811f02fa039407487b110c20fb416c416f80d61e24050816f053e1fcc1c687df0ff905be03586710a961e243b48367037a06ec09a8605036205bc08d827f0b4e18740bb880f023e1eda0bbc1770c5e1f4428b80a105020a9c24d802520fe1ac438b856b0396215c1c68863075205120e5c11f0f860e2c0f487b88363028414087d10fae1f8c3d9907f0a9a3ec20b7c13500d6152c3c4826b10161f4428b80a1050241fc0b7860d0fd505be050828120fe1ac435c8063034618bc3e88517013e0a9c0be871701ca03a42d488570f4e15c41f6838d0b3e218a035c6710a9605bc3c480a105021f4415388750fda145c03581b1100204d44338453102a1e3431e907f10f61ac43f590fa836301ac338816f0fda21d42a587890ed207c43e8851701420a040ef81dd102a18f483f90d30d620b04351817904723e947ef886710f620cc198843706c101ae0b788750ce2152c3c4826b00d5048632d8ffc80d71f4428b87ed0eea028414081dd102a41fc7d890d30d6a070c0e086a10016200409a860510ce047c3e5400b80d605cc3e881bd036207c409081cb047636d46858c4f0ace12c4017800a8ce305bc3e688508a9b1ae4213811f0b521abc7b7454b82de06f42a588191e061eb412a88148a97152c12582550fad152e3c4854d00be19c42a5838b100919c640982490fd115363cf82490f35152e124876a82df152c12b824d04b2) (ReplayFast.packedGroup 6 0x197437e468f8d1e2aba282c50513b61dc2282c2230a09276e1088fd91b6d1dc663e8fd9198114161058fd9194113a62748770836b14140da49d194ee235c4d9c38d14e926be6998c7d027e30ea390c72109f926a6101821716a9107e251841e933b057478049999332095c12489f09333275c1268a468fd306240c887e8932b161c2c48c728817102c5688404932712042fa456180a6064c2b080a700511e0e3c1824904ae27ea4c7c57b1e6920fe41f8389112901e603a8078812b0254047844a931b02f433849858ae2446a4b1c96304ae24e24c1c53b1031260644c88f9084e24024bec99b050a28ba499c223197124ae2b7892a905b20b4499824b13a125ce5ab820b170d25b617682f507f11e9625e87a492bb29fc2224541834a150249ed18f07f120d649e8257106922568aa916b112924f68888a2a8e431c8416746ff80ee064a12cc25912ba24f212cc25904aa294a19fc6ff20f60cfa4b2ca3322f22af24aec25712e51c0616787010f3d255668f8cff19e601b4690462981260234327409b8c52026a29ec99b145e0a1450543a58a7a0e924a8cd0f0412351a4a6cda71a3a084c6f742c9895a0b224a3cdd71fb2346a48acdf90b0637f2479c91511e524d62bd824685f7463c17d90db098e091a495c5710601248e2e5835e923712942558e128faf1f5c63249179c2e34a41148213197a43dc6d94905884e241248ac98f1a62086c6ae47a38f46346a479cd231bb2089470548eb877a07fa474c59106e510461b2835f082213ba368c9850da23abc52448dda3120c4c73a48c7944629ec1498990916728744b4838d1125228e2928d428b37141c2cd489b952e23941c28aa690fb0bb419984048f5f061c3d7440f881e11ca43dc171083d21e62438f0e905710ac1e1831f078d0ef6060882a876b0ef41da83228fc73aac18f8fc88f8f1f8c3e345e38c8a178a42ec85d1b9d21de65d8d27042236c243ac4a71eba39ca37ad0e7092e1bd23b9d1490a760314060877303f5155e3a685eb0aad1ef625e87bc90e719042ce4871928603344c8486f802a1122436c55d10cb44fc30641b190ca06c2435d0b7128521a627788f30c15219e1a48e8c90cb238c475838315390c1e1838cde90c71ca428c45df8d4a1bda265c4cb0bbe0282430c88712a60e344a8485f890e40da353ced50d4d217642e8deb061237ca3dac50d0f69217618883171bc5216601b885890b719043da459b8a1a166a401c031100521660178033184506c60d888e890af3f6c53f902690ab0a4c4ff4851954a23941c68aa68b3719042cd484f934a26841e7891a909706140b048498b220de2423c61b0c3a132240bc4b706960b5a293ca2f1552253c55086390a4d144e24b85128fef30ac0168c448f5f06040b0474f88c21fda2a6c4a10a99149e12d8526804f060c01344538332114a14dc06f05350e6605083988b7312b482845438a86205a207c0411a9d066e0cd874e825f16e40974345881e0d242448345003e122c1d4471980ba015c00580288d53065c3d7445388a61c6214dc0170d5103ee14d80fa8b5b06f42d647a18446089465f412d825a1e82422c1a91dfe1e1a420c11d1f5d20fe41f82911081210e122913908a1210614a898a907f26cc1478a54907b3be420f483b8482091c0de857a8c9f44e4327483984b2291a41bc25704aa258a41ac25512991f163e28249228d20ce55e8257146520c66918fd91bcd1efe3df8ddc84d709ac417c255049224aa416c24904aa248a3d0c0a10f4209f2415c0c5032506d60da8ae8905320a41478289140520a64c582831301209e5758a11050e290a3d0c1d10f4209ea412c42b0785208e1428a088a0b0f5c28248218ae225ba22ec45d0ad1207e0cf832f85220cba2cdc56d0b36175c2b4481784e207ea3f4c72f0fd1174631985d11e922b5240ac0a102ce05a401d8668902705c420c477783161dda408c27d025a14b413c480f93621672406c429132109b64b2895c82ef05dc552412b901a09b40958e34901b0c4c18688408d4f1a9c541840490171e7c3de8805806e30e2401c035183520061898eb68ee70aa40c946318c621dcc4c689988fff41ac55447fd806e2322271cd791bea37ec036c4e300da0da481d90a28b1b112c014858d02311fee2be83fa8da73a0c55742518da625344918251126503f62b880fc8da71b4c127825b13c91fe6021858a8fef2c142148423135d1fd64b68ebe8fe7188c0c783c48b3715b42cd47f18f3643ca3f7d0e92252352a2f4c0170bd10cd619a83768fdb43444b0474b8e963aaa3f5cc6f0b0a31c23f4c05306011f9e00f80aa8aff18342ad84870afd05e60bc8aa4842b34ac685821518f51f2669487c9197916ee2c6856484d709ac49e4579918a222412788ac89cf139c2dd840488bb11742bc84048f071e0c52947e58632350a3f1c7e31a760c446a147e3862e0c246a547e187fe339c1fc47dd927228fc1e78a428343068444147db91de0e0447d40c3823a030a3ecceed128d1f5e62e858318c11f565748af1085226a23e8c72f05fd15ee2bd857708091f3e25187cd82e210723e5ce8d05b11f261088db28f8f356469f830b1a9117a600f80fc8bbf177c2f485688f8b27441268a2a8f671ecc3e28e330b0e38aa3e2c5850b1238ba3e1c1a902c11efe18a8dd68f7b00c43cf47bb8f76))))) (q (q (q (ReplayFast.packedGroup 6 0x212e0c5884a936f02640498e9e8f1312442448f7b0f1126be517828314151f067b387c0932f1ea42f94993805e406c849414982921f020bacffd02933d9c82840ad82ea02b40a44809901216242c38d649173149418a87208d271a4c45c48eb91d6448c0ff40fd8c1603f2461c19f07aa158c12d904c91730f8c17588b911860de2349c2eb0c2e18841f19116882310441af86930ad113fe1b384ff1b2d090e89c82430a7610124c4c4e10399200e42c8802923b26dc127891c92d301848848a0507fa1a1a4aec44302d102ae02580aa8ef706243bd495594ee0eee533838511ad0b6e1dd82da928f265c5158a890c1e2a5249bc571217d24ce25f81c69233163c08c48e99f722572467c6170c3a17d2370c4ad0dc121fe6ac85251ab51df616c896f0ab9175e397830089cb028438e877d132509962cc859709ca1274132851d0bae1c223dac5eb0f69219625c85ca907b149470f44e78142139a3eec7dd03f920be8c7839d07ed12c624384b087d70fac76048158492095c4fe47dda27e14b23d8ce0d197604fc63045c58b12397a0e7c187053e09fc0dd81cf0895148629085c48f4319b479741a183ce06823bdc18d01921d523b5c2eb11d106860d281a08a5b262429640d5829a035238cc29721211bde43f89188bc3233c49b45579bde084c6d3450583be04ba265c61301ba02ec13f40af83463a5c057427784ee41643b542859a6636f41028dda843728fc3d0821b042e3582097c28509960d2c1a98511025e14142ac8a4e8a0b259c54c831d06e61f6a265c285096e04bc18e8a68850b0a1452784cb0a221562265ca4f050a40d42f08557025e0c1402f817d106211b43ff441fa23a1f742bc838d105d0a16527812f1fda002c4b3859b20a614ec40c81db1dc612d414285090ada1d6402f841e83d307a43ed441f860a049c3a6894687d30e341354285825e259c7f6800b0b36177c527412f864204ba136c95712c20e144444265a06a1bdc2cc859709c907064b48285071a2872097c05f04ca293c09780d9038212d40f085590ab6144429a853b048624841368141133507061328a4f00be036418f812f060a002c1f781c10a22141c00a83e9082d07060f081db20a614ec77186d10a0a26bc0e0426d9bb624cc6924265949e12d409781e102d2015c18f805f102a06ac13283fb21c23f2c2ad426583c204bc5278169096a017401281db0016015c3348277102a06ac0c2805f063e0c142cc859709ca07847408241096a002c132841f20a62a7c093826d128e092c12a89d684cb078427284b503b6002c132841f8a22005426583e98a3a06c2132c13920a609947ec8d131a66080c69241339a4a3f646f4412f80161dec1f78a530bd612d43ad83e9089212d42f590550c063fe4097841f02661c622dec7b1111d0fa63bd8a5303c2076c00583e907de16642cb85bd20aa14ec18283f50bd612d43ad83530272206418f82651fb225543a6c92d04d60e342bc42659dc60e544328367024e09946bd80491c3116f62f584b50eb61d34226844510be419428985bd09ca44cc41e81851f89294e3cc8dc3017a43823dac5070bce1ed23bdca4f0bd6156237fc6ff0ef526a67de8798867f13fc19f4973935225ca177c0a905dd26160478f1c8f2719144c242a3837a1e4a11bc2a3046d20f6251883c8aff18542bf467d857219f23bcc4ad0ef11aee05086ba8ba30a442e84a4f80be293a3edd08b212a1f6a527c05d14931e648408dc2948f1e648528dc293ab1e6487b8dc28f0b026489b46ff84b627520a0c5e90286050460f4303866a0c0a2f4ccad1bb604fc62a4503887e05a2274c4e90bd2140a219c64308661e12274c4e90dfe140a51ed08f21ee03bc355493b80623e2449d47a381261e1a3d0cd33043e38c23ccc7a1147a1e8c3cc8c7c8f47086c10c8c8e8f431e8c3d08d2b044e31ea520c1a5226928fe73b8dda89cf139c13e420f9bb2382c1078dac947b087410b821f199d28de8c783fa94670bac0d84a2d8486090430a9162825b07f409681fa922b24546fb48bf9c2238142c18e0c9143382c6ec8227196d224e1f7893e81d303a44b4838b050b45bc44988bf050a228250bc1910c4e0dda3f4c1830fd122ce4598969070e2872176c2ed0a3a0dca50ac37706ea14741804a098f220182501c1ad077920fe41f88c6940316441bb47bb91fa0df4477448d8f76123470d459f82aa05342cf4307862a0c1a4fdc011223127de3aa837893130aa40fc433580521d5419a44c5898a4042265c417099505861ab81609187060c23a405180a202aa445c3951fb22cd242ac37703611f9e39f86050fce03723b8c1ab087e3ea2386c9f10935151e046809300511146500828913110f4638684810a8d09160c4818302c1036e39980db08a202f4122428d87ba0f4444540e981d21dc442a825d051a03a2459d19512d222cc8a748b5916a230a3aac0a70ea927d686a88d391a629824f8c157029e064a4f5ca2105222992399c00f0e6527a628890d493cb269c4cfc899070a267a1d9c643143d0e961d983a493c7269c1c5889893bf2384549838514dd276e69c8fd91c41208e53d8991084e29ca3b8c8231459049e0938a490506285232ec0f1078609ce30a861b0c4211720dac1b504e5099632e8c3b1a0234b41328031206519767ec8e1d18ce367c70c802f1ffa) (q (ReplayFast.packedGroup 6 0x188c343873d12d60c741e240f98c3e189c0c8818b0c46017c08a90ad1efe1a1c1a68355036a10741bb80f881af0f7c30c81850c46035c02a81150d0e3fb40ad8ee708ea06d20adc00b0c320614324809108ea27d206bc3df0876056c01f89fb01ad10ee1ef81850c3211cc4fd878513e90f7e311803f07be403425c8f131cda02443bb800b1fc6017c4158619030a188c7f4900d1fe61a1c238873c87bf0204182888a86df0c8408a833f93f63eea0fbc4ab08bd044e5558aa31416279c38d8aa0812b06a408980950232024e0d4800b052e274c77f80930895044e0688129055206a408981650b9a01bc14b8e7c82cb002c2b24113812a04a40ae839d1dd609ec34882d8815701d4055409582520aa400583f307da02540b280d101a6044c3aa81f702ba23a419f83a707be1114320839d0fb907de005816501a204a4154811301a61d540d482971dea0e741b781f70c3a44fc87b827a86df184c0ec827c83ef0a5c29681d9093105960d4800b052e274c77f809308961aac055800b03520a5c77f89d30126112c35583ed0252059404a83f311d20e9c1fa875503ee0dbc21d86e7088910ee0948641087616dc278845a86df185c30e851d06de418c30386ba812b06a4005811508ca169404a89d288cb045414b8fa688b71fa41b940d581760352217c02f205910062928d2687f700bc32f919087bb00bc43143bf99fe34a481f8d1e8707420c3cc42e78bde21ca07ec6210c361854006801101f90ade1ee853684e707240f2426b84e60efa0b4c183031a04620a9cd191ba6054c18a8319061e371c6e68dc9007a0c6c08a8cab043a36d20a9cd1904d600dc0178dc718a605a468c826b005e314c0198cab006e371c000802b001635b46e984bf094e2e5c29284d10e3e1b2c15b831b1b92428c1738dcb06ce01cc1a6817b0156146c0a985ba8637013c18e8060856f09ac68c8dd31b6a00bc6298033195600dc6e38b97022a052c6e682d9069a0d542c48dcb1ba23a9c3778463151a0c746e4426b9a32374c6b684bf094e09ac39484d084d7374c2928dd502eb077c6e1416b896e3f9a0b4d00b1ba9058601d81152295057e2b988728293013c01e82dd090e4044596874900c103ee25084d11e8a3b42043c15f025e055c0438ded1c2603ec0a481610d923f5c69440fb82ae04bc0af80871bda318c01880fb0d9205863458b3b1a5103ee0af812f02ae021c6f6891b2092384a043c15f010e03ec0ab8c571bd612842e181610d0a1934292847882c3055c8498d1c81f7057c0ab80871bd60a746eb80990a4a28d414188551419021e0af8161025e246c04380fb029202641e48f2b0b86149455d8a3512a61c0431f80350a6d0526049815f02ae0c147ab910c81f7021c04c815f053a377407d8cbb0446349a07dc15b02a603ec4d7408782be04bc48d81610292055c14e85c3027209ac630803102d637e40ba8d99218e05a415b86bf0d921b1436186cb0cc61c0c3268089010e140423c800708f60e2c18d83651fb50c6e70685c30272100422d8a9f085e3fc41c182e71be509ae2e1817882c3057c09781570b8605847048de702f2381a107c4e1117105e625583150a4a24a20b0c1791042083c04c816082f3083c04c8f2b02f1083e0978157053a3cac1078f6912de0d943ff420f9e56110c107896f0ae205e2107c44302c33cac3ff4149825e0a74795906913fa21cc3ff829d025e17ec0af815702c238247e181571bce0a740a48c5d02b622820a4c5c3027205ac6fb90c70292365a0b5c06921da3d9c7ac4161841e3cac14e812f13fa21cc1fd83ff02d618642fd9069146605841e384831b8505860508187030206343a08160841f3cac14e812f13fa21cc1ff83fb0c9641a45198a5c82d73cac14e812f0c9627f4439816b04d617d42d885b720d2057c10783ff07f628cc35b420f841e423c450426b87920c6c39e41a18e663bfa0b5c12f053a17d42db89a882bf04bc14e859d12421904556859d124224b43208f2b04d604bc14e815f0b6617e422184af04aa0e34443415f83421764097815702be3cac2ce89210aa2068430e829d0aa602840b5896f080a24b4264826b12da238a0d0c59d12420a740978553014205ac4b785510c823cac13581570bf2110c3148f2b0b3a09ac496863b08420f240d084650e161a5c221812f053a07940e484af04aa247476d88868c5324b4050808102b62c442b4859111c516767958839146e0a7432085730b3a258c2ec85730c523a0438949638c8204bc14e85f90ae60aac3148713030e06040c68160907325ec41bc963106e20e24aec511119f14144fa465793f63e0a0abc1570a0a28720abc1570cae12e44db485583b23bda32bc65702ae12e414e80a112ba05a41228e9f03ca003c8638855053a2574527485589720ddc2c884ed0a763ee232bc157053a3c4c0218099088639f432b8fb906c2409c0f246578a7628f48404157853a17ec8348a551e2a12240a781570cae07940508855032201d42af8fb9017a159242ac29d119e17ec834865710aa079252ac29d119e195c83481e5048a17ec42ad0c710a9195e14e90690c9626dc24486571e86233c52a831d06e529568348a4f9e5606c242acf2b10a904960688124947f29145218a2b871a23120f3c1e7056904be288829d1e5604bc4fa4a1d8a223cca4fec61514f9) (ReplayFast.packedGroup 6 0x25c13b40218c46083c30c8ff301ae00840ad862703223fdc7fa82dd1efe121c1aa834906ee43c40b38161098d059e06b8b71089e304a0b0c16116f22cc460b90ef17cd05860ad85850df5035e06b802102b6083c0c786270322188c432919d0b963f941a4848706ee43c40b3811502c2457a0b3c15b0322189c1078021233a0d241bb85cb090e43c44328fe5031e18640c286230d0e11d41e281b481af00840ad820f01ae10fc7bf40d7841e056c010862703220aec7bf4021830a062c01080d707b61e0206bc20f0c32188c7f98619030a11cc0b386190c3e083c0ad80d7007a162c2f980210faa13242688b4b0b0a050a268c1670992088410e8b788993059c01084c796ae2ce41148baa82cf056c7fa820e81af00845a48ba3043a2daa010c15b041e21940108b6b1746087c60740218042083c0ad88650c32187c3fc85f31fca010c0c2862301ae11c408a816112d1035e107815b10ca3f943ea9057173d008606b81850316059c0eb820f02b6172c247848b10ca3f948ce804301ae063c0c88623067e022c08a8687036a01541e1858f00423bea227c229169508de031823685770d243ce4069857601a484443958dfe17844ac415b841e0c841ca86190c46017c7f9815a872b18641078185064211d20a0c14122ba1bda03fc34900fd0aae02a805900510aa625587c11da1083e10782a916962e948258b91040a2dc2154c20f16e208a4609867704222e42107c2a903be0e5425282a903ae113c01882ab16ea083c5a94499894a3e1a154c39509320aa40f08b57174a2c6c155c03720da1a2436382e485530aa44b984e285530aa41558fff13510b9625282e489330e5426384c9089e0aa404081e5204e13441af849889a30aa484884d11732138e5ac820517111346154909112e5113e22780d71621132615482ab1351131e2598b58895f138422d44998502212c29e44959fae0b3c2528d2686eb1d541ba447f8a761be2232c3cd2319117e0cc8bce837712840dd4345897a0c44269432986523f9a03fc3451d3e003c00886f48043008403f443b8c4210ea0b6c4ad02d90f462558ed685970b2c4c7414b81ae052a14dc0d705350c6e2888396824b00f418d40eb81d60492130c2c71005069e0d38a40846f098411b433d8a1a0f4206dc33d01b5116e255872088970aa4408407f802e01fa222c7f30d4d10ee311857e883b1a3c84642fb887a467a00ac0151155065617d88d4828306540cb8199110504f60a085e918be04f465c43978a0a296a17cc3c30782131c17f42f583521d82157c949110a0e344a5408589be41740428ea107163b2a061ca27071a28a204ec09d0a3a0ddc0c6849509261244243893501860e5a132ca45071623120a4c315199503865398a7b1446114c4c840c3813a100c061849320a5030e28e8373098e285c24a859b0a220994439409d880614741bb818d030602741b982f5098e0be41768a17092a12442438935055e22a48cd8445023227d445481490792466c040835b084202640ee81d90876112483d88b3018603842a489a881c322cc20e81510586018c225838b161227e457d8a1b0d3e2942061c45b1dfa03844ff80c3130d116e46d8a8b144e18f4798444b921a240c48888a7116222f42b5862f0a2e1d4a20ec389070e3bf446642af85da107415744458926121c08a877c8877216c2ec8708883b121c16e835e8807100c28e8377031a0bb420e81df0922121c24a89350926121c21d441d8922121c24a8935092610740ee843b8ab6275220ec2dd06be27d2201c51d06ee060c1b984c705f20bb424382dd055e3ddc201835f11523cd424984870aaa07744ea44038922121c28e8377031a1254157893503063ddc24984870aaa0e5e0ef89d4855f0bb436e41cb9dd6259c2794143991e050c66d841d1fb1050e0a18c31072e400c678803d19de1494222835519da072c674831908c6116c5458ea70635072e6778397028630c48018cf10a4a10ec0e5844506aa33b4671803d05ba121c24782af061e3384596901119ca204c201831b120e1d9c22542af872e0b74247848719de050c618900319e2149421d81cb088a0d546768ce3007a116c5968ce510260aba22dc39719de050c618900319e210ec67184df207a33820e5cce3009e1e440e58ce088970e2457f4445872e3dfa21dc143186229ac1cbc143186233bc18e8ce10a0a33c40ec903f19390d0602f911c86770d3419d8f751d3d06c60d8833b068106ee292836921d60b8c39641438376338c0a1831d19c2141421d8cf082870e5c6788f3306a633b40dd8ce319de323c25381df199e050c4c943978376338c647802f19de129c80f906c83770d2c0dd8cf0869712dc1a5850505ad06ee6778525191e129c01e919121de06fc340868319c211ec23f84e10dd63a54027831d09a2327418c81bb00fa33a401480b105ba121c8088b2d07560e5c672416d80d246440b684df1326109c37042e3897a1b3474a86e305c613341e6838e8877137c67790a11d71107618a8cee881f129c2928e9d037d0f7e1028152844b062473f8a1484171d3c8cb41e38852241207cc4e31b35035e0ee808101f22cd404080f903c6035c112815304162f02112c08101f2078c1098225171103e606b8fe50c32061407c84750c320614190840e81f3035c30c80f902b60c843f0415b831e))) (q (ReplayFast.packedGroup 6 0x154c3be810d00f213b410a83ba811b190434680a10072021c0468099015a0e741f68fff235203ac0f6406380c619e2201c0630cf50fc60318610879717942ed83ba86af1ebc2f790d885fb0a8c42141638352058c86c818905250b364ce89fc844b0c848ce419d809a3eb20b3ce0f0a4a3832038ca75101a29ea037c06f00e215820a2c9b10b45044e18b854a81db00c416640ad829603b2049c3d90796256a045c0930116175405683f107e63cac2ac8a5b14b238ea056c09307e20f9c1f9808b0352043c027901120fa1244112819306da100a049c05f028a067404581a9001602b4049818d0096029c08c815d0b1e044c79588af1cf6049a089d07d091a296a076c03902cd024e0d4814501da0ab408c80ef086a02b4795808b127e024c4cc811285f333441888cd681db002c006801701da14743c342ad8016034c0858202814f06a4005818d0096029c48c42938016016402a8202833b022c7bf4145835211ba029c05305f902b621a800b035203c43b380d101a60d5c025875505f23bec249857521f1020e05688a50b0a167448f80831376093c4dc85730eb2109a056c9bb0afe109c452859d123e067414982ad0d721abc04183ef08aa25dc0568a99028a27042188393144a271c8b889ce815b109c452859d123e067414982ad0d7219d435882a10159115604187df138102b62ce891f138a039c22a808307de22940ce893f153225dc21080ad0caa047c4e384311381109e45289c9071a272a149c59d051e0a444bb8087139d020e4e588a50b1a020c149891f01162702149c9c1010622944e589bb139a0e344e48f2b139e15fc8d283e3138a44bc4614083939622942c689770b36167c04189cf139626ec45287970d6a068c4e0857f100e0f241f187a11389020e4e589bb114a1e5c35881a30106273431a857f071a0a4c4e489c10b4a0e144e18693218627144e384550ac6230c21385211e9516964e589bb114a1e5c35a8745139a18d42bf838511a2270c34989c48b3f247c2cec05f0afd166e2bf89bb139a096c02f891e8b1b0e344e44585937a0e2c4e54583809e27da2bfc9cb114a0e2c4de439f92be03344d2402980520e7c20d44ef84aa092449343c7a1fe2bb21d2c28910810bfe51d8385118908562d985db1ec9032621e80c90c863f9c236401b842a006c0a1821102a5006e109801a85ef0c1403487ba85ab14bc134811d134503262bf850b087a190c25c85f30b6e17ec8608f0102de0b54169848b090e002c0ee846d143e11cc1b0817f0302060c17b80c902b607fa17bc7a907f9032617f8379074a0bdc064833485ff13bc00b801f05fe12dc1e3457f9e563f4406c45699e6a01822b2c0cd0111059664580351a85008601081648ac300843f8407b804201ea2a4c0210b3d01e6010807888230084208426b804209aa29ec02111d514de01085d689d30084274409b8042026a298c0210e190e9601083a48a3b00844f8451b80421972280c0210fcd13ce0108560877b00841de445d80421172278c0210b19138e010879a89a300843e840538042014a264c0210e5d131e0108708896f0084356435780420d5a229c0210ce1113e010860c8813008430243db804217321e9c0210ac90eee0108568832700840c943b190d6257c1e98ad8873311241a8887a86ff26ac777909f15c90df6102821d194e32841858ca285bb081410e8ca68577087c0a14277895a19ca132c02100f20752107c02100f21632101c02103521e520f6c055005106de066894e824306dc0904191802207cc421418f804221b20c5c25d1de1061643e8a0082cf002c422416183520e620a4c0210c2a186c310827d131902266658c7d01c233040448ccd029214940b0834906aa33143298c2082c333240708cc102c20c846638463063a330c1828089199a14940a48c7d21de41146108727069a1ba43ab8cc482c31e640708ff5198105260708cc1007a1c140708cc1007a2fc466383190112333429280e1198200f463e84ad198612f40a484cd0b063a340a14149811233342928c7d095a1c8c32681491da232620a4cc7d0112333487781d9184103860a48c7d192602246668ccb016714943fe4089999631f425381e11842076c64c802f0a0a39cc34086891d421984363808905ca3302044c067005e12dc16b881706a61444662842f011233248079025084e0d9c1bf89de810b085c101821918f101a60348ac90716299a034c38506fe29da023cfd1011601a444c890111fa1e2c45281670a2e0d9c1be80a507760ec44628895084210c477288f90d721ac4229860f0cea1a5c55981eb03da00b405980470b5d01a602f806881070a8415389ba80d3466c7e8808b010a29ec4de899114f2206c53b809f0a2e065c31683bb070a430c4118a73023e288c07088c71d76183c7a586a90d721ac404180b30d5e1a5c7918531008e01a2042d19b1fa2022c1c5837f13c62b245778aed218618b457084270b52047c0cb837f04ca0584149860f1e961ae435980830d5e1cdc791873b0109059e7e8808b113223bc48090c3130223e408f85a902ce23dc34983e701e2235c47381610c2a1ae41e186af0811059e47e88a50a2e0a9c7e88901233623fc316808b1132018c2b187170d623b9446241619dca099201fc043007e0d920adc021140627ea06bc05500b204c204bc0a103b2) (q (ReplayFast.packedGroup 6 0x4b60118d31040a36ea047c2d3060a009415190a505b21ecc047812d1afe38ac69883dd18d104b604782d30142078c20581e50a8a074c13540758f320b4c1728eeb00ea029c29d812c80eb260c03a42e58ab614ec053400980123fd43cc40ab865240443a48124801300f47fa800901560372171c07903c902ae05e8dc2801300f42fe8099007a1b7c245858b1fea0cfc08a805505c6002405581e485c728f46e140a78112456c10e82071a19002605380088297052c047858e85b702843d18a4a85af14ec008855c83d7100c34c81ea82270c5c39c8f850225080e0508fa7040504de09b815f0be202843da813c82bf0b5c0af81370a2205f20afc5eb02bd0b5e28685f10142141c4c742bb9f7e2a4215bc2b70e4a0e242de42b787160e1c149c8b11196093c446427781b221c40034271940e27d209bc137063509be1ff896b0045089e06c90c9000d064e0d382c3131504de182826f0a22143428383050be202842f385dd0bd63fdc8c984c921fa2cb480890f1076e11741b3833d07220dc44f484331e5611a41f386250326001c09b87b904e2375c1138dee84e30c546ee8df912fa1a52137cff704bf008c40083191bd5008e12f80231c09097e13781dd1bb207646cb81e11c12348c2e785b90e563a6c138800300662624003825d04be36b484888f284e3348c13781d91b2e078413b8e0880470a4c13780231d5909be13781db1a46317401782b7060a09c418e8830856f008c15b86df05250ade01e82939bce3adc41842719c0e382469190671be109be62e8d971c0e09c41374291870a3b1a138c1df1bb2019c691802f20da1a2433086c706b2429c17280071c0a421c6f3426f9a46381c6cb8c5d0ca23822128c02304a20c1416b8ec284a309c41288de71c0e0a44704852504dd0a46282831b03be288453282911bb109be2558293059e1b0c326846107a209bc6fb4293806e348a137c4ab1c0e09bc29286c10d861b8c326838f1da213fa138d0d513ea381c2828e09094214941288de704de1b043618e950c9a3a7427e426f9fae348a128c0230ccd05568cd837a829b05340aa8192848b0cc4294423f877609c42294215a3223d6c20741fb843e0f7a0b0c6430bd611b209ec8810cca0e2c1284009855a0582003c13d183e07ec657900b197632f42508525027a307c0fd8caf000e12e40a18215069a0d546598cb909be172427d872d1d2a31ec65d8cbd094214940fd8caf0012324210ac1fb195e04f460f80410bfa07ec10a8cae800f04f460f81fb195e40140fd8caf197604f460f834d06aa001c85640098012427209ecc7b03f632bc09e8cbd197612842929191037e3244341847b001240aa0fdc2c7197632bc18a8c7b1fae1b2434581fa800f32e465e8cb306b6001c18e8cb0800f149426f830509420da411f86cf0dfa001c190832b196e0b8c36c423f89be1b9436d864d071e0c9c21184fa801332ec25f8cbd0a4a0c141878319196232dc1948fe9196a050c11f81b30012307c2a782c9090a1c5465c400986aa0d3465c8009196502ce18a80b2827b141409e8245195d04f60f08c1f03b6325c0338c7b005e32ec25381df195a09bc149893b092a04f435f8289069e3a6c7708cb285270c5465d426f9e6632bc65d8315072d091601e8245060a162a122d18518f632ec25382452126402c60f4245863a32c434086cb069632cc8518c90847f00f402782db13ea1d9c0924215863a32f46588215183e32ec8778c7a842b32ec0ec903f192d07ee63d8b3b195d07b61e5887883c73c548d2873c838718e415b41bd82fe214a0d7d0a121d505b61d3918f090504ce24d8fac825f14140f2407b822a012c0268530802f3fd416c400f801e005c03d8060821b04340e1412987fa287c1fb410d83c6242c212891081bf1f14063cfb507121e0a056c21d05750236066828f011101d62ad85730ef900462f6808d0a760a640ff80c103f604bc0ee853b053207fc00f807503f61d1c75585ef13e600442f285ed0bb606f430587891e2e0d8c02f83e102fa02b2008c011021a14ec14c81ff01821c4a008c10d0a7609bc2f780c71f660e9c06f84b900220f2c11f80750bca176c14e8299212207fc00c853713f604640d681b5004604a43db8e411fb2355a094c7c7043a3372008c6210a760a640ff8011003215a2075c6d32089031e2be83cb00ea235475587470bde14ec06383a91e360dac2ed85e509a2005c1a185ed0ab612e43b140758bda14ec14c81ff01d61d1c03a810d050204a41de8133035e27ec1f787e30a4d04ce2f6808d0bde0a6407589f300ea04342f28281143e27d41e483050eda05dc09988331dfa28ba094c5ef021a17940c184730252053e02f882e825314ec14c81ff01820434094812f8c42091a094c5e50bde060c239810d0bb6182c3fd83ca821b0a647ff40eb811a07742f78364811b07742f7853b037a12e414c81ff03f627cc008801f0ab63a340468360815b348c7028e0918ba05b46fb408d8bca176c305860710d101d614e80870a7601d40fd81ff01e6424401081a91e56463c84d811880eb04a477b80870a7606f40d4808d017a28f403a83d2811b07643e14021825e0a740108095010d0086046802106ae021c1228292804302340508553010e07940d480d1015a15b47b481d3029e0082056c087035202340f286410aa2) (ReplayFast.packedGroup 6 0x2b8414383c9064a048c2068f371f9a0acc08280b701c600b40904075823a09540cc828f01ca07c416082b10bfe180455b807486531d9c573430f873a09544b042b587122b9a150c0c71d150a56098827c84ff12fc24c4251809e14da127c2950ac908f63208aac846f3cac010906913e906de06c878d000d067e0cf894f1616017c52d419f945e21440cf82a11616296c553863d036e0f2412889e7049e039415a86b50d721ac4350869704fe191422c8eeb11ca2a8411e8f9903de020c28b809f1db608dc40e427f9616296c55380ff07c21a4c54b838511c908de0e48237023609fc5054251836e0f2407f85e3231e0f820dbcb0b14b603fc1288aa904b6008c1f18aa1118606dc0438a5884a32c2c52d83ef0bc6094412789e6861700f450442bb8576237a16dc0c703523bfc16d41cf8bde1dcc0e743078ebe06d2179c0c705e504a68c781291e6a091c1fc83fd03021f4a094c6150ae604a2166c4230a810ab6063856680f701ec7694267867e0e2c4484265a3261fbc0958267043a04541324267860a085c10e8457028609961838cd1061e335a0c7c4b5031d08264408665070a0e5209ec3fd231e04f20c2c18507120e2c4b84185911e0e1c446414393f63eb42a482668033359c0c2801902863b4c1044019803208260568e1680330064725804f1caa08247344019830a045400c8fba84130c2c7ec41859cc639a418c8d67030a31d4734828b07ba36220c2c20904ca050c6c48d67030a39a47318e1705160b6439c8a630e3e0d541a686cb1cce396c85184631caa2a34753812484cb39a418c8e62841339a47318e4b062e359c01b83eb059e1b0474a8d8920e6385a0a1cd6700be385c104821d0285082670b803b210207ea0c2c4ad2301058e13e884709cd05360a6849a82a723ec85c889882970614424401b8036054c10f820881eb031c0b140d3897a12fc6c340d18656091a063c0f5018e045405482d901a2034c04581a90016017c02a819d1fea052c334858f09e6003c095835f11a503d60d480c7022a02a404a82d901ea1a94045800b00be01540ce849d0b1e09944c2837a8293002c4fb837a81eb002c010887306520b32063c11500be022c09c80f500aa002c0a5858f055a06740d4807901a2034c3aa80c70cd215a41e58f03052e0522063c0770ab2031c54087c518ca38546fe8d2b094e264a063c0c7004623c41eb8ad281eb0344069808b0352002c08a805f00aa06742c782ad00f201dc3aa8ef722560f2c1e080f5036a0f1606f802281eb03d41e28efb092643c21e0c19d0c2a186c31084d1096e0f040da843b00460b343e287f902550f2e02a805f0ad23c0c2bb853c877b008c126c24d1f690a2e77687d900450a260fd8ac480eb0a2403a4261895a3b420c8c2610515007e00f8190876f0f543d0433b80820cea1d3c4a520ed06ee18c81ba872f07ec2ab420b8c82265a104c209044231e2103c0071a4e08a470a41538286054c103801a821b0434318838b04150e462008d2885eb0ddc30e8f268027004c0fd82f5189906de4cd80d9036d0e3e1ba89f500be1ffc01188611f6e096c45a896486eb3dfc1ba83ef10a106de0db800686eb00f43e543718632008a1b5c1dd00110d8e00382231bbd038610e821701c10d5e110821f1919044e252811286970b3c75e8ffa868f27841248a2286870e1c465424d8f060e34126434194520e24528433fa21e095412b8974867b0e3412c432b9e0615dc847424d902a27741268a568653141c286856c864f113c829431b8c8a111a17ac209186d0b96005837480d7190403583ba833b042c0ce40ab86ba0d7c28884488153121c249856f0ef90056054836d013a0c02000c02b04c20a2c000832b1fd20c8400a85fd06921b7c24384d705ca02ac1b942e580020cac130828b06420dec1f989fb04c20a2c000832b1fd200543d484d706420dec233860b00560fcc36f848721e214b400d8d11219e0c3c416401585ca0984145800106560c847f4802b1fce175424384890916123c26b87a9002a0c6c1b082f506620dec1f983e50c8a11cc4fd8659224d0bd67f3848f0912175419082f507e6049487989fb13ee0d1a17ac37f06f60bd400c858285eb0cd417a89fa86370c6c019802f18590c6e623802d19110b96130828b000205ac1954001867e1414130828b067e0cf418d831d05ca12f418280010b020ca419384a10a4a1bbc266871f0d960ba41d5834100fe320c0168c4086831d0c1a0433d867a0cfe1e48261002e0a2a19ec033005e0f24130828b000200ac2c08305063a002c612896705b230bc25e84b9094e134c38f86cb05d23a641d583ad06d230a4613853923523a3419b841708090c9e000831b064e0ca417283ad0942149425e8b7305d10cae61580330fed0ca6625802d19190c9e642802d18850c6e645802d18910b9661f802d19010a2e42c8c3d005a31fa135c5730c9d078e00487be83a73b4c3cc412d8b5607c4145826880eb04747d1400980ea141400440a188ee1cb203ac009063a0c8401e805700be01d47468a4880eb01d404784b10f324204050408f92ce105a03ac075011e02860508d351bba08146df40a1825a0c140508d371a3633d46978d0d09421ce411786d2814302846b782051ad50286096830501423fac7dd873301b23eac32d91a515fa0f7404c841f18a9)))) (q (q (ReplayFast.packedGroup 6 0x22400481eb043a375a0f5c157062e02240198157094e3b220f4cd2d006a044c67a41e7845e012449941d59c2e084c6d941c3910a0f5446c41a587e21a6c7af40dd81b203720cdcf7b0ab21c740ea41979f661c4c8a4418589de24e412589d682e71914407416f8a4a133a0aec4b31a4d05667fa835e82af002470e8d351bba3f640708009060a099454388dc82ab34d41d38d2c826b002c01c81d9052904b61c18084824700442ac40938762024c435401b8a5a006a08fc4b91f65047622d847b0f3d040e00a907c82030a9c0f540ff80162514879842b0889039e0c282ae814f14148c24085814e02140038223041a342a072c0e507ea038c220802d007e0e1c4e840e585b200f402f8f4e80db352c683806d19f5038e02f801707da05547f484d70baa3f9c1a491aa81bb21c404440cf81b20e7c00340b9940a008a05bc4a3083502be15090808147437439e409f83be375c0f08c571a3a076c6c985051bd642643448661005e019c85383591bd201ec003409b84c634a2040c21d040a32a203cc11505b2170c08581110076031c04f807903ba075c04087691d1603742048501048202fc1b3809b049a248c009849f0916245c6ca8e910dc2348204dc2d906da0c1c1de4079813e015403c919d0976026a03cc055007601e404880a280f300ec02a809f021604440f2807901470a8c6e1409b8bf6042c088803b018e0454005809b03ca01e410782a30c92062442b82bf0c86139204fc511010304541384075a012155429a83c280c711b4237861522a101060178774807f010401f823700be021a01fc8fb007e00b402f8062807f020441380411422257c03a803f02b242bc05e80b90cde028a01fc95f00ea290c47d808114222bac11886b30e6e1ac43518827008200b431e819f007e108421c815d1faa2b7c27a82731e6d00fe4af80750e6640c4521808115d6284447d800b005a08c435886a3212a0e2c53a850506c20d9401f80b706660b4c56f856d07460bf44f64075948623ec0408a1115d608c435886a3104e01040168075033e026404f80af20f22b7c21c81df016f0a9484a40af813e033c12a82310d661cdc35886a30d6a1a742d581390c7a17442e984f908424364057852f045610b48148706815f07bc0f880a3877227b204fc255000d01d611886b30e6e1ac435185ab011201d483c8adf033e10e409a40758c7a174c2108135033d01060408a11148600b44d286d70d621a8c03a8aeb053e028c020895e80eb00b452180811422269436b86b50d421ac4351807513da027c0f78f0b12be036412a80ae813f26940168081142220a40cf85110c82002c52186d70d6a1a8435886a300ea27b408e82690a5e169c56f860b02de181c3ed4075823a01d4124812d12be450c575809f15b1028e08e8f2d025a07bc78589ec8103290c04080ff04aa028c4d280d9015f033400340a38de6141401688fb148618f404080ff04aa079c358869701063b6c0e48297033e02640f240818de6017c4af4063871629d2020c0d9049d00b6522802d03d2092418789ee805b020456d80a3015e2bb403186b90b4202dc47e802d134e065c57383cd08ca108402040b7815e2bb404080a3016e460c0b940b7815e2bb403186b50e8a18e4051808115b63f1c1e383b3016b10f40cf40af8146017c47e8a77056a466c05140818102028e01681048103020404f80a323362b9a051c02d0202269a04fc3ed1041020657680630d7202040d6809e81032bb403186b901022bb404fcae7013e2b8405b819e813f23f401689a7032e109408f81230712066c53b408181020f9c17980bf0b2a3b9a040c1a50651018e016845f134d00b647e80b515de29140168ae70fb60e240cf8a77048a258404f806315b6020484b842101c5018e47e802d15ce0e2453b819f01461f6c52280b515de039c1e78063013e040c06590970842108c3d580e515c1027e52280ff04b624b41878aec80c723f4335866d0de21c3c03182cd15c100b605a8aef01162584016889315da027c56d8a4504b618cc47e81a3046a0edc35a409f87c61a4c8d2889a805b29140458961016a2bbc319813911fa29dc034819f0fbe10fc576825b0106027c11a81c3015e1ad435c86b1019619b435786a3026a077c01640b59e562b9c47e819f071229dc22180990a0a055c1b240a381460a7457740a3814609144b040a3948a23f41c48a77033e11843ed8081052e02d4509842104aa028a05ac099053a141414b8a4515de0d845098325066202d4570424581162b9c0d2c8fd071205ce02f8a7681c7108c0718ae082032bbc21488fd071229dc0d2810100be2582080cad51462095435a81730cda04020cdc5a10d5e3c2423283c915b60bac2948a39064a0e4c20340b795ce23f43ed8389016d010657388fd00160e243ed8a77033e14140cd8ae106620bbc176835b06c2010416987ce833723f4166863715de066c4d341e984ae2bb20cdc0c701321352091c4610fb5018e38788fd034a0cc404182a7013e018c08d894115de066c2a089a708420bd407186ed05c22b6a082c0d90fda001a072c33105e9038e17583310dd902de1228a7681030f2423080ff220a44741ec8a77016e02043ed85710ea244ec3c783b4816f118428a81e88103008449b402d934e3cac57781ab010221343b8843f2186284c50c846f06c2) (q (ReplayFast.packedGroup 6 0x341088daf1b5605dc02d83ad1b52094418e814b20b5016e56c8ad7084a2682006c5710ade349405b800d00b600f4495885d0f6d02de02f87b70dbe404442e4075807e190400e83bb0aa2154c03a819e816b0a0406c8227019e213c00386bd019a05ec35a895b0d42450c14c8162810700fc00e84c7016a1cc2034c08d02c100762a88553046e00b417f8021003a1084041844100d2222412a81b680d3020c2a98551046e067c51280688107154c2a882370fb500762a88553046e1f6c2a88553005a08dc17f8141016e15442a9802d010608dc01081991d761ae435886750d2e00744778f5f0392466c06c878d0112051c7838011023616fc45d401d828202dc2a88553005a3aec35c8675046e0e140cf8f21003a283c1d28956828315442a982370042279205bc5510aa600b411b8021133e15442a9802d046e0a3c17f408d8c160eec22581d1048901d62b88609048900fe2db8021007e0584228403f804202dc03a808d0d461ac4016803f1d5228aa05bc08d0d461ac42db85db0bb200842208141016e00b40b08ea8811b16d42db85db0bb2169c010815f011a110406c80b702c202240b182d503de05d20bdc979124d05d622080d90109057e2db85db0042057c06c80b702c202240b8c78d02d70e3401640b781b202da0b1c931019a25fa046ca4315be284441489a51f4a14bc4f681ef1e160364046895e82c30a0c147897e82bf186c32085a3005a11841fa838705e5057614681c282b7031c13441518566113208bc0e90eb9025e0ee8096821f0cec0bd410584e2090a07fc151070e0bb203ac2c3034e0b040c9405380ea014a06ec2e107160d0a03ac0ff00ea043c082864507e6177c79488c701b9043e07f855900ea03fc053826507ca041e3019010820b156407fc117020a014c087808b04ce029c03a80ff000e08bc103410580a6045c03a810507e600b41c581b7063615e2082c117020e011c19f8104820f0e2c0238106822f045c4e880471446250c12a8276822f235c01689b300ea13d40878a2301160f2408b88e111be207c442411794f6068c1e4832f14f103760ef80dc821f043c03a87df0c8a0f941f981ab10be23d426b831b09d2468a087c50505ee2552083c891036d03fe543826481df05746f54075815601d40ba40ab815602fe2888161119d02ae2ac80e912ce1914193407581de02ac05f81fd0a7e122c249914903f2120c28281db03be139c0c383c300e903be05580bf03fa122c24b849303f2120c14e85052022035c24581db03be058a074c50500a501d616c8074817f02f4060850500a6041c4fd40b98efe02b464340ab8a0a014c2f1918f015602fc30a8f3500e902ae05580b90a26014c0bf81810306091c30d815b03fe076c0ef827c817f11d402940b980a6190c05c815f08e102e6029918f0bc606b403a40ab80a6469405585e3017e10c423585451d5602e403a40bf8156178c7538075032a1fd43a58eab1f2a07d41d440b981de10dc08c40ab8bc611b447384310a8a3aac03ac8370171014e02988cf03be144405580ff05b601d47758967021e015402c837b054203a434880bb017e20fc17e82a5021a0a12074c37b00a601d44b38eeb03be03fc16d88cf0a22076c0b481bd06ee24bc13e834f021a03a40f48e28821f01d41ce80fe80eb03fc467850f0a120b2c02983c5036a014c07f88cf0a2202ac28780f100e903fe4fd8f83015627ec46781db03be14442ac80531dd603fc841808481ff143c28482451dc609e413e81fd030e091a055c8cf0a22143c28481df00a602ac16c86470f32067401d8fad1076013c49080ff004502ae02980ab03c20ab4467851103be029c1bd835d0662043410d40ab919e143c28481e103be076c0298353069e043c16d80ab20f60b2c4d4410f919e0d3c0ef837b0f321e447d6405383be014c08b810f1da5045e3cc805380a625740ef81171f5a414c29d8084822f2574029804d009e0834829410f821e135c025804f06f20dea087c3ff00a725740e989ad119e015408a805912ba074c4ec8303021e077c101839d07da076c08b816b00a6138c0b8844901c30dfc0704053896a063c29d826300a608dc00a841680a70624029912302c608020c7c2af031d0c0e4ae855903a50a9619882a483a701540ef81d285fb233c1a7911285f31f5c4ca87ea85eb22fc2e28e650b0e3972179c02d11ae0bbe1c6803e85db0e2444f40c381862302117c315045d0bae0048d2c85c30d044664037806200dc62540e181c20b8469282191a650b86111821d1bb5038666a8c8901c2001a166c8c701b90b060d1889c816f432422880888017002c05b42ab80160aaa035c00b00d50afe0058302856b002c2a34029801600a20a5c00b02950ace005839881af002c06b42b180161daa098c00b02610abe005877a854f002c3e642a58016204a150c00b06690a76005851a852b002c437428780162092139c00b09e109c6005857a84d3002c3c340278016009a131c00b0e21093e005864882e3002c0b8424b801619a2122c00b0ad908de0058590846b002c24042318016101206dc57301b508be68e82291bdd08ae6fc85251bf5026e21f827681031f24040809a841f337417c8309062e337a106c5391499011e02386dc822700d408941f1801212320f5c3170f8907a60ab8009011207ac0f48d1a83d7) (ReplayFast.packedGroup 6 0x8b410483ef052501ee8be85251c6e42346c1407791463512039c92500e601dc0b28d6302ae0b3c22d86c309be19346a984a906a2357a03bc073006a33f43d68c8c806b01ec03b8351023a00d464086ef190501ee03d87a502a901ee2e7817880ef034c3d38c8880e724946a28cf71a76350c175903d213a137c3918d3d0c9a0d442548d40801f0c140078fd9072101ae3ef82cc80d306a4063811880a30e2c1c3890e809f21fc016404580fa0a8a020c0ad06ae359a019c2151c7100be7ec8d26805334a4012880b08f6116a013c07700a100960188804803b001400ccdeb003203a402d8dec803300146f5800f1a3a104c00c826504be013c769800702121a14326809f1bda15346c981d70446078a00cc005003237ac6b884bf001e3474209802d0a4a37b400e8045009e378c01286810d061b2c74a86fd05d214641c283ab02ba027c0114025a126078462b401d800a37ac007802d0a4a37b400c8d1d082622a40308fad18ae00ac00390930d021a247508661013e315c2928ded045237bc05f84b503b6364c148801d0eb6077c6f490a71bad00768128de48033011c007cdeb0a0a37b429283051a3a104c6b8909d042a1c8c62b864d03b209846c94005801e00a40028019003a0d34087838e803b00947bf801900460d2400e8319061a0f5c6938df3005e04941c58ea711f50076012803d1e9e0072012c023060a0c7402f8025004e016c6304027a32208543408df30d9635dc846847d06ce0f54136401d804600f440482f9042a38541148213000e02bc6d84019807a006400e8e8d0032007401180a702b20c1418e80271a4237e410a8c5a804f00cc0208d27035e347a00ec02310120be40208914803300641c783550b02008c01e80a7003a0dec3c8809d061602640348ff506020bd4035837b06ee2dec0c4802708320a1c780810c80d7187486082a706fd01a61b986211f3a06d200ec581004600f4053831d00be0b4c39e91010a4a08ac0b38df308c60da456382e505620e8455a401980320d540cf4019a1ba1cc4237846d02fe184c0ec81dd001209f43684005801e00140538019045600b200cc00f00320072032c2d910ce2a6200ec01d005900be0118319061a31847068df3005e0b240928e1501ea3a9c7cf87b101fd00760128023014e149463091911aee1a0436580690692059c231801d061a0e2c6f981251d4e0394487401d8046029c0b384630a4a35dc63091910d021b2c03486890cc23a2429184ad003a37cc23e81c5211a0ebc0528385085e0fec75a80650276040200ec31d024a03d47538071003a2a32034c37511da0e141c5908d14c60c746f94019801e009425681b3004600f41a68bf300e606c40ad8367024a00642928df303ba07641868d771b32130c024908d083a138433e86d5045a14ac3458109000e3c4c4ea4019869a0dd45604005814e001400c403398c206ec62c4005804600cc0208c61000a385416c819f06aa383423185c915d203245784005804600cc0208c61095a0014752900d1c1a173c1b54041895a0102002c4ad0e561cd4750868b021239cc00380051f3e0da46f940338a4a0c6405090ea805300a402d8d2704520dbc00340299fd2016c70a4025814e00661c8802c801f029c0348dfb001e029c7f485d51fce122c1a483210252245a007c0a700d237ec69480250052013c0078019000d003e01e80a7001d00a60538d79007a37d401480550066001c007c865001e0a8c0ea4033814e006601e82291e9e0062014c03d1e9e01aa012c05f00ae029c18e8df51c26008c18c80691bf634a401e8d7900d612e4012802906ce4234365871f0a3202042c08fb2805334a40038033097235e46fa8e1300460c6416f8e6d1c1e318c09f80291c060b146d982d706c500a625c8e6d18c637d46bc80490572008c29c8029210a0ea46cd80b1024100a629c84b905be3a3419c8337082a094c1188029011e1cf2012c4b9014e35e401e8f13004a36cc1628e031fc60ce4127406b814e384c0118319094e00f400c82d9051608a41a280070e3e1b2c23e82390756380c03f80a3229501a60538d2900d601ec0538e1300d6008c18c8d79097e34a404181251fea0b6414586fb0576281c0cf91a5218601a44a34083814e35e47098023063234a46fa90a30d961c7c28c8581051612e44328fb3010101ee0538e131af2008c18c8325094e0c746fa90a30daa1a2c73980a7005e318c0ec80f880d7029c1928fe9003201ac0538d2900eb08a4003406b864200f403d8225022a04cc04c862a80d300bc43a405b8a4a00b201fc23b04f5008602f817c803b002c10587a909ae01aa008c00b05b100360058641047a1ea407485050bee466c09b400b8aa60084320803f003a002c2f7800d00d20234228400d801617bc01f8641003a0eec26380ab0c1615c40068e71005900360c280e3030a017c02a83470a6e1232005c083007e190400e860b001628fc12488ad02d627b2005c553007e00742638641077615bc010860b0ae2020c05585f90022008c05a800d0aa23be439f800b048a136402d8e0d1b5e383c70084a10046349403a80e51bd101d629982bd03720c5c7eb86bf116e19fa005c03b0015016e010808302a60bbc016400d804200fc320801d0c160eec2b88083098e02ac2fc8011004602d42b785510aa605a400380752352))) (q (ReplayFast.packedGroup 6 0x4c0028ff50159004e01580350076004c0ee829b00aa0a8c259803f803a085c1028db6802b0774006808d1dd60a6c08880c70076015415582a3049e09cc09a850112121b448cd801502a207c40388284802700ac01a8111033a014c01c801303ca027c01d805505560a8c05d819b1b85004e0eb802b006a00e4009803b00a6156405785c3096600741028c511b8a1de46c740138056075c01a805300f2004c7ec803b015e01d2009c0c7053e0974046803b015e07ec009806d00ea0a241cd83171b3100e6088819d011a014c0088eeb073a0b64348803903ca027c08880c7011a00ec02a82ab04e61a9405d803f0abd00e6063823b01ae0a7a01ac03503ba01a404b4035806a00ac01c8097040a08740228f0300c232940f58ca0808b025c0348123015900d60158039012e01a40eb839d043a081477582d9002206f402980451fb2083c4d880a9202200d4773816d0475011603d8ca104ba3ffa01cc05300720774034801d000e0d8c1118d6f0166055a01cc053124a064473986890d8e00ac0358039009227d201cc09700a600e449281911ce61a24363806b042e08740448edd06c900e601583f3009600e40ec81dd00de09ac3cc8085001a180c8a48fff018a0254022404b80560fcc4fa819100a6249473986890d8e00ac1f9882f0142025c1f6800b0c0640440c88053124a39cc3418e950b02085c102821d0112012c0308ca11de6328a025c00b0d4a180c1f985431ffe131c04a81170a3d00ae4fd802b024a00148858217040a0874026804b001205340568fe90972065c1208061194a328c188882c8057195c0158097042e087404480a3106a2484056820f231e40444da84c503d9028e0158097042e087404481dd040a028c40c80611942329418b882c814727ec01582d9210609748a4918f00a6085c10e808903ae01ec7ec820f0152404203dcc2319b20e6c64d402b8056067a035c19100a60282015c053124a27ec015817f030201ac03d81d903ba04b43cc808504fa452430d824680f7014c0c88e730d121b1c052406b805606044fd871300d607743cc9149010900ae4fd802b00f607743cc808522921c4c2c94069842e01a203dc02b00a624940c88e730d121b1c052806b80a624940c88e730d121b1c4fd87130142002c8a48603012e028c3a683e52021018616e8876805727ec029818d009a22a4015812d0f3202140f2877304ea463c1fe8799001a166412883f904ca01aa015c053124a0134030802b1ce61a24363807b014b0ffc01b80a080f7014c492804d00c200ac73988a921e603f403d40a386fa20b2050c0ad00820b4400e407b8b021a04365805306ca0b9c05085990c06104487e836704ca00b47ec807a81431a0c74a86850c9a2494056804102de03ba04fc29b05c502760e5824481330fb408184e2812f12cc00e401f8ae63f3c00f82b480ff01fc389402380460234003409194a623ca031c891071a018c12c408f8172008a013c02706bd023608a903100063b4a029c0e90042014a041c7a90a6d00ce2ac8033040d01fe07980f7056a1eba03ec0dd018501de1f785e2806702b40194075929a0e5c4a84073806e0ffa028c051160e0e24489406d83f60752034c21d0111016e0a189fb0082420c0404041808234a403a8e16809300841f98558804f0db40134045801a1e6483d8f55052a038201bc0210ab100d6078806880430084064843d0eca008417d80211e42190c010843d1fa23cac06c8f77030200d42858f69010a091c7ff4035801a12c411a916480431b740018011004200a2018c03100521414020805b0067322c1108d64806302b4014402f805e0072014c505005a0e4400e83051fb1003e19f88191259000e0148305033e00c47ec85050642024404c805700ba017c18f81d903ba000c1df80331a6e003c039833f05460fbc0068097038100ce1828fd90a4a036401a40038006055a007c3210a0a003c18280311fb2249402f831f1a9a33f401986bf1d6500ce182807e8007358c0368d071aa613841a88d5f0b9e07dc260872b0006059474d81cd05463452018c505064200a400e803100ee077410b883d02ad00c600e8029033e024402e805f067e09ac4964029805200741908505033e0d9402f831f060a24940188077006e1a0434186cb1d123a540198e3700fa360a019c5251c7212f46c2917d09a6012449983670b020232018c031006635145ad8d3b097a411481e80fb0e3e1c8c26d84dd1a061b2c744864d08f2075c67b82eb01d642340e285c704660692019c925006e1a0c74a9041006631aa01bce732126085c0c88f1118cd00c64928d431c8e31b471b8bcd037e424c26d84e109ba1a043428da10d963a24326847903ae00dc6c140298a0a0c840cf835f00ae017418f83051fb22494041802916de352c6b18c4901da00c435f86c3095e116c3658e890c9a341c26d84dd08f2075c67d803782ae11f484681c5155e171c2b581a480533f64014803719f21ef461940379fb2232484e8191006e00c438f8723187e3a2432681e71da230dc0228c34810714141908925060a3f6402f831f001e020c2928d4d006e12f41678cfd09321afc02485810d963a2484681c706ce0236116820881070c141908505001e3f6402f831f1a96358c62480ed0d7e33ec03fc6cb1d1201f602484c3211a071c1b38381070a) (q (ReplayFast.packedGroup 6 0x12ac49d813904ed003604681dd032200040018007000a00342cb80010f26000c010860320221a943228581000e00144fd8011105a08b440c8105210608fc14b84eb10e20d9c035841d01550036029802114f6296c4a18a2304aa026c018400b8142029c2e7807a800f000c00280070016005c133801e8017001c002800b058e099c00e400b800e002600080050006191404689fb21e600f47f484d704d6006a003c001000a000c004801f0256001c13340098012000c002813d004d002600180010f260994010810702e5001e32281448003003c0008003000a001c0058008800f003c00380018002000c00290f313f6003400782d9002a02140148013229201fc46340158006195a009c01f05b202140149149043209ac04e8069007a0c5c056400f800200141e4800313f602340488085127a4522005c02d01d2463c4a28050800f000c002800f003d00060028003000201841374001800a000c0a181dd13f61604000800b000e0a5c008882d1032004c84182d880230074017827f00e1001e00580050006050c0088015105a012c0034015a31e024c438809c8017001400181d703ba03a4005801102720a5c02d80130e9a0074051807901620aa2009c005000624f2008c3c9000a000c008893d0e99004602180228017000c00289fb003e0b640058297210620643a6400b80060014008801f03ae0774074829f04ba0adc2b98fcf22160092002c0050026000c02c8015073a002c01081ad07e6110404581191dd60b640b488c7039e00a2005c00500062742002c013000a0fb41e4800301ca002c048800d0c064044132400b80260014072805900aa0fb4001800b0066092c015400b80061904005808304c900ce009800501ca016402a8003053e04c4015c09904c90016009800300a603940024025804a01dc03280971dbe01d2012c0af062e00fc04a40158026000c00a8038802700ac0108003005a014c009808d009200cc29280408027004c001802b0042022c4638025014200a401a87c4804b016402a802b011606b401080130006014c0ee81d7053e0974098802502d21dbc3e2807b003a028c76f8078804b022c0108a7b005a014c01a87c500f6007427c82c7004a011201ac08b086e3c0a015c013000600b402982bb0166095c03e40138006011c009814f049a009e05483150039004e001801f0026009c06f8f03231e047c0da808e804f007c09585c101bd004e02c80550006014c088810b00260084013809f054615646e140278006004c0cf8021018e045402c805503ba0a7c09883db004e10dc015402780a6009c09540138196000c01a81150216090479a89bf01a207cc3108013025500d601a80df01520c5c00e4035849a008a018c07b00da17240534029806a028200fc371015100160028313015d000e01b805f0052017400180db0309000e2828029006e000c018800d00be0c14042803504320294034809d0156128439c87270d8e00ec02780ad01da02040c2801f024d013e00182d9001a11fa01dc3050a0a00a40188003006e00d410c8069014a1284055809d0e721c9c36382d9010a14ec02b8eeb001a00ec36880ad026a03b4040403580c602240ab8035022601ba01dc505006e000c16c8031001a1be201bc0370052141402f803111220cfc02b833d010e06ac0d085590f32370c01d82a2806f141402f803100520174523803700c10016002804e816700141c840b1800a1002057c0050fc902b60028c7e8157001463b40a9800a349a053c0051a4902960028c8c8147001461c40a1800a346a04ec005190d025e0028d3e812b00146244081800a306a03dc0051a5101e60028cfe80ef00146824075800a3112038c00519e501be0028cf480db0014695406b800a3202034c005191501960028d5a80c700146984035800a0baa018c0290062017402b805f0006259c0eb803500c61d3440c8713231e030419180a9057e067a031c031005201dc02f8184806b017c00182d9002200d4031847f1031018e3a68028806b000c16c84b90eb2018c04e403180be00c40018035005100c6014805f00c200dc0184063800600f40324061867e0cf44484051800a21fa026c08d0a06067a025c02d05e20e3444480cd112d011600281dd00420a7c0eb8559150209746b38d471a120d2c626402b811a008414f81d70055010e0b8839e807f00146b18edf1a0d00ae02181ad099611d2009c0430291003e073807d04b60142004c7c504dd00160028029001e01a410b8009060a015c009802b00ae0cb405e82b4802700a410b8009043e0c144ed802900d200ec10b8009060a04bc009802b9fb200fa009d0910b5a1a42007c0050052000c0ee800f002600ac02f80359e220cfc0318920805700a410e82050a0a0c14018811f0055004e002805f001e0014001803d03ba00a400980d91e223f0406d874c802700a410e82050a0a0c14009802b8102018410a8c1c8027000c16c801108fd003e002805f001e004c002802900060cfc4908891006a3b740158a2d067900d601d8034801f001402f8013000a000c16c80111dd600ec0148f1101aa00ac40c823b001e15e47e083e880571c64196401383ba064400280030a0a00a44928e730d121b1c10e830500260b3c66b858919a5004e7ec8c2319ae0f7464a4005802600f40158865000a00d605781fa8057) (ReplayFast.packedGroup 3 0x28003000200840038a7b00a6002441a800b0006001c0168001004229ec0298005001220d400640098012000c02980010042001c53d80050bc620b4007800b8142002c04d89ea801f000c0008009000a001c2f1882d005a008453d8053001b01ec27c801d09ee07740eb80a300f2019c076893b0d7e04e474d818b053d00260018005079200240488073000600241e48091011a02140038001004200142cb82cd009a00344fd9148801b000c7e788a880130234001805300020084003802d000a00242ac883501620102004c00903ae07740018053000e001400688350032028c03c807b00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23744 : (runProg 6 (evenMask 217) (s23744,get4 s23744 0) p23744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h42 h68 h84 h86 h88 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1287,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1287,Z1287⟩,⟨Z2295,(R Z6679 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z7674 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z247,(R Z4738 u72 72),Z247,Z247⟩,⟨Z1500,(R Z5776 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2521 49),(R Z7044 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3488⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4888 u42 42) u72 72) u106 106),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1815,Z5864,Z1815,Z1815⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7191 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3745⟩,⟨⟨(R u79 Z743 79),Z5134,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2038 40),Z6310,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3071,(R Z7351 u83 83),Z3071,Z3071⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1304 26),(R (R Z5708 u38 38) u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4767 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5796 u38 38) u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z7097,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u15 Z630 15),(R Z4980 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u68 Z1859 68),Z6067,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2860,(R (R Z7230 u82 82) u92 92),Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u15 Z765 15),(R (R Z5172 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2125,(R Z6475 u92 92),Z2125,Z2125⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7450 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4652 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2390,(R Z6909 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7759,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4849 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5814 u38 38) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z7118,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3633⟩,⟨⟨Z690,(R Z5010 u96 96),Z690,Z690⟩,⟨Z1919,Z6135,Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R Z7253 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩,⟨⟨Z934,(R (R (R (R Z5474 u38 38) u42 42) u87 87) u106 106),Z934,Z934⟩,⟨Z2237,Z6530,Z2237,Z2237⟩,⟨(R u127 Z3166 127),Z7586,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4164 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4690,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1464,(R (R Z5758 u38 38) u120 120),Z1464,Z1464⟩,⟨Z2454,(R (R Z6979 u92 92) u116 116),Z2454,Z2454⟩,⟨Z3378,(R Z7846 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z512,(R Z4867 u72 72),Z512,Z512⟩,⟨Z1765,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z7144,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3689⟩,⟨⟨Z718,(R (R (R Z5039 u42 42) u106 106) u120 120),Z718,Z718⟩,⟨(R Z1974 u104 104),(R Z6199 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,(R Z7289 u82 82),Z3018,Z3018⟩,Z3882⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5610 u42 42) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2267,Z6587,Z2267,Z2267⟩,⟨Z3214,(R Z7642 u92 92),Z3214,Z3214⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4520 u38 38) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z1292 26),Z5671,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,Z6687,Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z7680 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4744 u42 42) u72 72) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1506 26),Z5781,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2526 113),(R Z7049 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R Z591 u4 4),(R Z4896 u72 72),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1820,(R Z5870 u120 120),Z1820,Z1820⟩,⟨(R u86 Z2789 86),(R Z7201 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z2048 40),Z6406,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3091,(R Z7397 u83 83),Z3091,Z3091⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4594 u38 38) u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1308 26),(R (R Z5714 u96 96) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,Z6895,Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z7723,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4827 u72 72) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5800 u38 38) u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z7105,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3594⟩,⟨⟨(R u79 Z647 79),Z4986,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),Z6083,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z7236 u82 82) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3800⟩,⟨⟨(R u79 Z785 79),(R (R Z5176 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2134 u106 106),(R Z6487 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7569 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4660 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1395 26),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2397 u106 106),(R (R Z6914 u82 82) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3317,(R Z7767 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R Z4854 u72 72) u96 96),Z455,Z455⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5820 u42 42) u106 106) u120 120),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2645 u83 83) u116 116),Z7124,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3641⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨Z1955,Z6154,Z1955,Z1955⟩,⟨Z2965,(R Z7260 u82 82),Z2965,Z2965⟩,Z3862⟩,⟨⟨Z1023,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1023,Z1023⟩,⟨Z2242,Z6551,Z2242,Z2242⟩,⟨Z3194,Z7604,Z3194,Z3194⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4704,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1470,Z5764,Z1470,Z1470⟩,⟨Z2493,Z6987,Z2493,Z2493⟩,⟨Z3397,(R Z7852 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4872 u38 38) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,(R (R Z5848 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2732 113),Z7166,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3694⟩,⟨⟨Z722,Z5043,Z722,Z722⟩,⟨(R u40 Z1978 40),(R Z6215 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3036 63),(R Z7296 u83 83),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3899⟩,⟨⟨Z1142,(R Z5621 u38 38),Z1142,Z1142⟩,⟨Z2276,Z6599,Z2276,Z2276⟩,⟨Z3218,(R Z7648 u92 92),Z3218,Z3218⟩,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4538 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1296 26),(R (R Z5689 u42 42) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2329,(R Z6703 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7684 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4749 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1513 26),(R Z5786 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),(R (R Z7056 u83 83) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3506⟩,⟨⟨(R u68 Z602 68),(R Z4900 u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1826,Z6030,Z1826,Z1826⟩,⟨(R u86 Z2799 86),(R Z7218 u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R Z5150 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z6438 u116 116),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3095,(R Z7423 u92 92),Z3095,Z3095⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4610 u38 38) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1349,(R (R Z5719 u38 38) u96 96),Z1349,Z1349⟩,⟨Z2376,Z6900,Z2376,Z2376⟩,⟨(R u63 Z3267 63),Z7729,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,(R Z4834 u72 72),Z406,Z406⟩,⟨Z1629,(R (R Z5804 u38 38) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z7109 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614⟩,⟨⟨(R u79 Z658 79),(R (R Z4995 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1899,Z6098,Z1899,Z1899⟩,⟨(R u49 Z2927 49),(R Z7243 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3814⟩,⟨⟨Z811,(R Z5187 u120 120),Z811,Z811⟩,⟨Z2211,Z6495,Z2211,Z2211⟩,⟨(R u127 Z3151 127),(R (R Z7575 u92 92) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4666 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R Z5747 u96 96) u120 120),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6961,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R Z7788 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z486,(R (R Z4858 u72 72) u96 96),Z486,Z486⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5832 u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2670 u20 20),Z7128,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3647⟩,⟨⟨Z706,(R Z5025 u38 38),Z706,Z706⟩,⟨Z1959,Z6167,Z1959,Z1959⟩,⟨Z2992,(R Z7267 u82 82),Z2992,Z2992⟩,Z3868⟩,⟨⟨(R u86 Z1058 86),(R Z5598 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2250,(R Z6559 u116 116),Z2250,Z2250⟩,⟨Z3199,Z7629,Z3199,Z3199⟩,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4714,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1480,(R (R Z5768 u42 42) u106 106),Z1480,Z1480⟩,⟨Z2503,Z7030,Z2503,Z2503⟩,Z3451⟩,⟨⟨(R u79 Z545 79),(R Z4879 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1799,(R (R Z5852 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z7172,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩,⟨⟨(R u15 Z730 15),(R Z5051 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2022,(R (R Z6222 u82 82) u116 116),Z2022,Z2022⟩,⟨(R u127 Z3050 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3955⟩,⟨⟨(R u26 Z1236 26),(R (R Z5636 u42 42) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2286,(R Z6619 u116 116),Z2286,Z2286⟩,⟨Z3223,(R Z7655 u92 92),Z3223,Z3223⟩,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1300 26),(R Z5699 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,Z6711,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7688,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z293 86),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1535 86),(R Z5791 u38 38),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),Z7071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R Z614 u92 92),(R Z4910 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u40 Z1835 40),Z6050,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2826 63),(R Z7226 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3771⟩,⟨⟨(R u15 Z761 15),Z5156,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2108 u42 42),(R Z6450 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3109,(R (R Z7431 u92 92) u116 116),Z3109,Z3109⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4622 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1361,(R (R Z5724 u38 38) u96 96),Z1361,Z1361⟩,⟨Z2383,(R (R Z6905 u82 82) u92 92),Z2383,Z2383⟩,⟨(R u63 Z3271 63),Z7739,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4839 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5810 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z7114 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3618⟩,⟨⟨Z671,(R (R (R Z5005 u42 42) u96 96) u106 106),Z671,Z671⟩,⟨Z1906,(R Z6122 u92 92),Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R Z7247 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,⟨(R u127 Z3162 127),Z7582,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4150⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4676,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u26 Z1410 26),(R (R Z5751 u96 96) u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6973 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z7811,Z3328,Z3328⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4862 u72 72),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1760 u106 106),(R (R Z5839 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,Z7135,Z2700,Z2700⟩,Z3663⟩,⟨⟨Z714,Z5034,Z714,Z714⟩,⟨Z1970,(R Z6190 u82 82),Z1970,Z1970⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7284 u82 82) u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3876⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5603 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2260,Z6567,Z2260,Z2260⟩,⟨Z3209,(R Z7638 u92 92),Z3209,Z3209⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4726 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R (R Z5772 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z7040 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1810,Z5856,Z1810,Z1810⟩,⟨Z2764,(R (R Z7179 u82 82) u83 83),Z2764,Z2764⟩,Z3729⟩,⟨⟨(R u15 Z737 15),(R (R Z5120 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2028 u104 104),(R Z6230 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z1282 u90 90),(R Z5647 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2290 u106 106),(R Z6663 u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3227,(R (R Z7664 u92 92) u116 116),Z3227,Z3227⟩,(R (R Z4488 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4510,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1289 26),(R Z5659 u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2300,Z6682,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z7676 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z258,(R (R Z4740 u72 72) u96 96),Z258,Z258⟩,⟨(R u26 Z1501 26),Z5777,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2522 49),(R Z7045 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3489⟩,⟨⟨Z588,(R Z4890 u72 72),Z588,Z588⟩,⟨Z1817,(R Z5866 u120 120),Z1817,Z1817⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7192 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z744 79),(R Z5135 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2039 40),Z6330,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3085,(R (R Z7359 u83 83) u116 116),Z3085,Z3085⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4576,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1305 26),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2351,Z6891,Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z7700,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4803 u72 72) u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5797 u38 38) u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z7098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),Z4981,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6071,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2862 40),(R (R Z7233 u82 82) u92 92),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3795⟩,⟨⟨(R u15 Z766 15),(R (R Z5173 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R Z6478 u92 92),Z2128,Z2128⟩,⟨(R (R Z3122 u92 92) u116 116),Z7482,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4654 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2394,(R Z6911 u82 82),Z2394,Z2394⟩,⟨(R u127 Z3293 127),(R Z7760 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5817 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z7119,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨Z691,(R (R Z5014 u42 42) u106 106),Z691,Z691⟩,⟨Z1920,Z6139,Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3859⟩,⟨⟨Z935,(R (R (R Z5481 u42 42) u87 87) u106 106),Z935,Z935⟩,⟨Z2238,Z6535,Z2238,Z2238⟩,⟨Z3177,Z7587,Z3177,Z3177⟩,Z4166⟩⟩,⟨⟨⟨Z194,Z4694,Z194,Z194⟩,⟨Z1465,(R Z5759 u38 38),Z1465,Z1465⟩,⟨(R u40 Z2465 40),(R Z6980 u92 92),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3380,Z7848,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4868 u38 38) u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1786,(R (R Z5845 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z7151,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨Z719,(R (R Z5040 u42 42) u106 106),Z719,Z719⟩,⟨Z1975,(R Z6203 u82 82),Z1975,Z1975⟩,⟨(R u63 Z3024 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩,⟨⟨(R u86 Z1122 86),Z5611,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2273,(R Z6591 u116 116),Z2273,Z2273⟩,⟨Z3215,(R Z7643 u92 92),Z3215,Z3215⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1293 26),(R (R (R Z5673 u38 38) u42 42) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,(R Z6691 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z7681 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4745 u72 72),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1507 26),(R Z5783 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u68 Z593 68),(R Z4897 u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1821,(R Z5872 u120 120),Z1821,Z1821⟩,⟨Z2796,(R (R Z7215 u82 82) u92 92),Z2796,Z2796⟩,Z3758⟩,⟨⟨(R u79 Z749 79),(R Z5144 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z2049 40),Z6410,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3092,(R Z7411 u92 92),Z3092,Z3092⟩,(R (R (R Z4023 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4596 u38 38) u42 42) u106 106),Z35,Z35⟩,⟨(R u26 Z1310 26),(R Z5715 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6896,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3264,(R Z7724 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4828 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5801 u38 38) u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z7106,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3595⟩,⟨⟨(R u79 Z648 79),Z4987,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),Z6087,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R (R Z7237 u82 82) u92 92),Z2912,Z2912⟩,Z3810⟩,⟨⟨(R u79 Z788 79),(R (R Z5177 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2189,(R Z6490 u92 92),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7572 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u26 Z1397 26),(R Z5738 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2399 u106 106),(R Z6915 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z4855 u72 72) u96 96),Z459,Z459⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5821 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2664,(R Z7125 u116 116),Z2664,Z2664⟩,Z3642⟩,⟨⟨Z702,(R Z5018 u120 120),Z702,Z702⟩,⟨Z1956,(R Z6158 u116 116),Z1956,Z1956⟩,⟨(R u26 Z2978 26),(R (R Z7262 u82 82) u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3863⟩,⟨⟨Z1038,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1038,Z1038⟩,⟨Z2247,Z6555,Z2247,Z2247⟩,⟨Z3195,Z7611,Z3195,Z3195⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4706,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1471,(R Z5765 u120 120),Z1471,Z1471⟩,⟨Z2496,Z6992,Z2496,Z2496⟩,Z3432⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1796,(R (R Z5849 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R Z7167 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨Z723,Z5045,Z723,Z723⟩,⟨Z2015,(R Z6218 u82 82),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z7321 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3903⟩,⟨⟨(R Z1153 u24 24),Z5630,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2277,Z6607,Z2277,Z2277⟩,⟨Z3220,(R (R Z7649 u92 92) u116 116),Z3220,Z3220⟩,(R Z4460 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4542 u96 96) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1297 26),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2330,(R Z6706 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4756 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1516,(R Z5787 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z7057 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨Z604,(R (R Z4901 u72 72) u120 120),Z604,Z604⟩,⟨(R u40 Z1829 40),(R Z6034 u82 82),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2800 u120 120),(R Z7223 u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3763⟩,⟨⟨(R u79 Z757 79),Z5152,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R Z6439 u116 116),Z2083,Z2083⟩,⟨Z3096,(R Z7424 u92 92),Z3096,Z3096⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R (R Z5721 u38 38) u96 96),Z1350,Z1350⟩,⟨Z2377,(R (R Z6901 u82 82) u83 83),Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7731 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4835 u72 72) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1630 u24 24),(R Z5806 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z7110 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615⟩,⟨⟨(R u79 Z659 79),(R Z5002 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1900,Z6099,Z1900,Z1900⟩,⟨(R u49 Z2932 49),(R Z7244 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5189,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2217,Z6499,Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z7576 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4668 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1404,(R Z5748 u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6970,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7795 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z496,(R (R Z4859 u38 38) u72 72),Z496,Z496⟩,⟨Z1750,Z5833,Z1750,Z1750⟩,⟨(R Z2671 u20 20),Z7132,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3649⟩,⟨⟨Z708,(R (R Z5026 u38 38) u120 120),Z708,Z708⟩,⟨Z1967,(R Z6174 u82 82),Z1967,Z1967⟩,⟨Z3002,(R (R Z7269 u82 82) u116 116),Z3002,Z3002⟩,Z3873⟩,⟨⟨(R u86 Z1059 86),(R (R Z5599 u38 38) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2251,Z6562,Z2251,Z2251⟩,⟨Z3200,(R Z7631 u116 116),Z3200,Z3200⟩,(R (R (R Z4344 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1490,(R (R Z5769 u42 42) u106 106),Z1490,Z1490⟩,⟨(R Z2504 u104 104),(R Z7035 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3452⟩,⟨⟨(R u79 Z550 79),(R (R Z4880 u72 72) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1800,Z5853,Z1800,Z1800⟩,⟨Z2750,(R (R (R Z7176 u82 82) u83 83) u92 92),Z2750,Z2750⟩,Z3725⟩,⟨⟨(R u15 Z731 15),Z5052,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2024 u104 104),(R (R Z6223 u82 82) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z7338 u83 83) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3963 u120 120)⟩,⟨⟨Z1273,Z5638,Z1273,Z1273⟩,⟨Z2287,Z6627,Z2287,Z2287⟩,⟨Z3224,(R (R Z7657 u92 92) u116 116),Z3224,Z3224⟩,(R Z4478 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4561 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1301 26),(R Z5702 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,(R Z6884 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7692,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4763 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1536,(R Z5792 u38 38),Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z7072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨Z618,(R (R Z4914 u42 42) u106 106),Z618,Z618⟩,⟨Z1846,(R Z6054 u92 92),Z1846,Z1846⟩,⟨(R u127 Z2846 127),(R (R Z7227 u82 82) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2109,(R Z6455 u92 92),Z2109,Z2109⟩,⟨(R Z3118 u116 116),(R Z7432 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4070⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4624 u42 42) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1364,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2384,(R Z6906 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7740,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5811 u38 38) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7115 u92 92) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3619⟩,⟨⟨Z686,(R Z5007 u96 96),Z686,Z686⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z7248 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2229,Z6515,Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z7583,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4678,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1413,(R (R (R Z5754 u38 38) u42 42) u106 106),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6974 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7817,Z3372,Z3372⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4864 u72 72),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1761,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2701 49),Z7136,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3665⟩,⟨⟨Z715,(R (R Z5036 u42 42) u106 106),Z715,Z715⟩,⟨(R Z1971 u104 104),(R Z6193 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7285 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3879⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5604 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2261,Z6571,Z2261,Z2261⟩,⟨Z3210,(R Z7639 u92 92),Z3210,Z3210⟩,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4730,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,(R (R Z5773 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3463⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1812,(R Z5857 u120 120),Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R (R (R Z7185 u82 82) u83 83) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩,⟨⟨(R u15 Z739 15),(R Z5127 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u40 Z2035 40),(R Z6231 u82 82),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3062 127),(R Z7343 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z1283 u90 90),Z5648,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2291 u106 106),Z6667,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3228,(R Z7665 u92 92),Z3228,Z3228⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4514 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z1290 26),(R (R Z5660 u96 96) u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2301,Z6683,Z2301,Z2301⟩,⟨(R u63 Z3237 63),(R Z7678 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4741 u72 72),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1503,Z5779,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z7047 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨(R Z589 u4 4),(R Z4894 u72 72),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1818,(R Z5867 u120 120),Z1818,Z1818⟩,⟨Z2787,(R Z7197 u82 82),Z2787,Z2787⟩,Z3747⟩,⟨⟨(R u79 Z745 79),Z5137,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z2040 40),(R Z6339 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3086,(R Z7360 u83 83),Z3086,Z3086⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4578 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1306 26),(R Z5712 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2352,Z6892,Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z7702 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5798 u38 38) u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z7102,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),Z4983,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,Z6079,Z1871,Z1871⟩,⟨(R u40 Z2871 40),(R (R Z7234 u82 82) u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3797⟩,⟨⟨(R u15 Z767 15),(R (R Z5174 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R (R Z6482 u92 92) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7567 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R (R Z4096 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4656 u42 42) u106 106),Z88,Z88⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2395 u106 106),(R Z6912 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3296 127),Z7762,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5818 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z7120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨Z692,Z5015,Z692,Z692⟩,⟨Z1922,Z6150,Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z7255 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2240,Z6539,Z2240,Z2240⟩,⟨Z3182,Z7595,Z3182,Z3182⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4698 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1467,(R Z5760 u38 38),Z1467,Z1467⟩,⟨Z2477,(R Z6981 u92 92),Z2477,Z2477⟩,⟨Z3393,(R Z7850 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4869 u38 38) u42 42) u72 72) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1787,(R (R Z5846 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3691⟩,⟨⟨Z720,(R (R Z5041 u42 42) u106 106),Z720,Z720⟩,⟨(R Z1976 u104 104),(R Z6211 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3886⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z5615,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2274,Z6595,Z2274,Z2274⟩,⟨Z3216,(R Z7644 u92 92),Z3216,Z3216⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1294 26),(R (R Z5677 u38 38) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2321,Z6695,Z2321,Z2321⟩,⟨(R u63 Z3242 63),(R (R Z7682 u92 92) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4747 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1510,Z5784,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z7051 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨Z595,(R (R Z4898 u72 72) u120 120),Z595,Z595⟩,⟨(R u40 Z1823 40),Z5915,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u86 Z2797 86),(R Z7216 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3759⟩,⟨⟨(R u79 Z751 79),(R (R Z5145 u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2050 40),Z6411,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3093,Z7412,Z3093,Z3093⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4602 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R Z5716 u96 96),Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u42 42),Z6897,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),Z7725,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1627 u24 24),(R Z5802 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),(R Z7107 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3596⟩,⟨⟨(R u79 Z656 79),(R Z4988 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1896 u38 38),(R Z6091 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z7238 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩,⟨⟨(R u79 Z791 79),Z5178,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2191,(R Z6491 u92 92),Z2191,Z2191⟩,⟨(R u63 Z3137 63),(R Z7573 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4114⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u26 Z1398 26),(R Z5743 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2400 u106 106),(R Z6916 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3320,Z7771,Z3320,Z3320⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1735 u38 38),Z5828,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,Z7126,Z2668,Z2668⟩,Z3644⟩,⟨⟨Z703,Z5019,Z703,Z703⟩,⟨Z1957,(R Z6159 u116 116),Z1957,Z1957⟩,⟨(R u26 Z2980 26),(R Z7263 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3864⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2248,(R Z6557 u116 116),Z2248,Z2248⟩,⟨Z3196,Z7626,Z3196,Z3196⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4710 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1478,Z5766,Z1478,Z1478⟩,⟨(R Z2501 u104 104),(R Z6998 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3434⟩,⟨⟨(R u79 Z543 79),(R (R Z4874 u38 38) u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1797,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2739 113),Z7169,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3701⟩,⟨⟨(R u15 Z727 15),Z5047,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2016,(R Z6219 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z7331 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3923⟩,⟨⟨(R Z1154 u24 24),(R (R Z5634 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2278,Z6610,Z2278,Z2278⟩,⟨Z3221,(R Z7650 u92 92),Z3221,Z3221⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4546 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1298 26),(R (R Z5692 u42 42) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2338,(R Z6707 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z291,(R (R Z4757 u72 72) u96 96),Z291,Z291⟩,⟨(R u26 Z1519 26),Z5788,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),(R Z7058 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524⟩,⟨⟨(R u68 Z606 68),(R (R Z4902 u72 72) u120 120),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u40 Z1830 40),(R Z6035 u82 82),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2806,(R (R Z7224 u82 82) u116 116),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u15 Z759 15),Z5153,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2104 u42 42),Z6443,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3097,(R Z7426 u92 92),Z3097,Z3097⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4616 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1355,Z1355⟩,⟨Z2378,(R Z6902 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7736,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4836 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),(R Z5807 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),(R Z7112 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩,⟨⟨(R u79 Z660 79),(R (R Z5003 u38 38) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1901,(R Z6102 u82 82),Z1901,Z1901⟩,⟨(R u113 Z2940 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2219,Z6503,Z2219,Z2219⟩,⟨(R u127 Z3153 127),(R Z7577 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4672 u42 42) u106 106),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u26 Z1406 26),(R Z5749 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6971 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7796,Z3325,Z3325⟩⟩,⟨⟨(R Z506 u90 90),(R Z4860 u72 72),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1757,(R Z5835 u120 120),Z1757,Z1757⟩,⟨(R Z2672 u20 20),Z7133,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3651⟩,⟨⟨Z709,(R Z5027 u38 38),Z709,Z709⟩,⟨Z1968,(R Z6182 u82 82),Z1968,Z1968⟩,⟨(R Z3012 u106 106),(R Z7278 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3874⟩,⟨⟨(R Z1075 u87 87),(R Z5600 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2252,Z6563,Z2252,Z2252⟩,⟨Z3201,Z7632,Z3201,Z3201⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4722 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1491,(R (R Z5770 u42 42) u106 106),Z1491,Z1491⟩,⟨(R Z2505 u104 104),Z7036,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3456⟩,⟨⟨(R u79 Z551 79),(R Z4881 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1808,(R Z5854 u120 120),Z1808,Z1808⟩,⟨Z2753,(R (R Z7177 u82 82) u83 83),Z2753,Z2753⟩,Z3726⟩,⟨⟨(R u15 Z732 15),(R Z5054 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2025 u104 104),(R Z6226 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3967⟩,⟨⟨Z1274,Z5643,Z1274,Z1274⟩,⟨Z2288,Z6655,Z2288,Z2288⟩,⟨Z3225,(R Z7658 u92 92),Z3225,Z3225⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4564 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1302 26),Z5704,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,Z6888,Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z7694 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,(R Z4764 u72 72),Z300,Z300⟩,⟨(R u86 Z1546 86),(R (R Z5793 u38 38) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),Z7081,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3566⟩,⟨⟨(R u15 Z621 15),(R (R Z4957 u38 38) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u68 Z1848 68),Z6062,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2849 127),(R (R Z7228 u82 82) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨(R u15 Z763 15),(R Z5159 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2121,(R Z6471 u92 92),Z2121,Z2121⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7433 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4074⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4636,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1366,(R Z5730 u96 96),Z1366,Z1366⟩,⟨Z2388,(R Z6907 u82 82),Z2388,Z2388⟩,⟨(R u63 Z3273 63),Z7743,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4845 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5812 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z7116 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨Z688,(R Z5008 u96 96),Z688,Z688⟩,⟨Z1912,Z6130,Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z7249 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2230,(R Z6523 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z7584,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4680,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1447,(R Z5756 u38 38),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6977 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R Z7843 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4865 u72 72) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5841 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2705 49),Z7140,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3666⟩,⟨⟨Z716,(R (R Z5037 u42 42) u106 106),Z716,Z716⟩,⟨(R Z1972 u104 104),(R Z6194 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7286 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3880⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5605 u96 96) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2262,Z6579,Z2262,Z2262⟩,⟨Z3211,(R (R Z7640 u92 92) u116 116),Z3211,Z3211⟩,(R (R Z4442 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,Z5774,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z7042 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3464⟩,⟨⟨Z562,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z562,Z562⟩,⟨Z1813,Z5858,Z1813,Z1813⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7186 u82 82) u83 83),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3739⟩,⟨⟨(R u15 Z741 15),Z5128,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2036 40),(R Z6287 u83 83),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3063 127),(R Z7344 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z1285 u90 90),(R Z5650 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2292 u106 106),Z6675,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3229,(R Z7666 u92 92),Z3229,Z3229⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4518 u38 38) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1291 26),Z5670,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2317,Z6686,Z2317,Z2317⟩,⟨(R u63 Z3238 63),(R (R Z7679 u92 92) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4742 u38 38) u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1504,(R Z5780 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z7048 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R Z590 u4 4),(R (R Z4895 u72 72) u120 120),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u40 Z1819 40),(R Z5869 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u86 Z2788 86),(R (R Z7199 u82 82) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3749⟩,⟨⟨(R u79 Z747 79),(R Z5138 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z2047 40),(R Z6402 u92 92),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3087,(R Z7366 u83 83),Z3087,Z3087⟩,(R (R Z4014 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4580 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1307 26),(R Z5713 u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2358,Z6893,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z7707,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4809 u72 72) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z7104 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3593⟩,⟨⟨(R u79 Z646 79),(R (R Z4984 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),Z6082,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2876 40),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3799⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2133 u106 106),(R (R Z6483 u92 92) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,(R Z7568 u92 92),Z3124,Z3124⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4658 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5736 u42 42) u96 96) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2396 u106 106),(R Z6913 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7766 u116 116),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4853 u72 72) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,(R (R Z5819 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z7123,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3639⟩,⟨⟨Z694,Z5016,Z694,Z694⟩,⟨Z1923,Z6151,Z1923,Z1923⟩,⟨Z2961,(R Z7256 u82 82),Z2961,Z2961⟩,Z3861⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2241,Z6547,Z2241,Z2241⟩,⟨Z3192,Z7596,Z3192,Z3192⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4702,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1469,(R (R Z5761 u42 42) u106 106),Z1469,Z1469⟩,⟨Z2492,Z6982,Z2492,Z2492⟩,⟨Z3395,Z7851,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4871 u38 38) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1788,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2731 113),(R Z7164 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3692⟩,⟨⟨Z721,Z5042,Z721,Z721⟩,⟨Z1977,(R Z6214 u82 82),Z1977,Z1977⟩,⟨(R u63 Z3031 63),(R Z7292 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z3895 u72 72)⟩,⟨⟨Z1141,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1141,Z1141⟩,⟨Z2275,Z6598,Z2275,Z2275⟩,⟨Z3217,(R Z7647 u92 92),Z3217,Z3217⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4534 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1295 26),(R (R Z5680 u42 42) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,Z6698,Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R Z7683 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z282,(R (R Z4748 u72 72) u120 120),Z282,Z282⟩,⟨(R u26 Z1512 26),Z5785,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2529 113),(R Z7052 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505⟩,⟨⟨(R u68 Z600 68),(R Z4899 u72 72),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u40 Z1824 40),(R Z5943 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u86 Z2798 86),(R Z7217 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3760⟩,⟨⟨(R u79 Z752 79),(R Z5147 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z6430,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z3094,Z7413,Z3094,Z3094⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4606 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),Z1343,Z1343⟩,⟨(R Z2372 u38 38),(R Z6898 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z7726,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4832 u72 72),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1628 u24 24),(R Z5803 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z7108 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u79 Z657 79),Z4989,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,Z6095,Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z7239 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5184 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2198,Z6494,Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z7574 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4116⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1400,(R Z5745 u96 96),Z1400,Z1400⟩,⟨Z2401,(R Z6959 u92 92),Z2401,Z2401⟩,⟨Z3321,Z7787,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4857 u72 72) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1736 u42 42),(R Z5829 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2669 u20 20),Z7127,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3645⟩,⟨⟨Z704,(R (R (R Z5022 u38 38) u42 42) u106 106),Z704,Z704⟩,⟨Z1958,Z6163,Z1958,Z1958⟩,⟨(R u26 Z2983 26),(R Z7264 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3866⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2249,(R Z6558 u116 116),Z2249,Z2249⟩,⟨Z3197,(R Z7627 u116 116),Z3197,Z3197⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4712 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1479,Z5767,Z1479,Z1479⟩,⟨(R Z2502 u104 104),(R Z7028 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3437⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1798,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z7171 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩,⟨⟨(R u15 Z728 15),Z5049,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2019,(R (R Z6221 u82 82) u116 116),Z2019,Z2019⟩,⟨(R u127 Z3049 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3939 u38 38)⟩,⟨⟨Z1235,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1235,Z1235⟩,⟨Z2285,Z6611,Z2285,Z2285⟩,⟨Z3222,(R Z7651 u92 92),Z3222,Z3222⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4550 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1299 26),Z5693,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,Z6710,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7687 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4758 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1534 86),(R (R (R Z5789 u38 38) u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),(R Z7070 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u68 Z609 68),(R Z4903 u72 72),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1832,Z6043,Z1832,Z1832⟩,⟨(R u63 Z2815 63),(R Z7225 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3769⟩,⟨⟨(R u15 Z760 15),Z5155,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2107 u42 42),Z6446,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3100,(R Z7429 u92 92),Z3100,Z3100⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4618 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1356,(R (R Z5723 u38 38) u96 96),Z1356,Z1356⟩,⟨Z2382,(R Z6904 u82 82),Z2382,Z2382⟩,⟨(R u63 Z3270 63),(R Z7738 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4838 u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5808 u38 38) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z7113 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3617⟩,⟨⟨Z669,(R Z5004 u96 96),Z669,Z669⟩,⟨Z1905,Z6118,Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R Z7246 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5434 u38 38) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2223,Z6511,Z2223,Z2223⟩,⟨(R u127 Z3154 127),Z7578,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4674,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u26 Z1407 26),(R (R Z5750 u96 96) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6972 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7809 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4861 u42 42) u72 72) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z5838 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2673 u20 20),(R Z7134 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3661⟩,⟨⟨Z710,(R (R Z5029 u42 42) u106 106),Z710,Z710⟩,⟨Z1969,(R (R Z6186 u82 82) u92 92),Z1969,Z1969⟩,⟨(R Z3013 u90 90),(R Z7283 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3875⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2259,Z6566,Z2259,Z2259⟩,⟨Z3208,(R Z7633 u92 92),Z3208,Z3208⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4724 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R (R Z7037 u82 82) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1809,Z5855,Z1809,Z1809⟩,⟨Z2755,(R (R Z7178 u82 82) u83 83),Z2755,Z2755⟩,Z3727⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2027 u104 104),(R Z6227 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3976 u72 72)⟩,⟨⟨Z1280,Z5645,Z1280,Z1280⟩,⟨(R Z2289 u106 106),Z6659,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3226,(R Z7662 u92 92),Z3226,Z3226⟩,(R (R Z4486 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1303 26),(R Z5706 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,(R Z6889 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7695,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4765 u72 72) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5795 u38 38),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,(R Z7095 u92 92),Z2541,Z2541⟩,Z3572⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u68 Z1853 68),Z6063,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7229 u82 82) u92 92),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3793⟩,⟨⟨(R u15 Z764 15),(R (R Z5165 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2122,(R Z6474 u92 92),Z2122,Z2122⟩,⟨(R Z3120 u92 92),Z7434,(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4640 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1383,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1383,Z1383⟩,⟨Z2389,(R Z6908 u82 82),Z2389,Z2389⟩,⟨(R u63 Z3274 63),Z7754,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4848 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5813 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z7117 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨Z689,(R (R Z5009 u96 96) u120 120),Z689,Z689⟩,⟨Z1918,Z6131,Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z7252 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5469 u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2236,Z6527,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z7585 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4162 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4682 u120 120),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1452,(R Z5757 u38 38),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6978 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,Z7845,Z3375,Z3375⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4866 u72 72),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1763 u106 106),(R (R Z5843 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2706 49),(R Z7142 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨Z717,(R (R Z5038 u42 42) u106 106),Z717,Z717⟩,⟨(R Z1973 u104 104),(R Z6195 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7287 u82 82) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3881⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5606 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2263 u42 42),Z6583,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3212,(R Z7641 u92 92),Z3212,Z3212⟩,(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨Z244,(R Z4733 u72 72),Z244,Z244⟩,⟨Z1499,Z5775,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z7043 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465⟩,⟨⟨Z565,(R (R (R Z4887 u42 42) u72 72) u106 106),Z565,Z565⟩,⟨Z1814,(R Z5863 u120 120),Z1814,Z1814⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7190 u82 82) u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3741⟩,⟨⟨(R u79 Z742 79),(R (R Z5131 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z2037 40),(R Z6291 u83 83),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3068,(R Z7348 u83 83),Z3068,Z3068⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1286 u90 90),(R Z5653 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2294 u106 106),(R Z6678 u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3232 63),(R Z7673 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4502 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23744 ok23744)
