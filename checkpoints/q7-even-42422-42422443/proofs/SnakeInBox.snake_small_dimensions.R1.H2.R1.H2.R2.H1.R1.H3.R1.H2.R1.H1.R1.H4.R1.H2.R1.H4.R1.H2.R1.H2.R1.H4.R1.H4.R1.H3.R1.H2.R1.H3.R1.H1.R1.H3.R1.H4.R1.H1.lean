import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s24082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (node (lf 16443154581) (lf 9298023799943902789678) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882133) (lf 8117450179329202356244) (lf 66526426882133) (lf 66526426882133)) (lf 141303956283577)) (node (node (lf 9887580933094851559428) (lf 8265069165716397735952) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516143) (lf 9298276015816687157320) (lf 516143) (lf 516143)) (node (lf 138553297944732) (lf 13154222148) (lf 138553297944732) (lf 138553297944732)) (lf 8658067569)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (node (lf 57730333745161) (lf 118756383326216) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227497) (lf 9002983986652628320312) (lf 62129454227497) (lf 62129454227497)) (lf 3424565)) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523123217) (lf 1044932977064558604) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 1098999263142969436) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 1335443) (lf 7084252365015470014480) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925142) (lf 8043681235024925491252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 972858890620960788) (lf 136354006221000) (lf 136354006221000)) (lf 8255135803)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 1135043453861691476) (lf 581699) (lf 581699)) (node (lf 106390194929471083827036192) (lf 15570108496) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 17248952513)) (node (node (lf 51129237069837) (lf 13422461000) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044953874296242312) (lf 8560172030501967134728) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117024664621465828) (lf 7969939303522319876164) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661)) (node (node (lf 1333122668064743462) (lf 1008892084881096732) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 102158438020455122562727954) (lf 107759387836428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 112434676543674628493180980) (lf 3383707))) (node (node (node (lf 10134560903) (lf 7895990169053459496976) (lf 10134560903) (lf 10134560903)) (node (lf 136902151184567) (lf 8855446061760190873654) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 134151559610406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14020102025499227619420)) (node (node (lf 10403094675) (lf 14362001448) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 884831) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 134155988795496) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 221199) (lf 16643981396) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 1098953083654373384) (lf 7315628107) (lf 7315628107)) (node (lf 7584210991) (lf 108858899562566) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 1974447) (lf 1008905279020367912) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 1098993765584617484) (lf 46734814781461) (lf 46734814781461)) (lf 7986896983) (lf 13423108168))) (node (node (node (lf 9740205152083120300036) (lf 7379562399781945344016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1126004372998078618) (lf 9298239982621621616704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 108863999754296) (lf 6510321749) (lf 6510321749)) (lf 1007727)) (node (node (lf 83418980840616371454885892) (lf 109963242962996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 40136939708425) (lf 990866690986311688) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155989721284) (lf 9002893914660080746552) (lf 134155989721284) (lf 134155989721284)) (lf 3359007)) (node (node (lf 4362346525) (lf 864776894657396764) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 1044916484389896204) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 990910671452045392) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342691)) (node (node (lf 8929043885775664726162) (lf 1135017065582231592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 115458653700116) (lf 65426780905495) (lf 65426780905495)) (lf 66528305946681) (lf 138549404860456)))) (node (node (node (node (lf 155655) (lf 113259361976336) (lf 155655) (lf 155655)) (node (lf 93696104730989123407855638) (lf 9298167915131978907694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 945837291111841812) (lf 53332287332425) (lf 53332287332425)) (lf 141303956185273)) (node (node (lf 5301739535) (lf 1080943082922999824) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 1135020364117213262) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 118760544075846) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 6107389979) (lf 123157785346106) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 134149546344456) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 7969885260326791331908) (lf 66527500509225) (lf 66527500509225)) (lf 3309881)) (node (node (lf 100617059360903) (lf 8043645193033766928412) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223433) (lf 909828284765110284) (lf 6510223433) (lf 6510223433)) (lf 9224480056519836713138) (lf 3449251))) (node (node (node (lf 1409359877) (lf 9297861653864642740240) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558581) (lf 8265069185507607035956) (lf 35737953558581) (lf 35737953558581)) (node (lf 104575551798932480008470554) (lf 9003056024455457079316) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980598971)) (node (node (lf 10035389081661512728588) (lf 123155772080156) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1663171) (lf 9150666047623862812768) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 120960372670546) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3187075)) (node (node (lf 10478164982626875817996) (lf 136352864600136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416439435) (lf 7969885227341442498568) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621449416) (lf 8117540277710028996676) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293511)) (node (node (lf 10994736881380117200906) (lf 9298140883638609985564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 972888576092618764) (lf 981902380672499858) (lf 981902380672499858)) (lf 139104933028069) (lf 734172510832263184))) (node (node (node (lf 13355835527) (lf 7084360451406527102992) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780468) (lf 8265042170506912530496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956382669815962) (lf 15570108458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067245789)) (node (node (lf 14161207443) (lf 16643981352) (lf 14161207443) (lf 14161207443)) (node (lf 113812943986823) (lf 122608700489796) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 118753162035242) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 1319063) (lf 136353804124246) (lf 1319063) (lf 1319063)) (node (lf 7315529797) (lf 9002956938666584981512) (lf 7315529797) (lf 7315529797)) (node (lf 16175194319) (lf 1044943972449714246) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 131954281660560) (lf 864793387331960872) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076821) (lf 1098997064119549964) (lf 51133264076821) (lf 51133264076821)) (lf 16712130791) (lf 14362894422))) (node (node (node (lf 109960357789828) (lf 8265006115321614434320) (lf 109960357789828) (lf 109960357789828)) (node (lf 2072763) (lf 9150512912042392404040) (lf 2072763) (lf 2072763)) (node (lf 6510321693) (lf 118759604551736) (lf 6510321693) (lf 6510321693)) (lf 2105591)) (node (node (lf 98966516703378) (lf 123157382692916) (lf 98966516703378) (lf 98966516703378)) (node (lf 57730333745223) (lf 7231790284410349322248) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 909828285167910968) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 6510092321) (lf 1080949679992406044) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 11945787404) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 1044956066809086032) (lf 16175194345) (lf 16175194345)) (lf 3342697)) (node (node (lf 31339638579221) (lf 1117005965339246632) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 9932996628) (lf 119311441748119) (lf 119311441748119)) (lf 113643749955258445950812216) (lf 1135007172595253302)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 135802102669491) (lf 7379562419573154644020) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438565960) (lf 81371108868116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445854497302812360888)) (node (node (lf 11745239183) (lf 9298167898639304491024) (lf 11745239183) (lf 11745239183)) (node (lf 11806492703664705568800) (lf 9150666037728258162766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827031) (lf 13556645962) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 14698127515) (lf 12885590080) (lf 14698127515) (lf 14698127515)) (node (lf 128107668906181) (lf 7748461248061741924360) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 7969903274725300846660) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 1035923583015338118) (lf 9298023790048298139676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 990893079265738764) (lf 6510223377) (lf 6510223377)) (lf 64329148440629) (lf 3375485))) (node (node (node (lf 13221568645) (lf 927820693310341136) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023607) (lf 1080962874132299828) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 101166210285606) (lf 138003542139091) (lf 138003542139091)) (lf 16846250171)) (node (node (lf 10805715081) (lf 11677319208) (lf 10805715081) (lf 10805715081)) (node (lf 97926681115941660810297348) (lf 778252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 120960775323736) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 14832345243) (lf 123159127523406) (lf 14832345243) (lf 14832345243)) (node (lf 1053962173196812426) (lf 909801896888844296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 990899677409542212) (lf 16846250187) (lf 16846250187)) (lf 3457357)) (node (node (lf 11142328850567594819598) (lf 900815587817930792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 115454224498700) (lf 51133264076883) (lf 51133264076883)) (lf 9298276040563618513076) (lf 11678277678))) (node (node (node (lf 1122313) (lf 8043591143241168617488) (lf 1122313) (lf 1122313)) (node (lf 67623924949035) (lf 981890277923520576) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 107764085456946) (lf 68725987057755) (lf 68725987057755)) (lf 17249050869)) (node (node (lf 1220629) (lf 11677630510) (lf 1220629) (lf 1220629)) (node (lf 7896134315035445444742) (lf 127550328922192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 7305793459875714990136) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 1269903) (lf 138553095848026) (lf 1269903) (lf 1269903)) (node (lf 7315529741) (lf 990866692060708872) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 1044946171204337738) (lf 16040911055) (lf 16040911055)) (lf 3375457)) (node (node (lf 102816619602099) (lf 963875879145439272) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 134148204101644) (lf 64327672045637) (lf 64327672045637)) (lf 16577880247) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 7600959357463881646096) (lf 2885902347) (lf 2885902347)) (node (lf 1482909) (lf 1135017065582329928) (lf 1482909) (lf 1482909)) (node (lf 68725718556701) (lf 134152767569976) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 91268592222216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 990893079265935416) (lf 16040911047) (lf 16040911047)) (lf 3260715)) (node (node (lf 15101075617) (lf 6862972507520915324956) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 13556596748) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 134148204101712) (lf 7852679251) (lf 7852679251)) (lf 3441009)) (node (node (lf 1387139475112869908) (lf 136347495596072) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061571270) (lf 7748461254658811691028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775554793) (lf 109962102210632)))) (node (node (node (node (lf 1204359) (lf 6420169578360718196752) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 8855301945472603127860) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 8560235087493820203028) (lf 136903762043081) (lf 136903762043081)) (lf 9445854496202495295672)) (node (node (lf 11745222791) (lf 95667980976156) (lf 11745222791) (lf 11745222791)) (node (lf 1581217) (lf 1135026961187029076) (lf 1581217) (lf 1581217)) (node (lf 106390194929471084095537232) (lf 13556875338) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 17249018097)) (node (node (lf 14698111115) (lf 131954281152576) (lf 14698111115) (lf 14698111115)) (node (lf 1044953874296258756) (lf 7453367386077380771848) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388489) (lf 990899676335702084) (lf 132506789388489) (lf 132506789388489)) (lf 3506497)) (node (node (lf 57728185999399) (lf 9150485866255372320796) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843385361) (lf 107757508788236) (lf 62127843385361) (lf 62127843385361)) (lf 66528305913909) (lf 3473789))) (node (node (node (lf 2617319431) (lf 1080943082922639376) (lf 2617319431) (lf 2617319431)) (node (lf 66524279119913) (lf 9298167918430513791028) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139035) (lf 118758396592166) (lf 138003542139035) (lf 138003542139035)) (lf 68727732084845)) (node (node (lf 5570207763) (lf 12885426216) (lf 5570207763) (lf 5570207763)) (node (lf 1026930679425286276) (lf 13154902084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 127558113624156) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 990879889489084564) (lf 14362001492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436432397) (lf 972852292208951304) (lf 5436432397) (lf 5436432397)) (node (lf 1957999) (lf 945864778902536262) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 131403384938639) (lf 864790088797028392) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 7248412684) (lf 51132995625029) (lf 51132995625029)) (lf 1135043461982748852) (lf 12483584058))) (node (node (node (lf 9740205138888510980100) (lf 7084369458605781860368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824091) (lf 8855401031261475225664) (lf 12550824091) (lf 12550824091)) (node (lf 51133398294557) (lf 120958225186866) (lf 51133398294557) (lf 51133398294557)) (lf 1056891)) (node (node (lf 10182836931262867980292) (lf 138550143057966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1646665) (lf 828737101985054728) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7969876246530466807864) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 1564823) (lf 136355548954736) (lf 1564823) (lf 1564823)) (node (lf 7315628045) (lf 828743699054886924) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 972892974139195472) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 102816619585683) (lf 109956800512040) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 101165002326036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929) (lf 102265520603176))) (node (node (node (lf 15944059559947) (lf 8855337954478412857360) (lf 15944059559947) (lf 15944059559947)) (node (lf 1135012671697354908) (lf 8855446071655795523656) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 139103322218653) (lf 115461874925636) (lf 139103322218653) (lf 139103322218653)) (lf 1958111)) (node (node (lf 12282159239) (lf 123157516910646) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 107761266884616) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7969939296925250109496) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 417827) (lf 810733700471226396) (lf 417827) (lf 417827)) (node (lf 7583965263) (lf 14764703756) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9003002015344788996178) (lf 16846332147) (lf 16846332147)) (lf 3539313)) (node (node (lf 12148170901) (lf 1135043453861691432) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 9002839851673342902292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775456441) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 102264245534736) (lf 155653) (lf 155653)) (node (lf 1098979476296319124) (lf 8265069182209072152622) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 8560172037099036901396) (lf 53332287348809) (lf 53332287348809)) (lf 136905641238713)) (node (node (lf 1140973579) (lf 8855364976076177129488) (lf 1140973579) (lf 1140973579)) (node (lf 1581247) (lf 1008919572671791182) (lf 1581247) (lf 1581247)) (node (lf 138553499295900) (lf 134153572876356) (lf 138553499295900) (lf 138553499295900)) (lf 8658067553)) (node (node (lf 3959660571) (lf 109963645616186) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485861384) (lf 120955406614536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 990893080339775544) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 30239321546759) (lf 7379562406379015110684) (lf 30239321546759) (lf 30239321546759)) (node (lf 62128917192783) (lf 1098976173398310924) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 1099005860212736104) (lf 16846315731) (lf 16846315731)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 702640712344371216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651826838) (lf 8265042163909842763828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570696) (lf 9002983966861419020308) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16980599027)) (node (node (lf 9346855575561) (lf 113260167282716) (lf 9346855575561) (lf 9346855575561)) (node (lf 680003) (lf 8855446079352376918102) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 884816) (lf 141302345474265) (lf 141302345474265)) (lf 17248821441)) (node (node (lf 51129237020685) (lf 117661166649416) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 882780301003620360) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 8117513256112264724548) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439)) (node (node (lf 10920940896786378440712) (lf 1080949679992766492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361377491) (lf 1098986069003108364) (lf 133605361377491) (lf 133605361377491)) (lf 112434676557187076642734132) (lf 3441023))) (node (node (node (lf 11208302727) (lf 8264925050528321617936) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184565) (lf 864793388674187322) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191345281055680184474) (lf 11945787434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14020102025499227553884)) (node (node (lf 12013707411) (lf 14630469672) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 1826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 16375513196) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 188431) (lf 16912449620) (lf 188431) (lf 188431)) (node (lf 6241738765) (lf 7969939270536971042824) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 1098987168514834502) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 1581201) (lf 1080962874132037672) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 990910671452045324) (lf 64327135158293) (lf 64327135158293)) (lf 7986798679) (lf 13825761358))) (node (node (node (lf 110510650499207) (lf 7600923328666862616592) (lf 110510650499207) (lf 110510650499207)) (node (lf 1581243) (lf 927851480038883400) (lf 1581243) (lf 1581243)) (node (lf 68725987057749) (lf 111063023042616) (lf 68725987057749) (lf 68725987057749)) (lf 974959)) (node (node (lf 10182981059645553156100) (lf 113261777895476) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 48933703852103) (lf 1044909887320064008) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 891813886658396216) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 6509830173) (lf 900805692213231644) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 1098959680723648524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 1044953867785797712) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178857)) (node (node (lf 8929061900174174208146) (lf 113255335444520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 118757188632596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66527500640313) (lf 100066497560630)))) (node (node (node (node (lf 155659) (lf 9664364560) (lf 155659) (lf 155659)) (node (lf 93696104730989123407757334) (lf 819754093865517108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 972858889278717972) (lf 66526963769429) (lf 66526963769429)) (lf 141303956054201)) (node (node (lf 5301985295) (lf 1134986279256752144) (lf 5301985295) (lf 5301985295)) (node (lf 1581121) (lf 8855446074954330406990) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 127556637229126) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 10537361555) (lf 136351925076026) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906183) (lf 7231952413996934955016) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487820872) (lf 8117459212916736180292) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359035)) (node (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965257) (lf 101160438923276) (lf 7583965257) (lf 7583965257)) (lf 2007157) (lf 3539321))) (node (node (node (lf 1409392645) (lf 810727101253877776) (lf 1409392645) (lf 1409392645)) (node (lf 31339772813353) (lf 8855364995867386429492) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 1098959680724369428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846315739)) (node (node (lf 10035389081661512728584) (lf 131951865233436) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1728707) (lf 9298240000213807661152) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191840) (lf 127557442535506) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 138551887888456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1053962173398212802) (lf 8560181037701221892104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 972885278900027460) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 990902974870536204) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139104933028021) (lf 783705504496336912))) (node (node (node (lf 11208417415) (lf 7379508356586416799760) (lf 11208417415) (lf 11208417415)) (node (lf 136352328261814) (lf 927847081992372288) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 884778) (lf 1810525) (lf 1810525)) (lf 16980599029)) (node (node (lf 12013756563) (lf 16912449576) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 122609103372362) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 8560118010396182773810) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 1319055) (lf 138552827412566) (lf 1319055) (lf 1319055)) (node (lf 5436383245) (lf 8117540244724680163336) (lf 5436383245) (lf 5436383245)) (node (lf 16175194287) (lf 9003056051943247773766) (lf 16175194287) (lf 16175194287)) (lf 3391835)) (node (node (lf 1466419) (lf 900822184887795752) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 120953527566348) (lf 64327403610181) (lf 64327403610181)) (lf 16712130775) (lf 15033720928))) (node (node (node (lf 109960827576454) (lf 8855301925681393827856) (lf 109960827576454) (lf 109960827576454)) (node (lf 1581237) (lf 981894675970031688) (lf 1581237) (lf 1581237)) (node (lf 68725987057693) (lf 120958627840056) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 98966046916740) (lf 131953475846196) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166964745) (lf 666607517010395144) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 909828287046959160) (lf 16577798375) (lf 16577798375)) (lf 3424553)) (node (node (lf 10805813393) (lf 1116978477548240924) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 12348489740) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952553) (lf 120953527566416) (lf 17248952553) (lf 17248952553)) (lf 3285391)) (node (node (lf 64325255864371) (lf 1135020364117164072) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 134150351650836) (lf 135804250415303) (lf 135804250415303)) (lf 113643491687329514818043960) (lf 1116994973108994106)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 864790090139303988) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495457864) (lf 1098959680724140052) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9445854497302812229816)) (node (node (lf 13892722831) (lf 9150666003643397701648) (lf 13892722831) (lf 13892722831)) (node (lf 1441222253865320480) (lf 9298239990318203011150) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827023) (lf 118760812511306) (lf 1827023) (lf 1827023)) (lf 17249050873)) (node (node (lf 12550627475) (lf 117660629778496) (lf 12550627475) (lf 12550627475)) (node (lf 119310502109321) (lf 8560117987306438590472) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 8117477227315245695044) (lf 132506789404873) (lf 132506789404873)) (lf 3408193)) (node (node (lf 1035927981061849222) (lf 900805693018800156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965201) (lf 101162317971468) (lf 7583965201) (lf 7583965201)) (lf 68727597867093) (lf 3391869))) (node (node (node (lf 13221666949) (lf 79170474672144) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136297) (lf 1135006070466052148) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 107763280150566) (lf 121510733439131) (lf 121510733439131)) (lf 16846119099)) (node (node (lf 87970662170760) (lf 12080021544) (lf 87970662170760) (lf 87970662170760)) (node (lf 125907571875973) (lf 1826828) (lf 125907571875973) (lf 125907571875973)) (node (lf 942183) (lf 127557845188696) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 10805813397) (lf 131955220676686) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 8560199052099731406856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 137454927306954) (lf 9003002007648207601732) (lf 137454927306954) (lf 137454927306954)) (lf 3359055)) (node (node (lf 11745419407) (lf 927837185984806952) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 118753162035212) (lf 48933972369477) (lf 48933972369477)) (lf 1135043461982863540) (lf 11677491246))) (node (node (node (lf 22541129293831) (lf 8264952072126085890064) (lf 22541129293831) (lf 22541129293831)) (node (lf 11585104751532957909018) (lf 1008911876090396736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555816989) (lf 108863597101106) (lf 53332555816989) (lf 53332555816989)) (lf 17249050845)) (node (node (lf 29139004465171) (lf 123156980039726) (lf 29139004465171) (lf 29139004465171)) (node (lf 8486430125394151096454) (lf 14966161488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 7453367412465659838520) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 1564827) (lf 131956428636256) (lf 1564827) (lf 1564827)) (node (lf 7315628101) (lf 1044909887589253128) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 972888577434910794) (lf 16040911023) (lf 16040911023)) (lf 3408225)) (node (node (lf 100617462112403) (lf 1008911876090232872) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 91269397528596) (lf 51132995510293) (lf 51132995510293)) (lf 16577781975) (lf 89620666974236))) (node (node (node (lf 13624270987) (lf 900799095949033488) (lf 13624270987) (lf 13624270987)) (node (lf 2072757) (lf 8265123239698251857992) (lf 2072757) (lf 2072757)) (node (lf 8389369885) (lf 108864805060676) (lf 8389369885) (lf 8389369885)) (lf 2056383)) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (node (lf 44535120437257) (lf 9127149576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1044936275599687736) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 1008911880453062800) (lf 7084333436405832597532) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8781650092016033906830) (lf 655372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 8117540285406610391122) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 1387172460663054356) (lf 138546787287080) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 8191327264458147414166) (lf 7969822183543728963604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775554777) (lf 1135017068199903304)))) (node (node (node (node (lf 1335431) (lf 6641530507245635469328) (lf 1335431) (lf 1335431)) (node (lf 135801968320663) (lf 9298023803242437673012) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930377) (lf 945837292856688660) (lf 136904298930377) (lf 136904298930377)) (lf 2056315)) (node (node (lf 13892706439) (lf 98966515908636) (lf 13892706439) (lf 13892706439)) (node (lf 2105537) (lf 1080987063388209236) (lf 2105537) (lf 2105537)) (node (lf 106389051217826615441096736) (lf 14093533264) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 17249018081)) (node (node (lf 14698373275) (lf 136352327729216) (lf 14698373275) (lf 14698373275)) (node (lf 972888033719779464) (lf 882780299124572168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899593) (lf 1044942872669454404) (lf 136904835899593) (lf 136904835899593)) (lf 3522881)) (node (node (lf 57727112241161) (lf 9298059818845317169180) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 972885277557686284) (lf 62128917192721) (lf 62128917192721)) (lf 68727329169461) (lf 3506557))) (node (node (node (lf 4764803079) (lf 6862972500923845558288) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023593) (lf 9298239976024551850036) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 120957419880486) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366109)) (node (node (lf 3422740499) (lf 13422362664) (lf 3422740499) (lf 3422740499)) (node (lf 1026930679425286276) (lf 14966931530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 14764834908) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 270363) (lf 14630469716) (lf 270363) (lf 270363)) (node (lf 6241738821) (lf 990866690986868744) (lf 6241738821) (lf 6241738821)) (node (lf 7584211051) (lf 972886377069412422) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 1071961176664227982) (lf 900818886352863272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 134148203872268) (lf 64327672045651) (lf 64327672045651)) (lf 2023543) (lf 12885426211))) (node (node (node (lf 79791760605864921497911300) (lf 7084387473004291375120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16845856947) (lf 9150548936441364922432) (lf 16845856947) (lf 16845856947)) (node (lf 8389369947) (lf 127555295051826) (lf 8389369947) (lf 8389369947)) (lf 1056887)) (node (node (lf 10182981046450943836164) (lf 100067638165556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 44535120453701) (lf 882780298318807048) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 8117450199120411656248) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 1564815) (lf 138555109113976) (lf 1564815) (lf 1564815)) (node (lf 12249124504285802479684) (lf 909808493555515404) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 62129856946281) (lf 990907372917112912) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)) (node (node (lf 133603213631667) (lf 1008916274136809512) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400518164) (lf 107762072190996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 66528440393833) (lf 10939433000))) (node (node (node (lf 1140957195) (lf 9150485859658302554128) (lf 1140957195) (lf 1140957195)) (node (lf 532543) (lf 9150593976835685220424) (lf 532543) (lf 532543)) (node (lf 138553499295962) (lf 118760409858116) (lf 138553499295962) (lf 138553499295962)) (lf 1958079)) (node (node (lf 14429642887) (lf 131953610063926) (lf 14429642887) (lf 14429642887)) (node (lf 57730333810761) (lf 108860778528776) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 945857084065988664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 1368227) (lf 8264952078723155656732) (lf 1368227) (lf 1368227)) (node (lf 5436465169) (lf 15570108428) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1044950569519480914) (lf 16443662547) (lf 16443662547)) (lf 3178869)) (node (node (lf 16443154611) (lf 7084387489496965791790) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 882786896194338836) (lf 1777753) (lf 1777753)) (lf 136905775325369) (lf 9664004112))))) (node (node (node (node (node (lf 286725) (lf 105562780467216) (lf 286725) (lf 286725)) (node (lf 1499191) (lf 1008901980485746734) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 882786898073387028) (lf 66526963769431) (lf 66526963769431)) (lf 136905641107641)) (node (node (lf 1140973575) (lf 9150512881256066826256) (lf 1140973575) (lf 1140973575)) (node (lf 1564859) (lf 1080977167783460942) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 111063962566726) (lf 794719) (lf 794719)) (lf 8658067521)) (node (node (lf 6107144219) (lf 113262180548666) (lf 6107144219) (lf 6107144219)) (node (lf 119310502125765) (lf 127552476479496) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 9003002001051137835064) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 56628540153895) (lf 7600923335263932383260) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750412305) (lf 882806686598234124) (lf 53331750412305) (lf 53331750412305)) (lf 16846315699) (lf 3408249))) (node (node (node (lf 1089541) (lf 7895909104260166680592) (lf 1089541) (lf 1089541)) (node (lf 9076653868811560468630) (lf 8855337974269622157364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007624) (lf 9003001981259928535060) (lf 136354476007624) (lf 136354476007624)) (lf 16980599019)) (node (node (lf 44531361882121) (lf 10469670940) (lf 44531361882121) (lf 44531361882121)) (node (lf 1614019) (lf 8855446081551400173658) (lf 1614019) (lf 1614019)) (node (lf 123709890961569) (lf 16375513168) (lf 123709890961569) (lf 123709890961569)) (lf 9482761497348356702400)) (node (node (lf 85837127537679366701088780) (lf 123158724870216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6107553867) (lf 891787498379329544) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425608) (lf 945863681135755332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591)) (node (node (lf 1333122668064743432) (lf 1134992876326518812) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120410953375891) (lf 972886377069330444) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028083) (lf 3539327))) (node (node (node (lf 13355786375) (lf 9297942718657935556624) (lf 13355786375) (lf 13355786375)) (node (lf 105565532897460) (lf 8855301948771138011194) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 12348489770) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14020088513050675347548)) (node (node (lf 14161191059) (lf 15033172008) (lf 14161191059) (lf 14161191059)) (node (lf 118211393167559) (lf 105014501179430) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 990883183661285414) (lf 1892515) (lf 1892515)) (lf 3260685)) (node (node (lf 86441664369572614215221262) (lf 123159664394326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 8117513223126915891208) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 8560235114981610897478) (lf 16175194347) (lf 16175194347)) (lf 3178841)) (node (node (lf 1974465) (lf 1135006070465789992) (lf 1974465) (lf 1974465)) (node (lf 51133264076869) (lf 1044953867785797644) (lf 51133264076869) (lf 51133264076869)) (lf 7986667575) (lf 1335380))) (node (node (node (lf 110510650499205) (lf 864770298930003984) (lf 110510650499205) (lf 110510650499205)) (node (lf 1532085) (lf 8265069196502723313736) (lf 1532085) (lf 1532085)) (node (lf 53332555767837) (lf 12348686392) (lf 53332555767837) (lf 53332555767837)) (lf 115457138689183988937637950)) (node (node (lf 810733704834072708) (lf 12080283700) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729796874311) (lf 74774038544392) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 8560181064089500958776) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 4362346513) (lf 85767544438812) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644899552838074382) (lf 11140382732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323209296) (lf 118754504278096) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3260777)) (node (node (lf 8929061901273685835922) (lf 1008919572671741992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 120956211920916) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955258445950943320) (lf 1008906383028650038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117657408552976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 7084387492795500675124) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 990873288056635412) (lf 66526426865737) (lf 66526426865737)) (lf 136904835801273)) (node (node (lf 9731956875) (lf 8855446040869469945872) (lf 9731956875) (lf 9731956875)) (node (lf 1441187619047669792) (lf 9150593980134220103758) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1843423) (lf 13288439878) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 10537361547) (lf 109964048269376) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125705) (lf 7305739390291907379208) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 8560181070686570725444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 819750800901554310) (lf 8855301932278463594524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416017) (lf 945857082320945164) (lf 5436416017) (lf 5436416017)) (lf 66528306159701) (lf 3187075))) (node (node (node (lf 4630683653) (lf 864770297587630096) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136309) (lf 981883680853753908) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 11140415526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846315707)) (node (node (lf 10035389081661512712200) (lf 136349911810076) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1613893) (lf 9298276037806919712880) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 14093746258) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847)) (node (node (lf 10478164982626875768844) (lf 13825114190) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 981897982089117834) (lf 891787500258377736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 9002983993249698086980) (lf 7315742763) (lf 7315742763)) (lf 3424585)) (node (node (lf 25841409253391) (lf 9150666010240467468316) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 1044946171204288524) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905641205941) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 7600869285471334072336) (lf 13355901063) (lf 13355901063)) (node (lf 136352328261812) (lf 8265069192104676802624) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332555817045) (lf 16375513130) (lf 53332555817045) (lf 53332555817045)) (lf 16980599005)) (node (node (lf 14161240211) (lf 98967723868206) (lf 14161240211) (lf 14161240211)) (node (lf 127008023109831) (lf 118753162035263) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 1044932977333436466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 1564833) (lf 123159932829786) (lf 1564833) (lf 1564833)) (node (lf 7315628113) (lf 8560262102494514708488) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 945866977925791818) (lf 16040943823) (lf 16040943823)) (lf 3490139)) (node (node (lf 32439284441139) (lf 900825483422728232) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 127550597431308) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743) (lf 16107462768))) (node (node (node (lf 109960827576452) (lf 9150449830861283524624) (lf 109960827576452) (lf 109960827576452)) (node (lf 1581213) (lf 1008916274136907848) (lf 1581213) (lf 1581213)) (node (lf 8389369941) (lf 127555697705016) (lf 8389369941) (lf 8389369941)) (lf 2105535)) (node (node (lf 810733704834072708) (lf 136351522422836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729259986953) (lf 8117233999950018412552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 945857082321141816) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 15100813469) (lf 1134992876326158364) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 13153894412) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 127550597431376) (lf 140753663541480) (lf 140753663541480)) (lf 3375473)) (node (node (lf 64324987412501) (lf 123151745450024) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 7231952420594004721684) (lf 119311441649815) (lf 119311441649815)) (lf 113643749955258445145505848) (lf 105564055699520)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (node (lf 135802102669479) (lf 8043645206227906461748) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 7969939277134040809492) (lf 123709622509769) (lf 123709622509769)) (lf 9187586568371679461560)) (node (node (lf 11745222795) (lf 9298239956233342550032) (lf 11745222795) (lf 11745222795)) (node (lf 1581241) (lf 1135024762163740756) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 120959835799626) (lf 1843297) (lf 1843297)) (lf 17249050865)) (node (node (lf 14698111123) (lf 119859653066816) (lf 14698111123) (lf 14698111123)) (node (lf 128106595131529) (lf 828737105475076104) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 909834884116725828) (lf 136904835915977) (lf 136904835915977)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 891820483057057804) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867061) (lf 3416479))) (node (node (node (lf 107762072748165) (lf 963849490866176016) (lf 107762072748165) (lf 107762072748165)) (node (lf 35737953542185) (lf 8265123228703135580212) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 111061815083046) (lf 138003542139083) (lf 138003542139083)) (lf 9298289549712696230074)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 125357748953282) (lf 105014500835340) (lf 125357748953282) (lf 125357748953282)) (node (lf 942115) (lf 14496399448) (lf 942115) (lf 942115)) (lf 3326211)) (node (node (lf 14832378013) (lf 136353267253326) (lf 14832378013) (lf 14832378013)) (node (lf 5436432453) (lf 909801898767892488) (lf 5436432453) (lf 5436432453)) (node (lf 7584194667) (lf 1044942872938086468) (lf 7584194667) (lf 7584194667)) (lf 3408207)) (node (node (lf 16040452263) (lf 819754091852234792) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610195) (lf 120952453726220) (lf 64327403610195) (lf 64327403610195)) (lf 1117027414004498612) (lf 12080930868))) (node (node (node (lf 22541129293829) (lf 8855247882485865283600) (lf 22541129293829) (lf 22541129293829)) (node (lf 11585104751532957843482) (lf 1080969471202066496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 11946033202) (lf 6241869909) (lf 6241869909)) (lf 16980549853)) (node (node (lf 46731190509587) (lf 131953073193006) (lf 46731190509587) (lf 46731190509587)) (node (lf 8486466154191170060422) (lf 118760074477656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 882806687403638840) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 1826971) (lf 136354475212896) (lf 1826971) (lf 1826971)) (node (lf 6241689613) (lf 9003056017858387312648) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 990902975944425546) (lf 16040714415) (lf 16040714415)) (lf 3440993)) (node (node (lf 133602945179827) (lf 1135012667535654952) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 9932455956) (lf 64327672045589) (lf 64327672045589)) (lf 16577781943) (lf 819744752848519196))) (node (node (node (lf 13624369291) (lf 8043681215233716191248) (lf 13624369291) (lf 13624369291)) (node (lf 16980025501) (lf 8855419050058031251528) (lf 16980025501) (lf 16980025501)) (node (lf 139103322218715) (lf 111063828348996) (lf 139103322218715) (lf 139103322218715)) (lf 2023663)) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745221) (lf 97865662087176) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 101162318168120) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 319523) (lf 7084360458003596869660) (lf 319523) (lf 319523)) (node (lf 5436465225) (lf 14093533196) (lf 5436465225) (lf 5436465225)) (node (lf 7718199347) (lf 972892975481421906) (lf 7718199347) (lf 7718199347)) (lf 3482023)) (node (node (lf 12416622771) (lf 1080987063388209192) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 8117396136133673811988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775554745) (lf 123156241842260)))) (node (node (node (node (lf 1204363) (lf 6715317483540607893520) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 7600959377255090946100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 9002956945263654748180) (lf 123159866687688) (lf 123159866687688)) (lf 8389615707)) (node (node (lf 13892968591) (lf 100066027552796) (lf 13892968591) (lf 13892968591)) (node (lf 12953526433) (lf 1135030259721961556) (lf 12953526433) (lf 12953526433)) (node (lf 106390194929471084095537184) (lf 14496235600) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249018049)) (node (node (lf 8043618171440365453450) (lf 138551351017536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044945627757707400) (lf 7969876220142187741192) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 107759387934788) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 57728185999369) (lf 927827290783072284) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 990899676335603724) (lf 50033618231379) (lf 50033618231379)) (lf 112434676557187077582258228) (lf 3539325))) (node (node (node (lf 4765048839) (lf 7084333429808762830864) (lf 4765048839) (lf 4765048839)) (node (lf 11511308765289750364200) (lf 864791189650931766) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003407855771) (lf 127554489745446) (lf 138003407855771) (lf 138003407855771)) (lf 114852675792889672658419804)) (node (node (lf 5570453523) (lf 13825065000) (lf 5570453523) (lf 5570453523)) (node (lf 125357547602052) (lf 778320) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990885) (lf 134155183489116) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 270351) (lf 15033172052) (lf 270351) (lf 270351)) (node (lf 7315480645) (lf 1044909887320621064) (lf 7315480645) (lf 7315480645)) (node (lf 7584211047) (lf 990900775847329862) (lf 7584211047) (lf 7584211047)) (lf 3293523)) (node (node (lf 1581231) (lf 927840484519739432) (lf 1581231) (lf 1581231)) (node (lf 51132995624981) (lf 972892974139195404) (lf 51132995624981) (lf 51132995624981)) (lf 8121147479) (lf 12886237248))) (node (node (node (lf 9740205152082650513412) (lf 837748701165731856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16845856923) (lf 8855446067257749012544) (lf 16845856923) (lf 16845856923)) (node (lf 6241869853) (lf 11946262578) (lf 6241869853) (lf 6241869853)) (lf 1056879)) (node (node (lf 10182981059645553156114) (lf 102266661453876) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 48933166964805) (lf 891787497707765768) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 8560172056890246201400) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 810733698323644444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285802479628) (lf 81369229328396) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129722695761) (lf 1044950569250865232) (lf 62129722695761) (lf 62129722695761)) (lf 3539297)) (node (node (lf 6863008549520194945170) (lf 1080973869248479272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (lf 66528306077785) (lf 123156241842216))) (node (node (node (lf 1946263563) (lf 9298059812248247402512) (lf 1946263563) (lf 1946263563)) (node (lf 516155) (lf 9298167929425630068808) (lf 516155) (lf 516155)) (node (lf 123160135155868) (lf 120959433146436) (lf 123160135155868) (lf 123160135155868)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 136351656640566) (lf 14429905047) (lf 14429905047)) (node (lf 48933703852041) (lf 111059801817096) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 9002956965054864048184) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 53331750412361) (lf 884748) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 990910672525819992) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 12416622741) (lf 8855301942174068244526) (lf 12416622741) (lf 12416622741)) (node (lf 53332287348821) (lf 7748515297854340235284) (lf 53332287348821) (lf 53332287348821)) (lf 141303956283625) (lf 95667175669776))))) (node (node (node (node (node (lf 90119) (lf 109960827043856) (lf 90119) (lf 90119)) (node (lf 31339772796967) (lf 8855446057362144362542) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 9002893894868871446548) (lf 66526426882121) (lf 66526426882121)) (lf 141303956185305)) (node (node (lf 3154255887) (lf 1008885487811330064) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 1117005965339295822) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 13288210502) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 3959644179) (lf 12482936890) (lf 3959644179) (lf 3959644179)) (node (lf 128106595147973) (lf 9127690248) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 891820483728162884) (lf 62129453998121) (lf 62129453998121)) (lf 3178809)) (node (node (lf 88859811120682653817520134) (lf 864776895999770652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 891813885987192844) (lf 62127843434513) (lf 62127843434513)) (lf 16309182643) (lf 3424633))) (node (node (node (lf 872488965) (lf 9150287701274697891856) (lf 872488965) (lf 872488965)) (node (lf 1515577) (lf 927840484922605620) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1044916484659019796) (lf 1794139) (lf 1794139)) (lf 16980599003)) (node (node (lf 10035389073414974177288) (lf 119857237147676) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630403) (lf 9298167939321234718810) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 118761349382226) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162371)) (node (node (lf 10478164982626875818004) (lf 131954818023496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314800843) (lf 7748524298456525225992) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465800) (lf 9002956971651933814852) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743)) (node (node (lf 10994736874783047434250) (lf 8265123215508996046876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 1044943972181000204) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905641320629) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 6862999522521609830416) (lf 11208351879) (lf 11208351879)) (node (lf 1116998273120780468) (lf 900825484228100160) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029609626) (lf 655402) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14020102025498824900700)) (node (node (lf 12013723795) (lf 16107044904) (lf 12013723795) (lf 12013723795)) (node (lf 127007486189767) (lf 105014501408806) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 1044936275599491114) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 1319067) (lf 131955757547606) (lf 1319067) (lf 1319067)) (node (lf 6241787973) (lf 8560235080896750436360) (lf 6241787973) (lf 6241787973)) (node (lf 16175194343) (lf 8560262136579375169606) (lf 16175194343) (lf 16175194343)) (lf 3342681)) (node (node (lf 1974417) (lf 100061195714600) (lf 1974417) (lf 1974417)) (node (lf 64327672078421) (lf 118754504278028) (lf 64327672078421) (lf 64327672078421)) (lf 16712130803) (lf 14362632278))) (node (node (node (lf 79174032212100) (lf 7896071233846752313360) (lf 79174032212100) (lf 79174032212100)) (node (lf 1532061) (lf 8855365006862502707272) (lf 1532061) (lf 1532061)) (node (lf 8389402717) (lf 115461069619256) (lf 8389402717) (lf 8389402717)) (lf 2105595)) (node (node (lf 85771907383428) (lf 117659824472116) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120453641) (lf 81372987424776) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 891813888537444408) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 6509830161) (lf 1008892084880736284) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 344076) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188991568) (lf 1098997064119550032) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3309929)) (node (node (lf 1482805) (lf 1080977167783411752) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 127553281785876) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955258445950943288) (lf 1080963977066709046)))) (node (node (node (node (lf 1106053) (lf 119856431841296) (lf 1106053) (lf 1106053)) (node (lf 101717107957911) (lf 8264979113515059462196) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 1044916484390387732) (lf 66526963769417) (lf 66526963769417)) (lf 9445854497302812360920)) (node (node (lf 9731956871) (lf 9150593946049359642640) (lf 9731956871) (lf 9731956871)) (node (lf 1441222253865320504) (lf 9298167932724164952142) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1827035) (lf 134153707094086) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 12550643867) (lf 113262583201856) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147913) (lf 828737103596027912) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 891820485607211076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935)) (node (node (lf 1035927981531652258) (lf 9150449837458353291292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7584096337) (lf 972878680487821324) (lf 7584096337) (lf 7584096337)) (lf 68727329415253) (lf 3219847))) (node (node (node (lf 10000343173) (lf 900799095143464976) (lf 10000343173) (lf 10000343173)) (node (lf 35737953558569) (lf 1008905279020630068) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 97867675353126) (lf 121510733439179) (lf 121510733439179)) (lf 16846250203)) (node (node (lf 9731956873) (lf 138548935098396) (lf 9731956873) (lf 9731956873)) (node (lf 5704851525) (lf 1564684) (lf 5704851525) (lf 5704851525)) (node (lf 1153045214564909216) (lf 134154512400466) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3260675)) (node (node (lf 10537361557) (lf 117661569302606) (lf 10537361557) (lf 10537361557)) (node (lf 1053955576127045770) (lf 9002902895471056437256) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 8560280149878373056580) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 61026049810471) (lf 810743593928343592) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 111057922768908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1135043461982863588) (lf 1335336))) (node (node (node (lf 13356032135) (lf 810727103401459728) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 101167015591986) (lf 6510321755) (lf 6510321755)) (lf 141304224719069)) (node (node (lf 14161436819) (lf 105564793733166) (lf 14161436819) (lf 14161436819)) (node (lf 8486466157489772093634) (lf 118760074313808) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 1098976173398786098) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 1269911) (lf 136354072559706) (lf 1269911) (lf 1269911)) (node (lf 6241787917) (lf 972852293551194120) (lf 6241787917) (lf 6241787917)) (node (lf 16040943791) (lf 972888576092667978) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 92487031301390908245950482) (lf 105558753935400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 1099005860212703244) (lf 64327403610133) (lf 64327403610133)) (lf 16577880279) (lf 16644333688))) (node (node (node (lf 2885787659) (lf 9298023783451228373008) (lf 2885787659) (lf 2885787659)) (node (lf 2072769) (lf 1080973869248577608) (lf 2072769) (lf 2072769)) (node (lf 6241820701) (lf 12348915768) (lf 6241820701) (lf 6241820701)) (lf 2056439)) (node (node (lf 98966516703364) (lf 138550545711156) (lf 98966516703364) (lf 98966516703364)) (node (lf 48933703852101) (lf 8559955857719852957704) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 972878680488017976) (lf 15638257831) (lf 15638257831)) (lf 3195179)) (node (node (lf 15100813457) (lf 6641611578635998052380) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 13288128524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 1099005860212703312) (lf 1990771) (lf 1990771)) (lf 3408241)) (node (node (lf 64325255864341) (lf 131948912214056) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 828743700665794580) (lf 135804116164807) (lf 135804116164807)) (lf 113643749955257345633878072) (lf 109956800512035)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 8117513229723985657876) (lf 136904298930391) (lf 136904298930391)) (lf 9445854497302006923448)) (node (node (lf 13892706443) (lf 10469310492) (lf 13892706443) (lf 13892706443)) (node (lf 17248559289) (lf 1008926169741606996) (lf 17248559289) (lf 17248559289)) (node (lf 53332555800657) (lf 127556905664586) (lf 53332555800657) (lf 53332555800657)) (lf 17249050849)) (node (node (lf 12550627467) (lf 123158187999296) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906121) (lf 7305793433487435923464) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 972885277557784644) (lf 136905372803301) (lf 136905372803301)) (lf 3473729)) (node (node (lf 31338833174537) (lf 8855337961075482624028) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750363153) (lf 909834881834975244) (lf 53331750363153) (lf 53331750363153)) (lf 66528306045013) (lf 3441021))) (node (node (node (lf 1105927) (lf 1008885487810969616) (lf 1105927) (lf 1105927)) (node (lf 66524816023605) (lf 8855446060660679245876) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 11140726822) (lf 121510733373595) (lf 121510733373595)) (lf 2072701)) (node (node (lf 3422724115) (lf 12482723880) (lf 3422724115) (lf 3422724115)) (node (lf 109964384813188) (lf 118760074313740) (lf 109964384813188) (lf 109964384813188)) (node (lf 106994141370981130044981282) (lf 134154915053656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 14832345237) (lf 138552290541646) (lf 14832345237) (lf 14832345237)) (node (lf 7315529803) (lf 945830694042075144) (lf 7315529803) (lf 7315529803)) (node (lf 8389533805) (lf 1098986069003436100) (lf 8389533805) (lf 8389533805)) (lf 3490127)) (node (node (lf 16040452239) (lf 837768490630152232) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369429) (lf 127550328799244) (lf 48933972369429) (lf 48933972369429)) (lf 1135041812513980596) (lf 12215148598))) (node (node (node (lf 40134926016521) (lf 9297969740255699828752) (lf 40134926016521) (lf 40134926016521)) (node (lf 94905178124557991190806554) (lf 1135012667535818816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 118759201898546) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975708)) (node (node (lf 46732801187861) (lf 136351119769646) (lf 46732801187861) (lf 46732801187861)) (node (lf 8486466157489704943750) (lf 9126903816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 7748515317645549535288) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 1237135) (lf 138553498501216) (lf 1237135) (lf 1237135)) (node (lf 7315431437) (lf 9932275724) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 1044946171472969802) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)) (node (node (lf 133603213615283) (lf 927851479636181032) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 97866467393556) (lf 64327135043605) (lf 64327135043605)) (lf 16577650871) (lf 1116982328255512604))) (node (node (node (lf 111061010333835) (lf 8265042144118633463824) (lf 111061010333835) (lf 111061010333835)) (node (lf 2072733) (lf 9298140907827865796680) (lf 2072733) (lf 2072733)) (node (lf 123709890977949) (lf 13153992772) (lf 123709890977949) (lf 123709890977949)) (lf 2023615)) (node (node (lf 14429642899) (lf 12214501430) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 101164197019656) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1098979471933440056) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 352291) (lf 7379508363183486566428) (lf 352291) (lf 352291)) (node (lf 6510223439) (lf 14496235532) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 9002984000946279481426) (lf 16577896691) (lf 16577896691)) (lf 3506545)) (node (node (lf 101716973740181) (lf 1135030259721961512) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 828743702544842772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456473) (lf 1080987066810892384)))) (node (node (node (node (lf 1335435) (lf 6862891436130552741904) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925158) (lf 900818887158333492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007638) (lf 8117540251321749930004) (lf 136354476007638) (lf 136354476007638)) (lf 8389615675)) (node (node (lf 7600842263877932630150) (lf 105563585773596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 565315) (lf 1135039055815114836) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 14764703824) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17248952545)) (node (node (lf 1286173) (lf 113263120072776) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258696) (lf 8117450172732132589576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579048063176) (lf 1098986069003206724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509)) (node (node (lf 1333096278779019272) (lf 981870486714220572) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 102158438002440724053245970) (lf 1044942872669356044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 112434528969722038816768052) (lf 3359103))) (node (node (node (lf 9597689991) (lf 7600842263873569800208) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297269) (lf 1008906378532257846) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407790235) (lf 11140956198) (lf 138003407790235) (lf 138003407790235)) (lf 14020102025499227619436)) (node (node (lf 10134659219) (lf 688168) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 1564780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 15570141288) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 221207) (lf 16107044948) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 74774039101448) (lf 5033730061) (lf 5033730061)) (node (lf 7584211023) (lf 1044943972181082182) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 1433745) (lf 98961684070440) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 1044950569250865164) (lf 64327135158341) (lf 64327135158341)) (lf 8121147447) (lf 12885450816))) (node (node (node (lf 9740205152083120300038) (lf 8855274904083629555728) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 138001260109979) (lf 9150666030031676768320) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 107764488110136) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 10182981059645083369476) (lf 105565196386356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259987013) (lf 972852292208394248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 882806689282687032) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 2214830097) (lf 837755296490520604) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 972858889278226444) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 1098993765584617552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923)) (node (node (lf 8929061901273753084066) (lf 1117002666804314152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 9932767252) (lf 48934106587207) (lf 48934106587207)) (lf 66528306077753) (lf 131952334995496))) (node (node (node (lf 1946296333) (lf 927820693713305616) (lf 1946296333) (lf 1946296333)) (node (lf 516151) (lf 9150666034429723279432) (lf 516151) (lf 516151)) (node (lf 1135030266232520860) (lf 127556503011396) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067577)) (node (node (lf 963870385950048390) (lf 138550679928886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729796874249) (lf 9127460872) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 972878681830260792) (lf 66527500754985) (lf 66527500754985)) (lf 3326259)) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 16375513100) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 9003002018643323879512) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 16443187381) (lf 9150449847353957941294) (lf 16443187381) (lf 16443187381)) (node (lf 48934106603593) (lf 7969876226739257507860) (lf 48934106603593) (lf 48934106603593)) (lf 141303956283609) (lf 98965710602256))))))
set_option maxRecDepth 524288 in
private def p24082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc391425784fa095a129c27d04a5095613e82548857121c21543e389120f8a1b2c48b06c90e8615183a0893b121424e4499890a126224dc48509350f161e683c49c8305a472042bb854a0aea1a0c48d0681379627c8de49bf3059c6fc4d858d2236126e0c17d1b81372e13e8dca8c330a8430c42b9854a0ae2726c4dd1b6106ee14481ba8883123c22042b5854a0ad2199c2a906650cb6154832c86570aa419545b982fa16e21b6c49306d90dae249836a86e3124c1b8421f850e087a111c287044508961438224874f0aac1d34261850a09820c9c17b0325063e0bd818e832b05ec0ca41dd82fa07720f0c17d03c10ebe15583ae87530aac1d4418d82f6063216ac2a705a90fe624883f887ef12441fb43f589220fd210ec28704390886143822083cb05f40f241df82fa077a0f1c17d03c50b5e15382d685a70a9c16942cf854e0b3a168c2a705a10cbe154832e86630aa419843ad85560eb21f8c49107e10fce24883f2895712342554449891e1122222c48f0889110e2478442888f123c22344a9891a12a2253c48d094d12b624684ac9c870a9c7214dbf892236fa6e2c17d1b89370e1438dc29b7705ec6dd4e4b806636a2724c13700d936d62ae8c648b63130c2d846eb8f121baa382c7890e091c7e6da81ce853f167c14f871f0efd1c8605b87209c8f1b543bf4e4589ee13bc30841b98cfa06e40ae4e43809e13e416b42b181320254011429f853e0ac2720c4850d221272690cd21076a0f3c1e58bfc9a4334841e183bf17fd348660a83d71a41384670888ba87570aac1d54e3f82c238f608181269c770f0c6914e39823202340ae4e3782c61d7409386df8e3a1b7a70fc1691c3d38d60848621073a10aa250c48509410aee01882ba9c6713bc2924e31881610044a24e2f8a8e15142664e2d8eaa1e1e3c487869c5738ac45c8231116938ae119823b11e538a627785209c4f00bc0334e25980e34b41db8d269c47309469983c11af13886334866f0cad1c8614f802d01be1c8415843ab8b0e033c1d54e1f890a1a4424e8dcd052510a6082839d08513876296806f096e069c3b086f58e1e1bd270dc8fd119208bc48d4e159696385270cc02f01ce385e00c80669c2b010c0c94b4b89ee13cc33e41cf82f2073a5a2c2ab018a0eaa5a1cb43168a0edc5a54b4387920ef45a14e1385560eaa708c8f5045e24323b3c7670d7f1d3c35f4daf82f613bc0c746f79b5e1bda707c0870361383625b81870d6e1d82705c67f0b2a19025cec5530a9e1332209c3df082512be0bb806f03510d0634f84ae8677382c19d8b9d067a2f2a19dce0b06820cec5d043418682382e5d78bab06a62e5a6cacd9511da236c11888de9c1319bc33386169c0f1a043204d31850a15e42be826086870d0c19f8d308e3f1d3c38f46d58e9e1b52702c56b0ad219f2701c6550b651c8639086d78e1e1b5a572c35306aa2b9231ac4c1098618d26ccc4f91b31380606b812686df1234049836e9bff1a8c2564dfd8f261e543b74dfb8d0a0a426fcc4850d1a0e6c24f4df78ae60f3c05b80df039e1bec3684df58c4a1a4c33e4def8d4637ba6f9c5f90c1219f26f8c3cf01bd1bee3c686fa9bdf12340b884ae9bdb024c0594deb98be065c6194de999021354641420984fe08226c2c27b1b09379e1538049013a0b5a6f2c20d1b31378e1fe89429bc3345c1ab8bb29bbf1c446eec7a10ded376e0a6815b01650496242849f024a37663a985bf8f2a1b620a1c5bf0285189631286230999375e2978556832305ec0c84d9982f636626eac531065e0cac00f862b09992cc658d8b3f067a2cc26e9c14101513746082842c97330d1419e8b989b6715042b24d19892602746d94bb99a3234741aa8bb89a330d4c1ac8b98976b2ed46b583571a31373e24281691b0a127c6e6c7190eb31d6c3ac414384fe06042a081b10286082a6e5c6210212094a6e4c2850c62151433e4dc7891e0a14319867c857300cc15c4dc58b0e033c0f0461989ce00f416146158c3219a430a4cff8d2a195a5c7cb8f19fe0d446774dc38bae03f41104dc18b0a18cc0f140e1878602e40704dbf8bae03f41fa46d38ed61b4a077c5f10bfa19f2074c31700d501b6077801301d101ae036800f00d536f624684ae8c0f17dc303867c9b7713bc109804b032536e66db80e49b630a9418882ba800b00140018db09b6f030405f815c9b6b1bec3c6877a9b6715541b74373892615541b942b7854a0ada6d8c573039d1ba6249836e8d6f1adc37447298e9e1ca26d7c7a10ed91c8e15282bc8d531aa439147318eea1cc26d4c2a51b511bb63c686ec9b5b07f439d4dab803a03b239dc29504991ac6358873a8e4b138c16046ad8d5a1c923c7c2a505751b9e3c786e69b53137c15e4da7818603b26d2cb6d09ba2dea372c78d0dc9368e272850e9b4302b46cfc7570d971dd43654d9d81ee03ec0114d9b81f203d40114d99809e064a6cbc70b0f421e42149c27b052516e60fb80c303c116ce2dc84bd0b6536566ca8d97045a23ca6cbc91b1b2b08dc11488fc9b27102c1fe894899a7364c675835719a5364e1a2833f19bd364610682489b1f29e41c888789b1b0e241c683751101362e1c5838f06f229921e2c3b3078a305a6c4cd891b16009c5ab4d8b95ce3626014802b15ad361e6c38bc706aa35f26c3c35706a62f0a6c2c1690521) (q (ReplayFast.packedGroup 6 0x167a792c57b0b5d3c8e1888f2189ba0ad278fc0cf0b0e0792726c0331c993c7636a80de9e37037c78cce470b3d12be29684ae9e2f13b416a4f15818a03aa563c4df158b0c4c15d4ab5956a2b1c1a88ac49e2718dc08f82789e1b0c547864f118ae6167a787c9bf045e284a786c4dd05753c2e459822f11bd3c2614382891e0f010c0c64f058a82158a728c27d0c3e1b8a533c68f10f30594728487190f221c4532838710ed21c61cd838310e121e643c8a67070a29e2753c5851d4d3c0e30f86429e0301fc0af81289d53022c754449d8d06127277fc69b0c253bf6046808f00453bee34d8ef49df3040c30f8252891b05c42464ef78baa089277ac16d09553bce0b78dbc84171a440b38397094103ce2e280f3041539fe2398e7e9de311ac4f941d39b36008c0e982209ddf14fc2b14ee992aa2494203894494ff29fc4a084091251344e6898ee89c73141471c4eed81fa0fe2775c451115d3ba649184051251344e20784031291033619d83431a260d5c6aa40c9819a03240ae4d879aa62f1c19f8d2a9523119c234844f13512a366c38d2894ff103c2058920911f119c23484611349221653f888f06ee221253fc39106f62a32534cee9152229fc1c38a6895230e041cc8a909dd3224c442837f10f53b9e7738aa911260e145484ee79dce0e6c1c38a8c9dcf223c1c188849dcb155404e8370841303cc1044ee3826636da770c03301d51c3638687129cc305a47304e7d8c4239f276fc37707220e244384edd9dba223c1c788929dbb0e441c98aa89d6f041422c8e00973311cc29b868102c60e3c74f8b991c1d14a60af868100fe3ada293c527097214a26e9c15f0d9a1b746e94edb80fe057c1c88e9f1b3f367c0544ed98072061a6e0c1e31b82161c2224b458cde17442eb8b4508893b5e07a821c9dab030c0ee4dff81fa0fda24ec49d1bfe1902707c6831c1d08262e282089da704540ae4ed18dbe04a273fc1030c3e39fc0944b998eae19845cc46d988d61b62767c27d0e161ad412980f1039608820d2c0570a0e0692766c6b30de53b2e0b68e9a9d9300bc6fb80229d8f37dc0334ec59bfe1272761c031056d3b066db80ea9d7f12ec26385b49d7b136c2da474b8e961d4a75dc29302523ae636e87189d6f14dc6ea44798d2e11e275ac3231a31042e085810d00453ace0ae821703751cd63a587349c37141c02b8e1a9d63137c2da4eaf8e660d8a756c5cf0cf93aae1928ea98a860d8a753c5810cf93a9638c87590941375604385411ba93a8e04380a89d4319d40dd4e9f88d61a0c1614e9d8eae1dcc36587511bba021c2a08db30eea066c05542558206187c12a4e9b8d3e12b274cc68505263a5e3218e958ed61c4a72fc1691cbd394e72985629d2705047284e918396094a747cd9f09413a36310832508593a2e6cd82228d9f1b3c0544e8982c211ac7424e878c661122742c39b1cbd397629f8e5c9ca30a4c72880a89d0715047348e818ef2158a73fc6430dbf1b7c3ce46db82521b6c0544e7d821210b273dc4ef1cf3010c0c84e0f9c1e0b0a6e9cdd3025139de2a5856c9ceb13bc0c84e738d0a0a4a738c4f905a939be0a880b29cdb18742164e6b823618cc2234567858a0dc433a83f68ac3159c32e85609cd30584733c68f0525399623b84ac9cc7190c33085629ca31b3438c447988f23942730c6910525397e34882931b9a0b0a72ec08906c5396e3b985649cb304a46ec82c28ef31c6c3bc4e5782de12b272ac0d10271394e71584a09ca305b42564e398a7e159271ac2c31c571d643bb4e25838601aa70ec543036138560af8e149c3702ac36785649c2b01fc09480ad0db71b2c36d442b8c3a10aa707c6431bff1dac3a94dfb82da36f26fbc03f008205726f8c6b30dc136861cd8da11bf1375605485630d9f1b3c3bc4dd18a920dc214fc4d9053d373e2a4856c97730b141fb4bb58c3a1d325ccc7730ac51e96067858703c51e8e007801901d91e8632084d50c8506e614481b88f3f05dc70e479582f638523c9c1791bed04960b18124828708cc0a144879a423892214c48708511e360148df084f709ec6e7478997722ed23c1c48f1c711df62438e3486870d141a142bd85520af23bac2811c1d1d6e7158e1a891b12346ff474f84f637ea3a6c4871ba11c9615087248e3b0cdc5cc449f855237520d4c1770351069e0bb81a68587121424f427f85420b0a105c27f0415061e0ba818683630a040d8429184f60a42147c27b051d0a3613d828c873f0a8c1cf42bf85420afa160c2a1058110b6243842c86c7122c1b1471b8e3a1c6a367c71d0d9d05163ad81448dbb1d6c36e47378eb61cda387c75b0e991b363ad86cc801b1c3c00646c18e1e1b0237fc70f0dfd1ace3a786b28d8f1d3c363473d8e9e1cf23b9c7750ee51d063c487408e031e2438047438f121d0a396c7890e591dae3ca87928e971e543a5472f8f2a1cba386c7950e191b8e3d086e28d6b1e8435a47498f421d22399c7a10e651c2e3d0870a8e071e8438147618ed61df2361c7830d851a9e3c686a68e731e3439c46658f4a19923afc7a30cc91b8e3cf8664896f1d8425b46e18ebe12da0a2c6e302891ad63708144801b1ad400646b38d660032357c6af00191aae355800c8d4f1a9c00646d982c6121424f87530f2a1b6408181270f26187c32087510f421c2c0f682529c9f) (ReplayFast.packedGroup 6 0x21c27d0c111088935160b684a8968f07bc5844b27968e0bfc1728b26968f35141738b469a1301341684b1d963a0bcc1738d08963b2ca416d8b1c9f3f053c0a481389f3b3e747cf838107322a2a7cfcf9d11020dfc4464f9d872e0e541be88829f3713c41694f99809205727cbc389071a0e2c4464f91900e10244054ddf92ae24ac20489428eeb0a346ef87749a1b03ac09c4b2b9f2e2cac7c882ed1a192cae7cb8b2b16360b945904f979f323e447cb8d0c9f332cac58b4f979f220bfc6834f9599420b9c6454d0d9a1a346a7c8c2f31f213e4e16f82f1190d3e4617c82e11a7d343617f82e71a192cae5958b3d05be2c92595c2f105b62caa7c7c15502a63e3675381e28927124c049815c8f931f1c3e484cc9f1705840b287f89f13227c48880d711bd364e6c989549f0f15342664f85810e0e6c6cf8df884f71a4413d4f8382e21a8c2554f818afa16ba7bfc075086e0cc27bec66b0ce2195a769c6930c1d123e2478ed28253058c0944f7b87523cfe25e8f3e957715cc0e749ef959201624f1c9e313da0e0c4f74ab395762aca7bcc6051e1f07fc39d4edf950a2a6c1c2888894173c3c505471f816e15cc38f8ede9eef0de44f24ab980522ae27bac8c511820ff445f4f738786167a75dc0311ec9368614a824495931b043954ac382ce368255dcabb15922b0a54fc599153d2b261a883571d762b227b8c29503913dbe0f3806c9ed700bc70b80ea95a704dc565c1fd00d92aee55d834515960ce45694e4182d21a441488dcd1c813d9e0178f65808601a2793c0c303c51d7e2f287870ebd3c7600983a89dd715f40f14ebb891e124c196832b002212ec3914e95871e24ca749c93d125a0e0c49f495184ee01b22d0c0df1c8e16823b4c7691d26253423589509d27114c22f89569ce315f42db4e6f8446077a72dcc8505853696347853f02ca0e1c649cb6705213216715856498c71a3c1474b679cb61c5a50fce950c81229e10682448fdf0114168478188e60e4c03f815f0d023a4c75d477f809e39c23b4c8a71dd622a2394c6990c2d1c960a38e6e8dfb2bd40f68ae68d8b1b4c36246d18e7a1bf235bc6990c1e1ac633a856c8a6b106c1a04025806200cc15684df05661374012807d0a6a0f0c5bf453580fa0f0c7b544ff884a038434c867c87430d44609436188f60444241424f88f6120c088844881c310942e5841c804b3694012807d96ae2fa41a88bde804b00940098011001e3dbc03e8ad7160e0d4457f407d897a133c25c84ff049e15c405c84bb099e12e4151836106a212bc0bc81ed07421b5439e80e11e3a00ec03e86b2895f0d4462a43dd89c60bb401d82c087431dfc2b88f270b3e17641d086d10e721e021d0c0b901bd0d862b880b918ba07b41b0877f16cd0d862b880b90e521cf41cf83a107ba109c16a8331191a326465184e305da0d82127c4b90a6a06740cd824f18de287c61f424f833606742b880b9097a12ec25c83510d62093c0f184af041a3192358c4bd097207840c984af83ea30c2127c19b033a1ac412786f30e7a0e7c1d083dd084e0b541988c84849f093c2578f65041a3112358c2ed00760d1435b8331065e109c1af83a10d621c9235bcc63041a30d229ac4b9099e15c405c84bd09760a8c64981e703de07840f186b70e561cfc3b4839f07420f7421382d50662321427182ed00760b0428687ef064a12dc29a8c98990b32341a28c848d6f093c10286f50d6e38347b2820d18de12bc6224f65849e30fc2578c2c9e3b0e7c1ee82d5190d324e05c8c931e3a1dfa649c4cf0ae202e425d8b679e4e167c2ec8f670f0315c405c839f07420f742138331084232d41a28c9289ff13fc151857116ce3d943c04a1f841a064a3c0c57101721cfc3c0839f0b3e0f742ef82d516d607d45b782ed143d3d96151857116ce02e47b24ed983ea0782706c4e51db12d9e0f381ef03c22df45b58205041a2d945b3817509ca066c01c852d1c1913fe27f877b83da2da227fc57101720a8c7b8819b16ca2da45be819302f208140e78b670df61bfc296877b096e13fc2cf4f7193b20bfc5b94f6f9ed62dfa7b6c4e305da143a7b5ccc31ed30d446524f63841a07826d2ccbf1ec636927b3c73f1ecb1b5c06f4f6386a23282776c5d71dd93d8600b832e9ebf0b3c16b804506413d76302818583fe16ca0c1c175030606146f84f5b83fe18147014f5982c23aea75cc1291d721d3a7abc0bd0aea0e827aac6050b651e2e38d878a9ea71a2c2f4878b0e360a427a8c4bb098e16ba7a7c4c3097a1492141c289050607221b0c03b06c13d3602d87670a190d861b082c09e97138c2864ddb85120a0c6ed856d03913d260c784b91e8a06327a3c2890506376c0e44f0b8af6384a370c7290dc12ad655a8aae9b1b10bc1d349b59e1626d2390c3d70e412afe007801901d52ae601d805c81db03b413b85b6955f2ae455f8357155d2ad655a82870512363425c818e9e8b003c3c74f43850e0a0c3ad4f4183ce091279fc0130e453cf600787229b1b363455a4f3b816e07b476f8e470f193b7e26981ed1dbd3ce613f84b3073d1c9e1cf86b18d621c9a79bc8010462201276fc5731e4d363614382890e46003c0c64a659dbe3634532837b10ed3cd614382891b5d3cce28e860e9e6313747274f2f808a0b52796c3110a4d3cae26f8f2980621c8a793c5dd079e))) (q (q (ReplayFast.packedGroup 6 0x2ca83fce2b1ccd41f66c58926a0f72b7416f8ae2a0f3142428389589c571de47154d79876e0f246bc4c17879e0f1c1da8c16a0ef00f46f8507596f6066c5b250739972066c61d4c9799522f941e18cbc987b06241254c35992e066c61a4c31987e066c65f4b3597da2fe41df8bf095e32cd45828af103322bda59acb35033a065c61e4b359862066c6364b3196620cd41a48b34a0e313cc0c8506f89e606d40c8506da0da0f5c1e08cfca0db33841e18cd6a0d70f04657506998f22f6c1e18c828253058c09447f787120e2c3fb4e5b8d1a396a833cc6515fe065c61b5065849607d47f5504ba0962bfa831c8c5081e23224ecc9df13b2102c4ed4c0398060bcc5774c2d9892066c616504b9942066c61b503d8aba2dca819c3671bad0a7e0be9032805b00b41eb829ea04b161c81e44d789ae37a2203c4072049409e825902696cf1a3c5b38e68a0c3040c7ac4ceb97260ce46754231846222b282ad0551235409e8138916a0bf03241d4505d82d21f2a53fcc17077e3002206ca7f124a24f42068954a0b71a3c1485055a0aa245a715c68f0ac5126624c8e2b0ac1416606180e6a0af0b845d3505588162442729c68d1ca5414e0b48691094241466e68e60a09f1a3c2af501ba03624f2826c14902ae02ca825d02702c222a236fc61f02061b7c3214e5982c222b21a1c72f0ea50cee0b38e58819b0cec066834306b20d5468a484d909a0df44254e5980fe11a472c50498f4a3bb2823c5371e054116239845d08de2a62821c37b151533ce67985dd19ed33be6778d639ace177c6b150418ed618f281fc38f10d540ce8198022a07b033c1d6503b88ea195a81cc7ff100a08dc40a503781a2080a7f2c2651fc92f365e68dbc9e6f3cdc40a4bc596020b9c6444ba5974a0bb45e250358292088a118c89f0462227233cc67b0cf219d4112815d20663eea762c46b1d8940ce33d8679018e3f32818c0c501cd40be29b8d80a05b0f9418e502b89e20b5a707c5371c1d40a65f481ed18b93efe049836c94bb1a243458a5c9a8f1a2c7df4b4d804e00a45af4b29a0522d3417f82e516512d365a682e71a8d40a659c8d3b05da358a813c16902c6227a812c921124610044944407880e25041ff8948963b2c7459c8d1705c234ea811cdff1a253ffe27882ce8aaf12e42ab4ee98a6e39fa689cd131dd13fd67ff8ff48aaf12ec2ab50218a5e0cba418c39106ee20c280fc00f0022027a80ec04905a508260e68208a037101449c50199152035c4745017803a039a155c14904410a9e33a80fd05563bb41538b9d02f605f411242ab8a9e154c33a82ab1ffa2e740bd82249ebf3d7c18c5015830203ca809c4e90a45404633f859308da400a807c4c3098e155a806c14907e903e6110821f01f20642804c6710cea076c80482249c03040c700500b88363bca804c14f04c1401e16283f0a00b05ec0be821ea007394430f87910c81400627485209f0f15447c345e98cfe164c2f44c0598360ecc6024fff85560a9c1f84ffd82fa0aac2c384cc9ff707541104ff983da315a7fbc04d04493fd66ce83f68bdf15ec2da45eb8bde196c2f54fd58b2619024f9c5990b2a27ca094c12909353a361fb8fd507e11cd670984488213042439a8e8c9fe7164c2ca88e48dbf1b7c0934ff18b3623b27f7c5950b2626fa762cec51e05210e236859b0c8d20fe41f83771085280e1c8837b14053fb60e88dc29fd703f41124fe99fc62f7417686fc9fb719ac33a8fda9c6f38dc1614fe7848218427f1cbe71fc633026eccca517be07b462a41299bb204a27f2c1e504053f8e0f68c5a9fc30b6c63f4fdf9f2632827eec16b09253f6e20d860e9fb311ac7204fd7882a37fa7eac0f70759343600e810d1a193e4e7c98c769fa7111c22081151c251e163b587849fa31a3425044998d1a12627e7caff18ee0be46504c75807631d47a54db79b6e03fa7e6c0cb02b9334e6698b93170a0cf45c446398c721b8a599cb5316660d145714d6d81fa088a6abc4170c2d350659f8d6d05da350269acb531a6a0b846a44bcd82920fda19fcd57179a0cfc69a4fcb81963eea3a7c1610e9d3ede3068fb6825b1834293412b825604ec09646d98d061b627cdcfc1009e15547cd4fc9907220c4647c383106d314e0258192880f101c206893897ab07b45ea4bdd991e2f740f68c529f8f1e941124fc599022df419f8c989f573eac640834b16f93f0e08d82609f83013c0c84faf8c0a0932446c04b1f5d1bf637e8b089107220c1bb888c9f7f3efc1484fad95fe3eb463b4fbf8f1617b254fc595153d3ef602683ed05a93eee12c81e29f73004400b80689f6f18142704fb5808601041124fb3994a07ac62a4fb197a607b46174faf8426064a752c1691d493eb61708c869a1f0bb417c8d0e9d4b1a447528d8498eb1d9c02d4b6d9f5a31d41a28b6c9f5b0d5c19e8b709f570d247c7c35116d93e161ab8b729e13138c3cf477582ca1dd2294c3930a513a0e3478e828f2b3c243ca479383da1e4a718c0cb1f1d364e7188d929d57059c7c2471f83da1c7a746c08b1d5504260848e8c9d4705947514e8582ce3a12214c459085138360cd8e0c9ccb05b47324e7382c239ca74fc1631d3d3ea617282f118e53e9e6208bd307ae30ca7d2c06f0a5a069a7d1c42f066137fe2eb8dfe9f3b13a4275867c9d9711dc76548719f3a) (ReplayFast.packedGroup 6 0x380278dc38720fd04f62b880b91e3502b60d98190814f029c09e80aca0db1a1c38a87170f0e1dcc85c85ec9d2b3a544a9837912613a561bb8e949d6b3ad41ea83c9196d3ad665e83cf1961386e04490aa8e971744111822503aa0932216c2c30e9610b2367d13b117e41b40e1880b227a24f4367894104da22940af826f12861a0470d8eb4a27f106c6f7513d8386202c1cd826d114a057c89e90e10d1a06f44688e9d117d44f6136846911493ad66f7841b12410d7675a835c8d9f44ec45f86870a0a070c405826d114a057c0de88d1010e01fc1c986cf1b650cee1c8833aa08f1a04823513b838a24fa89cc4b9098616da836c1bd11a13fbe2e68616990b1a34621839b19093cbe21883a6966b41b459a4d378aa23cba5e8c4c1098e078c07c4bbb9fde27125d1cd3717a22e8c1a48bbaa26f0c4c76151359b861082152c2a516d92e861a7834d174134de69b834b06ae35c269bcd3706a2347a6dbcdb702b930161a48c04a1030d5c6374cf984ce077266cc34b06ae328a5f9ccd919f20f045f94bc79bc23594695834b178d37866f0835106922e6a6a9c23b1231353e6a990811a9e0d145d94d539aca2f1c19c8d52a267130425d8520a263131425f8520a25f09c4126512d9bfe3f046b64fcd850e03d47e6912b8b9a08826bac4dd09da0c1c292450d89ca1432692c285050e07dc0ee4c05855a1e241a5834717951b963728c211a560f046ba46e5980a0f341db8d24839f0594408418789ca081c0cc850f0ec61b9437d81870012073a894c17700de1a9a83bc17520ed438e00b90e2a24f0e6c4f25125862238ca891c38f21c144860b683409b9b310c6e6905a8efb115c3be511f8b960fc288ec4ed059d046688c84df0952129c0a3869b1e4a046288dc4771a89446634b8475094d04662228667094d045608c81149da33b44320462f884a107c162862ea22f40946df511582de12a2317c62f06e1444e16290faa22315e42bd8fa0a21f1c8c5b6510d8e360a4a885c5cb08322ee2794c3191e520c7a3c5c78b0bcd44261388482a20f12fc26585aea20b20dc1c989f4a207136c2d742cd8aa20b341b8510189be0ad287fc307056943f61c9887ea18719ac33490c2822b045401150fb87e60fc40ab867506e143e60b58dec9d0f0d0434f816d1d0d403607185cb20193a5e74b82909d0f1204253427584ea11f2317c15707f1046e08d8e868c5718ac31784cca1ef152437450f581260dc2879c0750661405e0089016a1e313ac2e784cca1df06fc7e050ed8d2e3bca005c00b010143ae34b84a6a1d31a642b650e78d3240762e5860e958300640734ab195820d44558436986d24072872c309056d438e00880668ddb1a7c25341a98d3e373a038c6ed00e206a408386a6a1c31a3416146f981161be286fc5a50b523e1a86ec2870b9a19f227cc04f09f1436e28b8511099943662e5861089f313e416950d780ae1ffa86acfe305d22f72869c5d307ed43465ed81ed18a1433e26084bb0a49433675381de9fe3164c7f850cb8b0615fc33e4ca9877631e21dfc3bf19511e1627781928da31e1470545778af215dc33e40bd8ae602f455d86d1073d43263148260a18f14742b64e1d81163872862c5c90b8e1332861c2c5177243060ab8370a17f145485f46238c4e188c33784191da616a474682cb0c49310e3468c42a17f146c31250bd8d26195a85dc2c51dc91796343839b18861d543ab87870ee6179485cc6630ac9310e0b3839b09411dee3bd8b5697ab2f5462140618b960fda02fc0610002017a85bc69b0836129a70dc541010e386a85ac4dd0f1d42ce26084c7075a006416949f9859e3ffc4f9c4f50cf927c64f988ed13e2166c4fc49c38a06270a858c17b03753a8675082248093012416850af82ca0a4a37bc5410ac61bdc0d846f98a863aa437c81b0a15b15ec1d340dd8a7e0372855c38714cd42a601982b6a14f14c419550a58ce2199c2b64fc781fa37fc6df8fc11f8d3a0628b85110c491be639b86f881c71a6c6de40dd8d1e3a04147400381c6000c06e50a39462284c4278da5144d0d8e0a08362a14308bc47c4aa58d1a1a0c53049ab88ca11344c4445f954a2aac22f89aaa13f141c2b04a5d8d0e29727fdc5d11ff5402e34d900a9adb175c6b64fc189f23f02076c20101d9386e1cc8e1a9d670a24759509ba0422db27cdc4f31f352e2611d89408e3b0d4419b8b88866b1c7419a5099a132426c1a4909d86a22e1284dcb8b06ae335284cccf519be0d2c5c9501b86aa0d1c5c54fc5802600640344d939b26406c4a044e989d213742914d158dd61c525b6cb6d1f892ebe297832a866b0cd419c834b1a290cd65d08335175d425e4ee838f13b5425668b909386aa2eca848c015003601a2844c2c51bfd41ae2438d21079a0ecc60e4a9ba1122a6a529ca53130e114c5284a8b87120dd45455063808641c27bbc45d08d22a5a08ec0750876047269cc32908f92e5e5cb906b17d52e5e1df83d717c12cde5cb838f1eed276683189d8964f2c9c6ae8d3905da2cda847c23b12a942360b78deca0e741cc581508b89e6063a827d04f20b5422649f894787fa251a71ac68d1c6a158a715ce2b20b5421e1c589f4a10b364c45f508398de2c1c0cb8c3e972f279c1bb89f48e3b1c741a88349172d42061a88337175130c66188b06a09f1de482740918122)) (q (ReplayFast.packedGroup 6 0x6bc12a40f1824209cc138826b04ca094400f81810f4e089c12587d1157a05ec0be873f0f7a1a14147871107c216ec11280f1035a16f43e341ad8e16007c14087eb0fae396408181ad04a90f8634287cd003e150472887b884a3007c0d5812104d607241388273030212fc26282510a420f8429a87e50fd21f545cc87e684a3007c090826b04ca060412887a78a6a1eda128d1851562007c0c087b7003e06ac0be84c501f216ec3e787bd04760942366cf95160914d60be817b047e2e6a245c3512095048600f81ab02fa006c25f817b098a0054663829521fe1cfc090848b039242c434f824d1d8a052429a82d51b7a18343c78b2b0f81122e09090ff198e0a541268ec5201642448264121998e0a543de8cc70f8a04843d38295003e06ac0e487cb072e0e1412687c10f8605162a490c68243331c14a801f03561f140e490ff02f605f439f8227003e0a0426584bf09921314126848b1d8a173414680f1029e052438a87190e021b343da87c90f961e9c24490531cbe100c0438ea307f6112c3e08145161a04842c587ad1caa07ca3e2c7c522ea414c3e55175838e1f341c787ca8f8b43fc0bd817d0e7e132c25f84c9098a1f243e583fd0f8944c613380e4a0db141483650ff9b42331a665c01f03021eda663c01f03021edc00f81ab02fa05ec2628b9b01f243fc2dd9175038e070c898918515624644128d131003e0a040be87bd0f9e1ee43e6868f18c6150428287110dc6331c1288ccaa2eb05ec0be8b9b003612fc262801500ce2bc48418521038a45d48c8c7bd046a1ed28bac17b002a006c033906722970d445b550ff803e06ac0be817b098a43fa616cc2d15e543fe10e80f9029e19bc13041558e7e092a0a9c15302a93b160be817b22953aae0b18ec4976b116c5da4dcd8a823aaa0b4c1691b99076608981d8a01b08fc8ba4f2f8b063cba0e7c169039d3ea626e90fe954b105c80646918d222a92692c0c31a492b465588ad0957b2ac455e42b1854a06ac00f82b09d8b1a0c7624b31855a2cc27c9cfa91f253dde2378f769af30f3c6bc518f81261ba28c6c1c504951d36229874ca0bb1c6414647a98d0a42bc73987a8835f06bc37141ad835a1ad2245d05d0f790f860e384bf098a46321b2c48b0e66394435a83e106c94636290900b0a45462e0cb8c38a3131cfc20f518797d207a462e50c78d32431a8c2cca102f631940cc8c36a307315463281e917bd46062358e5e8f6308ec2828c92803f007c3d85075a0ea2b5a8bfc69b0959443e0ab81baa163006c00a8066803f42c4264801f065e12fc8874f1b82ca3c6a887c015221d42c604e8555216145f61c7917b88d2397a2a7c54f0375191e58686150b9a0912322c6470cb219120ecc1d904c134862aa90209a0f05a41c1853f19252c962f985ff0cf92c76517839b109d1f7e3ef85370fc12c5e33a866b0c1d121e2e484fa878334842438e530781287e3428a1f051d0b7658e8b171a0e0bbc16e8b24a2f30a94316863121b541de2739076962f341c58b82e31635341e17582fd05ee341a855c4490886189c2415051a186373a799cf8b0519324e3478c929cdb0e4c1bc880899cb058c8554cd185da3342589c46104f52c3634c8f328def2c3416f8b1285c30b8417c8ce484174144105442b8a6e1bda1f1c5cd044504fe1ce83e3027e10aa220c441028e34be33384ac86c70e0c69743258e6e1c3c1bc832506c639b2820d0410ea512ae34d84aa9a470edc6914f1b8a7e3c6a1d8c3b117f93aae34785649bab0e4c6ea4d8780fe3aaa5dac325176934462e6861297531c3477c415582aa19f25cdc5cd043d0cf66c3833d1736344219ec33d17512e6e1a28b9a97530d5c5d4506b833630e2611c66f0cce184a1e0cc23078235da729c3fb20d5367e0b38d9f05850aa610a8192854b0aa41524c59997a31640f58c6a9a5f14fc7294ac380fe2b0a685cd2f163e0bb468551778a920daa1b9c09d06e545d60e8912aa2e7173410f8e4501f145c62c183a6a2df147420c90e6a2db42a409c4e35871e14dc71a516b847624728b4c5ff0d49459e2d68614a2cb045c03b4d179a2e359c1eb8c0a9c6f058c2298e36a2c7113c2348461133d0df61be8a36a1a34344641509582de038a849d093212a0d3c5cd51618af616da8afc40b117d457645580d711d5456e3498616a2b33ad45f149e793ce0e144fa51578d3637ea8aacc7b194e0f045f1514981ee45228a9c6750cd6185a8a8c5a50b5213328a7ccb30bbe32da8a6cc07078e30028a5c5cd044945262e583f4a28f10bc23f4a4d86f629328a2c37b13c9280e049808d065d20fe501883ea10342045b5514398da17746385093868e424a488c6cf122144f63d28dc2a14f402c0334025856e009415a4feb8d36105c7794f0587263c126fec63d1bfa157a0c3c57303d6061a39fc5d71fd51cae21790248d8300e4360402b876e00aa360c19700b912d62988435066112ce28b90c4873f432c1d64079886a429a015c0b9054600ac01d82eb07be0e7c25a84b304fe1cac36b86c1001a036c03c8058873f02e4015803b07be0e7c89e873ea283137c2db513d8dae1b0406d807f00b144ee35483dca09310bc1d649f183ce27c26eac15f00fe3752756d0491b852b5625d84c70b6d2b3e2308a38956f2b5455b8351159d12462488eaca1733a9c0f250ab88de) (ReplayFast.packedGroup 6 0x19d43358612a37713b48694d1d8a661eda3e3c7c71a3a2c8c1778b3e9a3b0bdc17e8d1c9fc318b41304fc38cde3f0a7efce450c2217340ca4fc38a664672319c6331f853e4e7c98fdf1fc2322a07fc01701fd46e68588e12a36f457449f513da27a36fa7f3c69d1fcd117e548845ea0f7013416a5057984a06327e9c16b0271194e326865297b33f4c1d341ed98e2313c0f68bd8972b2e5483d82f920ad40ae815831ca36b088c11291b383ea09328d8cb1722a6323c122502b8642106481551af8d264072811c3fb20452e7e5a58192972b2e545cf82ed15b546b610a867ca35705cc125821302b9037e6e280de9be300ec2718df087a70f4c53f51a994fe0f5c71144918922174c1284ff997c63fe465b4fbf9f7e24428d3c2cb09f52e965d28ade998f284c5198cc7145d469615287c285130a243dc8de6a1b3107434990d8a34742c48d0c0c91c25194e329867c9a0b04d4252817299c334141e983d519c1341666d83d71a092fd61e88bf49a670f341e783c91a65467e3dc82d2a33b17542e88250a3330e3c8cc519b8a6219f28ccc3911105465e6d48614a32b17d4300867c9a6b2c0465982f918f52b7618082e915b903fe00e80fe8b733a9c2dc4d0f8bf6182c33e42df9a6a343c59182df1659061e2ef84d3030d0f8627d83e0a327173430842a989ee0aa2855d0ab08f9464633786670c212c767e78b1d15f20bfc63f4b1d85e20bcc5824a31963a28c286fd0df17bd31d61768c74a30b03fc0ae51798e96092a1f6c3ed05a13d3601c84e51e99285e1cb8a16a2eb042c0ae516189be45828afc80b0ffe035c3fc451f9dd6077c07a851ea2a301d40ae50ff822a1112878c1ef196d437e0f78ca48a3f0f8c11184eb0a3d437614783f2a18f100c45d484d909a214a21fcea703c10df6863843f06fe0df221fd0c714560e545144333887e0cca809c56920250cce2988332887b10f40a941a3845e06040d150db8c56111a866c28522f219f2393c3df017215c439386188247327c0918b72a1972dac635812317b1431e5128a1d0706288a7eac0c90045345608b81130045133626680b28347068c68a8d849ec711c47ea4da3856206ea612c04b008e057260ec0cf0b0e3d8a603c4d31b452ff600e80ea81ef0fd407b80ea94ff29fc6038c1d07a22ff2603c3b90776301a53fca7f18493f9e2e68fe6a18b07e47244ab3865e0cb42988444809b2acc0264ec795663b1a3dccab30f71132655984c8964b2acc59250bf956643321cfcab3073d36de5598db69d832acc76046079566181a85ccab321713f365598fcca0bf2acc82f4f8d95663e32858cab3219515de559857693f32acc4fc501d956643726dccab31b713e765598f9c9c0b2acc70244ff956613fa753cab31d4d3b8e5598ee281932acc0644eb395663aca6fbcab31bed06e655981b896972acc5a5479595661e526f9cab31be512fe55984be81df2acc0774dc99566372233ecab30cf90576559815c9fab19fc7ea4ed18206187c7684fbf922e0ff44894f998f52184a7cac69b082e40722bfc4c30afe39e41124f8783021be213ac27508f53ce60e38a649e0b071c4254efd898612f42914e37820a38da05ec3df01793b2614a824a9d5f12f42904ea3924a3a2e1fe89228e4313643904e8187fa239a73ec5dd0059396673a81c11c51395626185b495932b2430c4e358a3a364a202c811101a101440a4801900208a4402472183da1c82717c4ed05ad38ae45d8235121937d613082789b3b13bc2914d9b8c063c3a30cc3df0c3125ae281850712d5361e18d8e329a6f1834126441180761042695c2b7056a003c25c82d2999711d472b4743991e184a09fc79b0e1e1e5c3a1813e81bb0de406e4cc788ce09ea647c5ad0b4e0942600c8d10816235a5cec8c522be2322497cfc11bfd1ce6498891f0a3a24d4202892e88230f7c05c84110e8a1aa439c8f38961b07bc09e40df81be03dc1f94ab188ce116c51a49f38d0214dc78247eb8b96184a3f4cc1f078a30023f3c5371c551f9607887da8faf11a46c347af81e21eba3eac4db0b6d01360268f988fa3146c28a825086df42341b787d11f7e19ac1868ef28fa3024c846836f1a6e0db23e7c07f1ba5132626481388f9b042c09c465d8152197475786c88f970c8c73e46478a3a191a3e4c09b00451b861c38c8e81bf0fc46ff85cf03c10006000800901bd0b0637082c08f8f2d3c69582f31ac9097612e82788f8b3ab427c8d6c8f8719d433586108f83119c71a47bd80663c5202ec02900b91ee627889f2854b0a948a844b3854a12ca315c2a50c551ede15290f0822b0a9408a410b854a042a3dac2a5217d188e15286228f5b0a9474047a9854a43123d3c2a51d151dee15290de8c4b0a9486d429f854a0a7a30ec2a51f0d13361528efc83a70a940e944cb854a2e72264c2a51d9113161528e2e897f0a946fa43e1854a1892192c2a51b350a3e1528d9c80470a940114251854a13320d7c45b0a7e14dc340861d064a1e6c31e41ad8ef62dfa010c021002a03aa078c0f1035e09441a881ac84a305ec5b241af82f630fa0d6c0f102f630da090c6950ad903c60908265024203c413987d081e303c40e28121003e06043d387bd0f9e048407881c704e21ea4388817d02f6332c39f87ad0d0a1c2c00f8281099612fc26484c50f921ee424485bd0c3e)))) (q (q (ReplayFast.packedGroup 6 0x3abc7df90bd051a1c6422f870f17be2a446bc89a1153a2a0c5da8a969aab402c139848282133eac084841900c1042611f8109037e3c1a084cfab038e02bc0318065201602c40ae836d044e2db47868313162e353c0dd826504e61ebc08a845f1f7e2a44084433986a20ce46aa445f88fe48cc5bc903d08bd48ce1a7923186a232ea917c947070723a41c188e2a45b364c6a7522b99220d1465150e7a1ce3152914c483244f1e245d0cc05174148960be820f20d5421e107825902b940f681e8b7a9bc700748c2807516d92a5654e8de3152940f681e8b7c9f5743947bfcfab24392e865d08c7c826b1ac48da4131826a04c40ae47f58712421a3f6c36d21ea15347bf47e3a20a3dfa3edc1150891068e00f87ed0fb61fd40d187e2a3ab17348ea52238c5611127e1c6770cda183a3efc287018e3b5a3e9c6751f8516c625c85b0846723b411988b28e871f7c3e940c7818e1d0a8d3cdbf061a3bb2711d1a714ff0e7c315867c89f7151c27d43539c4629fc1ea8352a4431a6c34b85b29fdf1a6c7f751f5849a091434d8c4d8b9a183a5eac8b5045222e254dcbd51899251e4a38a9a890f062c24351d1a3360caa824c64b0b6d3e8e7d184c7209110f621e91f48197032c06391d103bd270e47689c31376141451249c38a12270a90fd19b066123f611588fc91e708d411588f28a5f14bc2988df32265487663b921b99b22dca90cc6930c21485e24183ab0889481e2db900f0aed466e297919aa0fb40849034a8ba0fa362c54552158c3a43d2909ca2f1c82284a882c52f0a62343a1d4c42f0751406e8828391071e20e2515ca3706ee28aa715ce2b11c1278e90689e29d57406c75552118c963aba907d01d173d483611a8910846708cc46d4bab86a20cdc5d5520b8cc23a62904c22f11fd481e24f867ca40b384c1e05203a04247de25a867ca3e317340e95127883e370c3958eec9aa7231c6a98958a0ef130425d8522928f251c4a94fc988ca118c4cd4eaf8cde199c30749e78a5a41da4d6c4c31d5d25ae45f91f7122125a64b589ad0a1225a2370cfc913ce3f243709126a29b18741b850df9e9a22ea866c14923693f1e10f85d10b5d385e0098e16930314144c04e978d324332586c3c3161904fe22b813e9cbb11a474b457f8b0e15fa311c7b50c4538e62c291f08d131a1c3444ccb8d2e332a6fec3871cb934ce21784bb0662007425e83ac956b05fc55a4d2d8d0237f209ec3c3027901c60bb80709a531a1c71c4cd78bae3f1a0e9d00503a52ffe68c8fc0813f027c0ae4bf197e234cc8a64bf19a5234b41ea8bfe86972fc45f683b719ad0d1e1a3834a97e30ecc1e68bf09f6b437c6324e8b9f6a4752675cceb122d349e2048e8a99d723a411a88c4970b088480283248fbb33ac46243d38fba05ec10e434386b60d0c1614353877a0f4c693434786a60d1c5c2520186560cb426091ff802e06428fec23b11ad335611d89348f4f40143d3435399ea33541a98cf0970b0d3c5c251fba1620fd28fcc8e1045223d23a1c0cb02b912ce288869909661d0a8fbc22f11ed2a46548827a99b71a64308434b8696336a74bc46f08e62a724a6c1611d2d042649888d3121225343b481089d2f1a1474b50d5a1aa3fe28d4c43908fd38ee14783f49c47388c8d48e3b14fd47d6064839ea0831a0c82082c2a3e7172c8ad4491892219f28f8c25b03bd47be03a832ca3db30940c851eb8a3209428f4c25b03ea3e328f3c5771d7945d67e0831ca0d705ac057806300ca45d2597cb0120d632ca172c2e5165d479682683e29a3b19bc68e51e38a8a151c8d84c7385ce31ca8f0d04d043937ae6f58b0a991f15142a38c8f0f852d2e0bf818f156b2ad45a54ef79a123bda7fbcfc109da3fdc16a507b8f7241ea77bcfc11dee0b3a8efc6990ad217e48664435886a11ea497c92f0e7d47763158e04a3b701d40114f4d921a08ec49441db89a63d320ebc1d703b60912778c2ed15fd11ae4f089db08d6258a059c16f0165294e08a8442935726ac52949659de225928ecc14f00ee0c928ebc3ab078147561438325004605740658224a1e70454879499388d6264a7e9c7251fa546166fb918492db1194231896ca0c31a2c83051d38aee16ba80dd01b046a08e448d501ba03623b2872c03121c9469e2e991a698670664619501b8476237a1a5d01b19e20d2c5c851d1850a05728e7c60f03fe454a8e6c66d0cf615b2358c6690d612eb619b8baca39718445638616a393079c2d94f4d83363d3261acc3515f91c7e5f48cc30e3e31728e3c4b9098616ba832c2ff15f5350617282e716092cb66a090651a920bfc596506585ca0b9c5a94bc5a0ca0932586c02916190b8e1718c87193a0bac57f42e3978a0bf41718afaa38b344c8dd8524a3870cbc5b651c1850e09448ce8ea701f141de1509076a1cf15cc6524c9996fa0ce464c508f99462dcc1a28c9099d7423c48b471d8e3a33aa863c9cd20a6276a508ca231c3e28427a2c6990c1e19dc7a243ed809a0fb40ae4f458d32183c873866f13f13aae45988b91d5308dc4644a8f996606745804a0989723d1244cca8f1d5228223f0c1570dd11f768ce82208fb3231486388c08c634674112462d8c6218b43e847d38fb21f843ee8eab0fa517b634385ec8d131a2433f8aaa89b3226406b88cc89af136426b8cc2a37f234c7548930a37b) (q (ReplayFast.packedGroup 6 0xf241d84045878a348c3f4402d805a3b0c0228135049600b40ec873f0842101c5e341d9805a01ac0df8fb91f82418c73c90f50982470a09ac0452365042632a9226819b3e7c1124045805a011412285cd1efe01ac05880af1f8a3ee484880310576008c7b28e8b097a3eec6fb404584e600b4022827100d642547619228808b09cc0168ec30c1608fc03580b1015e3f147dc8271021201149138483082e0dbc3f19184808b011476187ef07da467c20b91a906660332084c02d00d602c40578fc5026a120c08484170fda461209acec3244d04260168ec30bf6182c7dc920316d903a67208a46819311342318a76805b00b4787802d1f561814301831909be3ca2016c02d01d2093406486990a3a191c18990e30ade2db2064c02d039203a412681091e1a0322084c0e9005a3eac0e48ee5049a438c0848b6c8193385c06440e9805a3eac09a81d9049637fc07e91a7062603a470b81c10afe0eb45b6842f244d03a61258dff01d20c4c27091a71fae385c3d781c9054e09cc35242a781fa175c1538225036a062c53f42a78bae08340ea82a71c451c7e1c9904284f70f5c6524135826a0c547bf413584f607640168fab026918ce319839106ee218a319ca4d10d104d612590e30f5e18cc0188067064a010c09a4633a1c60c645b6856f0b131a7c20f456f8ada373c81042b1972e41a213dc02d039207641258e1721c61ebc7bf803100ce0c941588043049609ec0e4455186f243f22a6c3b5079e2f8213dc1f51d4107660ec841b04f60f8628e86b684f73eac016823f03b2072413d869b0bf2145477290e30a3641f418a8b6c84f7106c071814b0d363f6c7578795037507660ec802d21c6147434c86b70ada373c189909a83b309cc01681c91c2e076478680c883b33eac01690e303923b9408491090199042619784bb220a14bc79440c980620c4c03382b1162e010c0dd40bd87fa252a016cfab005a09341228679038e02bc058806300ca0424016824d048a402c3d785cd1f56032418983171f6e3b0488290f302ba084c1078325017a09ec13b81d9217a3df41f041d983b211f213dc27b0f9a09e205ec633017a0cac33890f484f711ec0ecc3291d2a4872064c1bf038e02bc058806300ca0424016824d048a402c3d785cd01923b4c13b851b0a2a1ed473d84bf217a475469c8dd6819302bc058806300ca0424016824d048a089c80587af038e032413c922503b209ec3e68cb51ff2112c47585371436390451c427b805a091412687af015e02c403180650212032413c906b01ea03aa0ecc02d048a089c126900b0f5e02bc058806300ca04240e380c904f241ac07a9225037e08141918fab1efe3c3458b837103b23c3413c8137128e3efc63187190e6e09ec6ec8fe30aba1c7a13dcfbf245e331c58991be83b303ac3e64113a1a237645d18349205103268438113017b09840ec91da805b04240328063016202bc016824b017a03f48d387af02ba03248ed40bd817a03761898f7e817b042405880af04f6445405e80c9075102f605e8cb5193a0d445bb40bd805a3eac0e380af03ce07d40fe824b04f63bcc33583711efe3c341398205044e03742a6856f0aa216242578351181e35bc05e8d3e8b132d845e78ba7170202f61db80bc8adf177438f8f6916fd15362a685dd195d154661383b71b06352405e8ccc8a9b35745df83511af5037654889590a9a03741db83b517be30ac2ae8c2881bb2a1c550853701b91536655903d0e3e0f1e1a88c9a84f709c4139802d0906364c13d811d911e397445441138c5a3aba016d00b021201940e38fab04e609c401681130832172c88f87af1fea451c13d8c9d1d2a0ca43b44113805a09c41398265047e402c0fe81f5021202c405781c71f56047408990f50a9a19d43388589078e0c4c7db914d01e21d0a1e3c66b0cea473c18a87d107821f9213dcbc31ac2068e1a88d7c823b032408e9184805b402c1388273047e17640fe81e7021201947d582d900a20fec13d85cb223e0f1c87a90c30a9a15448e784fd062a146c8a3878907f622640d18ff504a20ca42b7802d092e26867bb89a0913330145f8402d98fa2f940168cbc878f3eac1fd827b223e09c413981bf047e402c0fe81090646281c8a38c9f078e223c44c4a07a01628160e38e94878f0f241e38c12913327b451f8a051f0e2a0a13dc3fb047e07d40328063016202bc7d587af022643d42a686750cd619c48e787d1062a16246f18fd48227402c3d78271204e08fc0df827302120c8c0328063016202bc0e38227022605748c280ff01922acc2258e951946226448c828d04f61c545208a07154627d438290149133226429b891c91330a3413d87190e6e14dc44c4113822a47ba084c0af1f560db4084824d048a1ebc0894679883237fa089c5cd00ca02c405781c7037e47640898679176a3b4a33cce7b0f6a37cc80786788227019403180b1015e4764835815d04f2044c8b28022821309c40844d5591aa3874499410982122ed61898b6c82133eac08482731a9e092c057806500c602c41fd8dff1b261ebc8ec815d022a120488a4a919226246c2008910821309c4084445f879e357a147cca717c60f0c65b4109815e0194084814f00ee117c3d7828e88bf04240a7900b204e08fc0fe80af1f560db405881c7044e46140648d5508862db478683131a9e) (ReplayFast.packedGroup 6 0x28cc2288a2c93db119c519496592ca27b24d0d163134129ae2288a6a987736fc6c94c298a0a36ca4d3c45508de269a567d18904952ac65588ace87a32c24660819b18810ee61e883b9195d304e712802c980b090c01644918cde19d433b84908197032c0f04bff9dca366444743fd87360ff44064bf98aa23b7a5facad7033a2dea5f8c23b11592b965728b2306b22b6a5f6c19d19712eee4dc905313811126315844893e327c45dd88ec97ab258403f882c85e711c44b342db85b631cc57c42db85b60bcc57d4bd181863e325e7c5cb1aad2f1e0a484211b7925064a08911046e23925dfc0132371200640087fe976715f45cd42df85be2e541ac83571a151f1e16782d10def13047b042e18f8e0b8437b4a6594ca1fea50bca17109123f62e488fc972f47e44864b899a6216da59ace1316692e063258b24969b1ebc2a28547234904c6098848291e3240411788f0963f1ebc64790e896171a643d78e971f192b361ab8b1e954b33845f68bf517f1293623390408f8f33746688b0a896b01cc1984431871a0e2441b42a782ae4762119c15f102108b611682a7046507460e08fc080e30c840e8851d0a2e1444218878f001e2a9403844b3973602d2038c43100e2074428e85170f1e00cc0098a4d0d3e1ebc0e28dbd02920f8c05a84b3098e44047f24431886229340e885110a3a01c40e081c51f8236bc16e85cd01f238ac0fd8efe886329340e885110a3a01c434f81c50ad236f42538dfb0292052c0a683e31c220b743e3896b08620b5488e800f002e00643748de101ce46e425a80ef1ca510c634f8dbd029a144428b87af0b9647742184aa583820642526d09903a2147479044318d3e36f40a6814b029215a428b851d0f5e172c55284310f6e466c37490b283a3074479880710d3e07446de8149094e07140e090990eb644b45e384070a322934862821c949b3f046c347b7a37609443db91fa83a301c434f8dbd029605246fd84a70ad207140e081c7159a1374526875b225a2d343ad8eab1aea0dc4225821d03a22e0418c88c9112e22dc3fd88b900fe41825c0ca91151e3354532837b20cd293656684dd038229345a6c4ef1e7a0642526c56900e21a7c6de814b159a35d41b884dd029a071c5a68723002631a48dc8a4d172e22f41bd87fa969b01c434f84a7159a13746ba8dbd029237ec2b483f307ee2e046de814d16992e0626e87af090210bc68e4b4da2322ce63918013073d2b360e281c121322b347e0831b05ba437a566c1c500e2426458b81c10eb644b434f8dbd0292087456691d6962f22fc5c48910959b01c40e290991d561d6c34f8dbd02923fec253865522052b0685883a6957315dc8814a65900a08ec40a4a4199aa243a3f0cc5103d6320a2bfcb0903d62bd227cc0131fc908b61168232859b003c16a407180e207140e081c7059a145c15a8bc7038e07040e28071059a145c15a85110ad215ac3d7857f1f82290455c82870b9a470427c822323361f82520c1c100e2071c0e282cd0a2e0ad484c42cd8f5e433c7a78a4109ba35d43c785251c66004427582cd18d21d6c1118d4f02ae453419742cd9c6614944ec8d13238a419c0ab82cd14c929065e38d1301f644b43ad8a4113b12ae6708896b081226d646290a1122d15fe16e852b00c20564218452b9d462482218c5110a2e15a42b587af162e01840ac84c70a2215ac3d785cb00c23a34218919b029e436a218c5cb223e3a342188e04816b15fc5ea89b480e314740e281c1038e2b045c087dd0eb644b45df90850ff601c41c88d6108c222fa038c1c7038a14743fd8167038215ac2b485130f5e14643ad91c10a56121418382d908963cc41c88b39159a34ec5d98cc91816126c5a680a3054200ec55c87510d7244a403880b50d692efe5608b81038214740e2875b225a38d428c8bbe970331a45c0851d173920c64189145106d2e06560851903822e045dfc723001e39d418c4bb586b22e2a5cbcb0f19c633b45f7802b17152e0628e81c11b2603ec5264b6191da102c4744b1784a21edc85883f096270e145174ac18a3a07140e081c706363f0484c87dd0eb644b45609085178d2b0618c906707221012554c2011c052a8e1a28ce89543247490488ca92972ad48f6409182de024227cc4f912952a3e45f88c1080223224e7c69f1ced271e0198db8937f271c4e78229137d29fe3508dce94ef454c87442899c860a242a7443d887a057252ec371013639d2526d067148f452c8414a41a106419c51fc3491bd50c6618c8c68940f1374714494b9ada0b3c68484f50445223e2aa888e925320bc1c889da91fb172c16a48f3951e31a244ccb0105da3222447c09d03751fbe0078ac08fdb467410f47e981f236ba3f2c19718751f8e49387d58a0a24a23cacfc1063d1e2626d85208cf319e41e247439f820c6a2d1c033216916761ff893c8963168c258859c8c8f2ffc721422d919208b445a46038cc2413a2bfc8f311be08bc46d44e181ea0f8a226cc251ce90fb673a801917a10f166cc8c5300c10cce2fe85f106650ec647088bb045623d21b7c8bb125208e44704333897e15dc3ea40fba25a06347e0818f01f6434a18cd18b16010aee06381e2854f08e447e41d98c3a0daa09ad05b0522297455440e981d229b2016c02d050e09140ff802d050e092c55791371e1a3f0a022c3c5008a))) (q (q (ReplayFast.packedGroup 6 0x1f0c1b882b1044e278c5d48a129c6744e477580f89c5b195490c4e258626019403190a71c4709cc138922883ab07542e849e9838e354c1bc8a4113d135463378669156a3542108c66904220a12688c69d048234422b8c5711ee52cf61cc8b3c9bef38248a9920e9bd721cc1c88a6c977f2efc3914da7910a18cc11d8830899b030c0be84cd0266369a6f4c4dd060e0ae26f1c60d1e5937860de802c999f173490c4b83970612bc6674dcd8ad2025a6dcc7a50e7d309661287849b6735b47e08eac9b57004c15b49bf839e02a2115c22b137d365e0e08e74859b0ad415b84b90599363e53c83729b0f13746ce4d839a7e057263cd1910cad314e8a185e30bc23302441c1fd0271032e44180ca8767314c1e683b298a731e41db8bda979b2f346294d7f838e01aa629c415058a430c62983708fcf14fc1bc87e6979b0b143358675082a2f32674cce9064135f6802821f0afa09426bdc1f9043d35ce7868f7e9adf0a540164ab981de2ae2259c4b31d55278e0e389e31f69358e8de90009abf070c0164ba99c3e23a2546cba91ce51de66e687791cc125968498a8c8c871a1432142f385e625926aec4771de9355e0a384469aa308540c74d4b85d235445824aeb8a6e256a1f8d07507e230c24cfcfc115d5016e02d87671ed9116e22d9045133d350e88b873e96ab0b4c20a82d685cf13c481942e585ce0bfc17242e79a960b9c5aa4b41968235bc1768d429aa30bac6454d49883e40b42124d3f87d2468269dd19b140534e64d68ebc97e7197c2f3434b86962fca598ccb30aba32d256dc61522b616da1f8c34507e128f637e8fe303363ec41e84a0b96622b6a504d073166d17b671685ec88fb11f4913422b941608d41158a3c93330b4450482ce932f0d146a8496992d2258c4cc8505132d34d61d582029a4740a466144d789ae37a268ec4df057131ae03a832e95632ac46354b238972395251bc1b52359286650c8e1f146d124624883f88d8b1b1406d4a7b932e0e3c4ca4a2b85de3c5c16e49db838e28aa44cc9db113229ea21bc43723dd29e63bf81bb111e3ffa515cded1515134e2698cbf09aa3302269c4d309a2330a1c1c38314551fd63fa9096913314242828a788c73277429b89e085d3226418082e915f5156e2ad86388e8739ec3a144f589ea0b5a21fc56b2335073e0e7843f122d025614391d1065a085404a443b88760cb258cd07320ea0d646184adb96462c641a28ada81bf37fc06f4a9d82ca202a21fc16710090a16142843e952f2a7422d8a969a372acc2214b13909239044294a27944e2c4c42740e5825e03924fbc07f113525b67c5889e8fb72e1433787da85e725b417989f68dbf11cc36f4d0b86f60e445144d098a9641c2679c26d225d33be55a81949507169c3e843b387662f8251cd1c71e4a112243fc87f110e0dec541487f86ee0e4443f434382ce0d0a4f6c9ed145e11b451c49ed88c227b2674ce2f063533861db88be995706646504bed8d36106c30b419d98ca2bfc0ce8ca095632fb45814aa788363bfa163c2c72299262e05a83469313262c227898888a32ac42284a99889e119c54c445588c211542368aa688230edc20845539956358a16dc2db1f5901161fd8044890f154c2434bab869a2eaa5fcc23f23e1174e3338bf88597174c1654689892a1a225e7c69b179d025604a81ba86cb09f41b2451f8afa147a36dc15f0db50b0615082c097f319c48f4445188a228ba205cee708162fe266ec1d5233a088c265910e85930b2404b4cd59b2e3be2370caf10dc133460088daa999b39044744cc99b86107a663c391207d054e2aa809d02a52d865b088e48ba3130c2e880f8968b2d1411044918cd2124265ed17515e132e66778cab19e52b0e2348ac2995717842f18d6e986b00cc19042319e6e01fc1184bc980fe25e25decb5f17920f0c5de43f1806230d2165c2cb07e132a620d915695270e4c1bd8a9298e7379c72181ba8a9b153465783b717d52c860d98224821b043403b4a2598e62c84512409b9a323f0404d437f91120dfc43f48779f2e21da60fcbdf19360f0c65245cf983e35fc1e18d7281ef173c07b4c8f818a437221ec5cb1fe90f9e1f483e7087931f6108825b0cf91f263e4838f0722225204bc09706e1239e47388ec98e731cc42a8397146d31ce1cc839510a50a1614281dc84bb09e4142825c98a7052c6de4c0f8d2e395a14bc2970d4909760ae825d0cf92bae39f8ef685f32fec60782f915d531462a8888906f62a1238fc4011019102e205871e92db25b44b248779b1e0e4c1c78876963746d41254aab849a106c8fa4a6b894647da4d3ca6b14e126868b189a71341026e1b6836b013641c204fcc250426027a448d1990e3d0bde51980eb064a030c11242f59f820892177cd3505de0bdc17a830116350bde1778d1b05ee2cf2441c20f0422054e12f815302b9220641789dd0736276a41cc397072a20e238fc71f11020de444147c991220e4c55546898d121a0c3468aac812f025c3e44c2f818e42e25fec1c3049926ce2a0853f13652c86425839b14450bee62d8c2f03362bd2177c2fd05de0bec5904afd944a0e4c4254a3380222ff2516cafd014a2dc2473c40111cd097e0ae825f0575268e4d1898710463c6c4ce43bf8c4e45c21dcc3bf077232a464149a988da11bc22a89a8877f32f41df8c7c88a3) (ReplayFast.packedGroup 6 0x1d9e0da8e748ebf1d7c542839914c51d7e1c3838114dd1b1691084ac8d87018c826467b94ae14dc52a4677911614dc444466d98a6453c63442838d9e225c0acc0d7116505360ac814d056e2aba0acc28302b24732141caaf00623d1a0accaaf1e420536557867b0cda053418383091bb5053633d8aaf0cda0a0c0a683111bb50536141814d02b219dc55b83f7063e38d47a34283955e0c548e68063050505363368aaf029a36f4188867b0ada0c4c7a346bb8ebe25b2226cf350899177627787e889af010c7b380631c4d036e26b831109a5002e34c8e76801300e400585dd0011002e180805c80131d9c46740078016016400380090d8a0202005c6bd0d761b4c361800b01b5233e0cd8c068bbf109c24045a1879e00a42d040c7816e031a160c52d05810ef62ef8d7907aa0ef46bb406780c6019a17cc5731cf90bb6417837b13ad016e176803b00b50bc617c82f118050bfe4af898112fd0bc617c82ff05e1230e10990568e072f7c0148afe828737743818142836315040d846598cb22fca460ce211da5213669987230022004c7d145a1816e15cc2d04673819e08342c38ed88b7316e41a88bac8b73265c5db42c99a4a16e204ec09d1b1d056e0ad8d3a8037006c16445d388c22a6212fc67304bd104617584108a3f1a5c42642118cea0842056c047015908ce0b18232887701d421d42878ce6174a0bec17d19b9027e143809e826b361409a433389b60cca1f6c3ed1b5d0bde26d851e8043008417b42c9801e0b2212fc58504bd19e620c8678909b189c81d483982820cea1beca23143a0df41c28f048f071d9c02e476d8d0e1a04540475f82be058440242e585ca2d02366c6cd0ebe3504832475f9de2321a3a6cc970e9a2fac1de8cae8e9b0eec1ea8be085e32bbc1788ae88e1b090c0e446ff82ce3a3c4df46e3907222022efcd790b9d14be0e2802c87432d8c1d08c2a887f10fc29745d583ce09322b1c41700c113362a484fe83b702940ed4489909a0e041cb8a28885305440a5813880931dfc447804914f10ece5fc913487530ea450d827712e90ea6139827104d62642153c0df0755000e0018e471e210a7e1d991548443221c72f8864841f44e472241d39866317a072c0c101c9045e3ee838f1aa504360fc84cc8197032c1079151053d018e6af806281973a9c065410b9b6a31b2063c57302f2060c25b86ff1575018e03180b198de452c63240af818607e48988ed480cb1c74032407782f6031c10b91510045019667a8aa31715018e0e183a9038e04346a98063123602bc08b817f0f5e3aac3ad8227037e07544678e7909720b1c5208e1d1bba1db41bc8d2880c70ea40328063015e02c4086811702fe1ebc3ad8f430476074c456810b02ba0c9403b83230442253c19489e914821be40df88d68443109c08b8221037e4802110c0af00c6045c83790ef06e1074e1d4823b021a019403180af0162089c7a1875b038e354c75587af022e177c386894909121a3c13e8e690e321c44387822100460c940e9848f0b7619a42ea894f1cf21884371853f126a3b9468c830d064636f43a687dc8443071c0868d5300ca018c05780b1022e177c73487170ee61c643878711075208ec1138f430eb63aac3d7870d12921a3c110894f022a071c6a9868f047601dc194917d148227a43ee853f0ac6332c57542218e16122413e875b0c42372c0e58221054e0c8c2148b1684431d6c7a1822702ba088403a85bb01361b8c29f8a408e1b175c6e180fd03a6072c0ae87830202042c4a7870d11590ea60328063015e02c408685df0f5e3aac0e38d530eb63d0c11388b9075223042eb8dc301fa074c0e5815d0f06040408588c3112e1c363108e690e1a094a1d4c1bf021a23242de8489038e354c34388b9015e045c0bf87af1d561d6c11381d5116239e425c82c7117a0ea470e82771bba225c3888e688bbf1d7c2ef88b68ebf04ec2efc2651d55045e0868eab04ca177c08b813b921608ec48041178bbe089c086875b022e35b40e38d531ae609f409d86870a0a08ec8b58ad11226187c2de89c9162e2a442c9875e939308ec29f85411482223c467413b822e04344ad81bf038e04346a9813b13fe150475589e3208e11cc4e449e3844e1d6c6b68a5b0912071c6a986811d561e443858e510b76087c0e58ef9139309c44c7413b8c3e071c0868d530d02177c113875b1ada47f44a48541091227243c8879d0e16394438d85bb0526087c09d8e9093a311cc82349c9821a3aac4e48271115a11c458b49c9838e04348238d528bbf04344648227021a1d6c75581171ada071c6a989e313a2275424485bd037e099445889c90a8214dc30f86871ca21db43c8855f0bbe18fa4f1c1c7021a354c34382270eb6045c6b688c1091216f41d4c8cb1d56071c6a981bf04ca22c445b85411ca21c447348271112d045e08682731d5504363d7811704e2043408b827300ca018c8538482821b489c032810d044e35cc08b91670e45045e113810d0162019403180af016a3f3401183a901d61f341138d7322a6489c30a84df1c1202d48d78279022e2e221d4c2271ae604347049153016a019403180b1015e3f348d781bf0b9a18548538e3304ce120a086c0b100ca018c85380af1ae60fec186831308323894913844b044e02d47e6802301d617340df8e2d0906099c08683a91c66)) (q (ReplayFast.packedGroup 6 0x2a9c0de820309de012c0c980fd0ece36ec44a83bd16b223944748e811956112c1e483111549273e26e91248ecf136c0258dbb09de05ec72c87670bfa24d403248959e6236ec84c43bd89de012c0c982171cea079c6dd81b5077a07b40f38dbb02ae05244eb806d006604dc1a343bd89de05ec19983bc90f304bc099815c8cbb01fc0b280890cba21e241ec07f14cd1c9e3458685155919de4ff883d13fa28044b989fb0d0e01fc77445638ae602dc4f344ffa1ae22ca175c1c71111017601e82eb159201721f4c3cf0e4d0dfe1a88b7a85cb44dc791813105b2440415b82d1056a0b9400984bb097a2cb470983ad07d20dfc2b190a50a9206a427f45639f2e158c28f88950cee164c1c6838b112519de1c68676912b0e3444a437f8026384c1f483ad00220b644a7832f0ac6147c4e7837f14d2164c5498895871622524e7c013075a42944e7901f0886129424244439aae3a6a220c441088529ae33584ac8c9f193c75549978cfa096c4cb43e5906245dc80d4369a29a346a166d073111a2ac2098c2cd02620c140128cac859b0c141f282cc82630c1458680251a560ad425c82b7001e0b541f283eb1f7a00445d883451a9a0da41b38b2b14d6194c0984b2b9ab60d645d847cd82d61f32494c43112512c3618282b5056e009425c800f05aa0f941a88b748e6b39b4499837b102518d65868c9a886718d459582d1056e0ad46998433002612f439a4bf791d614dc4774bf3919614dc4634bef96ba2fec1ab8c108c330bac30c4b5997de2d641a88bf68b63252c2d84b478032078a49ac5f114f22fca27ccaf7168e2b9a0cdc19b11410f0e6ac8d670786302a1f6c27107da13860e28eaa87db15a42b587af044e144428b84f91d2e09c40e08ccd07da15a43d78e970ad6278c2708934999b089c0e281c101f202d227cc51d0a2e089c2e685c70be2071405a8f7f0f1e168c27c464f999e02d2324c6490c9e19f2657c7ad0c0d32ae66688de87ab26e472089c087930f241ea8d00992f0664620419b81ae2382004c19b001131f603f889e98d3233447488eb0ef2237a629ca810781199638d8664987f447c2bd8e8c82b3225c0ac88be87db063c1f691c0974f17345a54ae3929616ca56ecadd174e0bac5714155852a07d40aa4c3b81f62bc2619cbe307ae32da244c67d0c562a12142c2851582265a1bec48906f930be61781088b6b15f40fd85b4985f07ec2be826903c6004c6d44237915a227c11b889a9857136c4ba8522956b2ad40c84c2587f630ea60bc3fb211210324e4c21909ee064c00c89c8898b1ebc2624c159b52004c78544cb8356007c2654c078022343255ecabd2021300e55e900297f32af47284a71957a3b3a35acabd0d69199655e866492971944325867c837306e44a54995946e092a443cdeb07120e344434993932629f44ca847114d9264e7e4899314e12fce26d857704a104e623b811102da04e2242c43309092fae20b869b0fd52f8605a912b1d552f466f78dfb0d3e07225dfc26d03912ede1508f088807100c49c4b15838e24640e3822f11f52c3e6c881b511312b6658a8b0f06a22b621dec3bd0b65077e0ee8f3f03bd2c9e7bd83a692ff429467f463596560b4478e82b685a32cac0128b26859f0b44167897f021e18d2168c04d05a1230e46181d2975b11b48174ba99e2e0dc25cfc3111efd2e261918e6a970308d447248cf8cfa189c537475f8d0239fa2e7cd390ad20ef669c8695119d0eee1dd83bd182e0e821bfc2d90ebe0dfa1ddc3bd0b9e0e841dd8c1496c7083471c4b39967231925a0cd6f168244dc0e9c1d318fd2d066b788c2967332ac61b48c3a102230c1ab8cbf033230fa461cb7b03322d920a6c14d11852c960a68fdc899b05342664077829a01da21fc14d087d032e0a680ca961705345df4aef829a37da575c14d18492ae60a68ab895d3053459c49c7829a271a568c14d1a7d28de0a68a369583053463e4abb829a47b20a9c14d02a50f9e0a683e694d705345354131829a04c255bc14d185d2abe0a68bd08f6f05343db4aa3829a2e0254cc14d1581252e0a6894a8667053419942bb829a0aea542c14d243d2a060a691a094f305348cd4a6f829a4742531c14d241d29760a691d294b7053483d4653829a194a514c14d235528760a68b9e943705348ca4a13829a343a4fcc14d20ad01360a6804c93eb053476347b9829a1ee2264c14d099127a60a68b2493c7053485f439f829a0e7a4efc14d1b6d275e0a68ec08c0f053430349c9829a42e24dfc14d20bd265e0a68f8c930305348584577829a15da4bfc14d13f1124e0a68492891f05342474975829a3e724b6c14d1c0913fe0a684fe92d305347534945829a3b8a44cc14d1be512fe0a684be81df0534077467d829a19f20aec14d02b910de913843716d91b8e0da90628b3b14ac2ce89448d1305348d145db8736414a2adca6306f621ca242c14d1b0511ae235826d12d911ae4ba86e312da277c4ee89e111321a24242896908d63a7c3a887530ed6098c4e5827d0c3e3c0c32085db0ab525d60e1896d913227344ec90df0fea3a92440ce13029a403c85846e391021b8c41b839913e9257e7e0907121e9253e79c8a8a92930a741264935829a15a458543cd829a481a1e5c3cb079a0e82489c5491dca2972467c14d23cd222626e84ed060e148a3f4c4dd0e45) (ReplayFast.packedGroup 6 0x2a0a02ec7d91b3606f426d85f10356007c28a8c0d037e223c103805d0376153c2658a830af609e42598ccd128a3b8484c405d89b632ac44787d90be206ac00f8515037e17f40a58099036e03bc49a83330c5608041388c3f0356007c28a84db01de18ac2f88c0d19560b5c8568ccd01c61da4448847f00ba1f9459d47d98bfa366c65584db0b1635cc8098d9d0a4630ac77e81bf0c3606f432581bb111e052c0ab91bb0b6e09c435d80e310e2419c3ec82f3119612744624c3f987e0c1c5b64ccd9b3632ac27e8b59171e086c1db8b8d19da0d4467d4cc58ad24002606c5a5099612fa02ec9a1112234f46ad8c0d198a2cec02e8d608f9f1f3c82e44918922107a37fc151029634bc222438581120e1437f4cab973e323a206cf811f8d03a66558ccd1cea006400b800f1b5e3f04113826f04e609a426e84bd02f609dc12687a30d26145c306851b0392335c9028cd51efa3bcc2258c53081a03a266accab199a13746a88653244d333666681b51956085432984dd244d33361398cab04de0912655ccab09ba4262655c26f04e612f425d817b1956314c13782731c5532ae3e88eaa992f17346d74c8fa2023dfa3d6c7af0f5a03ba629c2d918733c847bf4c2983fa093260dc4a5053930661fd8f82982311a46cf4c0b883a2e3a560c06d236e2d6253dc07f14f50b2656082c883ef07dc55741db98722c0465981db196d05e60bc8c5497e30f2c68b460b993a2bfc5ef8ca51942002461b42978c160a5a494c90d151a240a141c9f105060e8214ec29d02e51fd649481c70fe91d9e31b876697af01b48af8b5897970c9c2404bb58d3e106c28e8b1f0ada08fc8f14bb1924222fc02b880a8e0f063402387068f171a743c54bab8d3a3e625d2c1ab22592e0e44f8bf1112d27d60a8814b13e92d46415839113812cd61268b8e8f4f09cc2404189801e005c0c487a6965b135c59c4b2b9f82244a592c7af0bf23a5a587cf0b1a692c3657383d716112b960ce8d9d20cd116e822845a95c3364c5c74add9d564262568c0c31dc12b3623987ce8f63328c5b98359193d125e1068e39161d07b67d98c6483d307b424b81e88f171ea430b475f82be01fc3af44d989b22342148c23b0a0a1ec414886630f152b265648277159912ae20d84aa959b232c23688be9593225c23788be95271c6c7344839a202147a341c68310723b6a09fc5bd027d29ee2398eb894ab1d6c1258b8e93f727ec7554a2b95ca28aa51cc1b31f8128ae5708acd16a1272600e8c8e90eb1ba467447f7997223223f9c66913911fc63438c28829b053c0a642c789720b1a393c68f0e4d17be26f85ee8037006400d413d805204f204acbaf01290d0e8838a3885170e441a14135851604d2259c22709651f363498c788d130fec6a543e795ba2e92194c2d914550b1e26182c683a70f9c3444199865206641eb81d2892f07ac0f78bd6865331c464b8cc083332d645f3819917a507a61d08b8303d207b2085c10b18dd013652a81c710ea12544a78a7b022209dc24b90f5231e0ca402687f70fe611b43f8404d82d601342258b251592004c05f87cc892f1254225849710ea295453d811102d645b43388fa115260e8c20e8964959305ac26490f8952705ac4a78093164a112c8b68ad1212529ee52a81c7092a11a453ac38914f5295624a8461110d21d61c48391071e113c43a81c714e927760a48157057526e614a89b196d62a4c5bf476d93ba18e441789630eda37544d849af8a6e11b44d4d20b20fd269660d855d183126462338e0e91c3231c464850311751f8e83c87e289ff13fc470445b9352116c4d241d783ae3f824c7c4c114f211224b8c94f21ea21da3afc5370ebd217e0d58e788cef06ac73a442b83de2fa20d8c6bb085619dc36f87190e221b746ee812b024e38fc03f8141107606c442f46df8526399c3934677915622bc34282930e261c5c3b58773208e25c482389f3103d10ae35d86770dbe2644410898f131a021c1c9867f08551b7e48e86df10d6295452f8a4500fe19fc2c98ed08dbf1b7c294885a8ca3192c3288a1d146e2ad23bcc9b90ef226ba552c69b232523c647888b6952707ac5b44a69882e44f2533c4171df5172628991ea89f7172428884fa94033e843f790fe93ff2b5c1a88b06939f12e426185c915b5152e2a585470a9247fc810443d80c637b2206c40d087a14aa45ac38f1ad51c2673a90710ad90b4e169841905ad18c66898423171d0ce65d5833917950cf6180833c8323130c25e81910c611b7e34085370dbd073645988cb116a225c45b8473039a335482347079f82422c1b846fb8062465a360c03100cd1afe0218066847b2ed467a420783f615f461785b680130c040044005832e1784103823d0e0e1c2437d86bf000a1b02034c60d139d019e033806893f70f8c05a49e780da2d64496c19b124122560368f8916b11d9e2d98ff107410f2634d8aee877b00643c240f5809603d43c2421b901624fc4888da5125903d610b80f501fa086c1e48767112a0ef46dd8a07135a2cd410188e48793012c6cb421b8096365c1de83c911ca012c3c28dbb0ece279c5f5821b01ea1d9c44a8dbb1dfa361c59a49e784361d9c44a81570292279c07e841d1b0e314c25e8d9c93cf012c3c243c98ece22540258dbb0406085c3c2421b8ece22540258dbb09de39d40c9821b042e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4464e88df079e2e02040c00318ee089c5ef808109fa007c06c8c9b01e20a54091813d038206fc4448ee521460a9c6ec413d852a34da091c295003e32941e78d37193903c60408bdf0e06079c651801f194a135457f81f518aa439c05b80f10bb2183464e878d079e3c62078c1f518aa02dc0bc8b7319462bfc0d58d75190e0a8401d813c81b3020400f8ca515fe328c5ef870303560a8c05c80d901e235d4643803b024607d40bc8b73027b0afc623412395fe007c652873b01e3328c26a85d902790366040801f194a2f7c0f38dd901b2070461b8de31112327464382e307d1036614a849681032bfc38181ab209606d406c8c4702ee328c5ef8b731f4a01bc379873d0d8e03c464d82a301721acc01b805300760204643811f01ae048c6f28c551bb219442ef8f5681e3079c60e8dd9182a45842f785cb129503668258c4702ee328c5ef870303562dcc7d2806f0de603c464d80d9016e19cc62a40d98daa2dcc06c83450246213464840f18daa2bfc15180b90d6600ec0008c87076e01a60988c9c800731dc0018f0d06ee35bc59c400398ee000c5ef870315fe311c034819d0306319400f84dd1cea36bc0f78ca3001e006407884d5030236c407d8c9d0bc204f45878c9a80d33f04643803b054205dc0bf80c719462dcc62a806f016e1abc35582bf0da61ab40eb8ca1003e01a46ec8ca50f1a32720ebc3dd068a1be20c1c19d003e3292078cfc102fe03c40ce85dd0406137473a8daf0cea1f4c0078019012e0c8c46686f911c5060610c84dd09fa06047148d9d154e0c446888c68830315a42b58996818f0a540fa88a6800731dc1e6801303062bfc5ef90671946412c26e801f0e06311c6528b73186e14b403784d5000635d41e28c870ad215ac15084e7018e31540fa82848007419c651904b003e329426a8b73188e01bc2968bdf052a1c0c07885d90c1a32740c0800304d2477c5fb4181994a13540c08c36830731dc5ef83cd0026419c651904b09ba007c07881e71bb22dcc6528211050e25b461b8de311120f1464e8c8705c6060c1f487a51935060e304829509ba477c12d825911123dc41a2889912ea075c90a8dd7192106060fa8c5521ce0f1c05b81810f66060a001c13d19360f3c3d28c55072a3c4c00143cd98ee1fa482543c797be1e4c65243c5852a3dc4290904d049613ac8da439597be168462a437780621afa033c02f00cd0afe0378ecd1f4908f63ee839521bd00a60328ad90052338c5c5823d19e2393c42683c480530f2c42680291c9e2d62014c029078e2e345c3841107be00ec1bb839113de0afa1e5c3cb06a20d3c68143cb97260d345c843c786a2339c0158cfa878b2d640158cec8557129c254866905550ebe1e58bdb079e320a1b9c10314f50d2e64a8cbb068a2de20eecf1f22920772199d18718dd0c56558834f05e50bde7a58c750ec60dec89d42f397ea2daa161cb8f16b20edc1e78cfc8507239490688be8453345c5f88d1f079e2fea0f5cf231b79073629b89530722204a0c4c06d0505043e62b81eb196d03e644d889f0452227204cc71f102901f6494892a803f01f400f91c70132007c3c440ef802e004403340ed894e12a43349034813315ac2b48577003e136c2d7807d803e09cc2e7401f803e1474647405d9a4e167200fcd9b003e026413681c300ba36bc2f885fd1956136c137826304d644e42db83cd00da1b3c291857b227e401c03e8b8f17ae2d641a58f75076e0c545b59067014a2c4203ec4db0b6e15ec655806d1ae60474241807d0fca07344634099803e17f426d81c901de026413b827102d610f41e6409981de01746cd8099060e03b41398655131503b600f81c91ae603bc04c904d060e402c02e85f11b3632ac2c59099204e02d4550896b136a0994348846311e2187c07c864117721e6c3ac8e950585026600f81c901de402c813805d0be232ac2c5809904e6099407688f11542187c07c86c307ed03b604c85a701de17c42fe8d9b0f5e1f4453c8064813303b429c801f039203bc805902700ba366c26d84fd016a02642d28ac1112a324c3d792151d290266076867101de007c0e485fd09b609e410383cd01320982076c01f039203bc87a85f11296402c02e80ec81f32a844b589b50d22118c320849d0f3a44347df40ed9ae636bc6cd84fd1d2a419c07640ef803e072426d90130a4613b487a8cab212a17c44a58d7300ba366c27e913904e22a2c57280eda04e231c4d982f31cb626d464989d28133051c21e405d9b3617c400f805d0a2a136c10380f880fb2d0c576405d9b36136c6ce8b9b03f6366c26d8d9d0a462e6c2fe8c2b05ee18a489c401f8be2366c26d805d00fa007c6ce910f044501f626581b51765007e02e851500fa32ac6cd85f1031235cc00f8099043e370c05681b510e9026626d8206803f136c1038d9b0bfa017426d85f10356007c28a8c0d031201f4655830706e606fc10f912b036a298c0a483330c56038c138876908fe224464f407d8356007c2f885fd1b36136c49a8a79036a35f202ec1ab003e136c3ec81bf00ba18b407781b7099606d42aa80990af634c4087806d037a02d4666405d9ae6136c0d5801f0fb214540df85fd00ba02b40da80ef0aee24d431586e90f0a006428a8cab078a0ebc00784db01da33344b58d4f00fa0edc5ba83c7195902660d5801f0a9e) (q (ReplayFast.packedGroup 6 0x22d2247c3cb19e1121634c856e88d707d45b1406b80c601aa228cc970bb9110634c87291c1207045d3443d94920e444304413846a3aa2208c5930b7a10047a940c9819229cc536845714f9100e00f8bce87f30c1477243eb871e23121f4c06300be0f5e618835120e90f5686c8424879b0fac27a43c797de0f5c5d143c180c643bc8f24317a1be2a94708406380c63dfa03ec07d1141018e0318ec2861f10d44f440c98192269a186c7e311c106660cc8d7f04e202bc0e381c504ee08f47b585b31c2e3aac0e08b8f1b262d848968cf903d108f628e8a76833335fc13880af038e1ebc1fd8313062e0c3435881c504ee070470b90e3047a15240a2837122ee025c7558151029600bc264844b0b6618bc8938dc50e0e07a41ea8199242508f66bf80af038e00ac41881c5062e0c4c138823d21d22b7211ec6e3168101762ce805d080614aa0ebc94f005502e60158dcf129d02be0578ec3015e3c3434f856d0dc61ac418983410292088c1e681c5038e438c3ad856f00c902be01581c50d3e071c6bf80af01720c5c20d856d0dc62d0487188bd0ade0dec5328cd281731bb434f8dfb1afe02bc0e390e321322db41968079204215bc88c842f1572147470c83c1162d02be34f8dcf173e0c3c1a0814b1ba101a64ec823d171d00ae3d8802b03ae2f7a015c3c7194601a45b9835718ee3c8c57f922b193a213464d802b1f52321a034cca109fa0f1c05786cd243601a463b40afa43600145ef800318ee2dcc1e38aff004e070405785590f6248ac1fc884d0ec6326c15180b9188e44a401d803907d10fe67a5850d07d3321c7e08c3680d32bfc180806887bf13f411385e30e5223221eec4df0b690f1e6b9852f078d0f3634c91ca878f2dcc66c800318ee1ac489b872911923cac65c43c58d3209321dac82d1cbe20da1d9c61f1ec508de03f8236875f000c46441198882046479284171e150e5610181e913750cfe03f897685d317d430084df0c9215dc56a913904a10b8e7728706857b0edc1da83a0851f1534147427b857a0b8c13d8bde85c70d245f483d719850af66408f8f18ed0a9e1d78c3318f50a1e0cc9099050e35cc5868af8850f065c7d342859ada0eac76b8e1280bf4874651828500be2dcc1a28c91109a009464d4285993e0ab40018ac884ff018c059908d14060cb46658f5080bf3dfc03181d70e06328c5b98aff17be017c35c834506b2324464f884d19360a8c05c827f190e00ec8948c4684ff2f7c15680030262338464e405f80c62bfc156800305b2028402f41d79efe0ab400241b19ada07d439f404d809a387a0cac02d2119064e26184ef1cdd061e3e68d6d01d236720c1c06d16b2060680c893c81ef120c07b417b92ae414c48e417991d23a9446f413d81d611aa086cf3b198502f654a80bd12ad03de08e907281db12141d640eb8a06141c46440e79fde173400f8efe818336ac44040bf8b720cfa040c2e90d1232ca025c6e71c19001663b8003000a012c68e80bf0102168c07640bf857212e40408033015a030482c87ef00da405c05f40c1806604cc13889d6817f0ecc0c9408183fa01b415c8ee1097202b44a2404b810231dc0028003009603ac07b81f9060a00cc138826b04ca09cc81887ef01ce405c05f80c1021a04f40198723156612e425d8ee506622d140ca413d8066039c06080bf202e0c140bf80d108960af424184bb0836128c252832f0ade3b9424981b0821b00cc07380bf202e1fbc818817b021a05ec3918483090212e4252848f0fb606cc0ca410d993e294c22d40f781d6392c18280f70219048e1d4807f109104360198ad10f7a01b47708a33157e392409980bf128a043420f848d08f212b43348b851b2a27c467b410d9dda0fe4334866f036633ba07bcad11c96106c0198e490f7a05ec8c88a01217a07b42288c9e809731dc001800500963272027c043009e0c7a075c04b1c9a3272025c04b0bb20fec01980eb04022aa42d98eb11e2a43ac07b8d9281d703ac02585d907f632e426e8e29038203ec54740f189ba1492025c04b01d700cc0fe83fb02f62b2c07580f1128a28e41fd89c91ee9012e02588c881e304dc6a2404b9c960fec0198615237a308c27790b5060e19e4078804b008e21e43f740f194c61a6c7ba40ed8c2a1fda057c4d11945001663b80051c963292002c00501032b4c3d8400598ee00140fc8ad0800b31dc001800518ca328461b8c55030e0b6485440059c9a02040f381fd040207e464e8e4d1e1a32946f48aff18ca30dc62a82e30009020626e80811c9a392427e8033003e03b40e081bd111e231c6b180af0376368c0ab80c313f607b445c89bd1a0e2702076c01f1c9a3c3472484fd006603b40e381c3021a445446381ed0ef22702076ce4900da2efc1f68cf517160d6467840af81ca03b42538d4521d602bc3338df481b31aa430c4081810217e46d64081806600846d04003800631dc79880811ade02040fe8da10102412c109808120962b2c43c80ad0972393a040cf31165a0672001cc77010200c435f800280030f7c1db84130e8a1d1c35486d7000209fa001cc77000602047868de1167102060018c770102060c0ce801f17be036410181c118ca2bfc65184d5033a137483384ef15ca222450386790bb20eac31a40d9837a067483380d90382361a06ccbdf18ca067400f8fb50306) (ReplayFast.packedGroup 6 0x1f613480b304e6011c6d08655006e18342e68653038e13a418382d91c9201f45ab8b7700c6011c6d0820501422dfc56b8b6f0f2600ec5b48059018e1e9435c8b6501b22dd203ec35100bd00de32a80630166011c1398da10b9a3b4c0608ad307f6194c326844b037e1a4c0e1904d011a017c0e3813102b6089455a800f006e1c8c15b84cf0aae0b641af816f032a01f45f4419586d2017a0b7c08d038e24fc8ae8a1907422fa47f18bdd1536164427181770581056e02381c7018e056c1f488c682b709cc02380c715a6017c0ad836900c630c40ac8c2682b7018c023827315a6017c2ae8c3102b22fa2060c0630166011c1398da10b9a194c13481bf0e4a413404681c702b63f04048c2e7044a1e94855408f808e018c6cd8605125e0c7c049805d165102360318091211a02348768697038e023c79181310166402c7f5809301820b42047c08d21da011c047815b0c1a02ce023827317f9023e03180b3011e42340468c0f21da2d541e684f10ca5056e0318f93063a024a046c1c30119024e0e38092811b023472b86670cd205bc8bf804700c602cc82687251d9246d405684c11406111c22d834a8127024c493408d808e0c3c8058063032a092c0fa81d500be02cc16384a306f20a140ad80630166023484681c71e4608c20adc04700be0fa410a815b19320da62ae837e858f018c059808f209a0244846900b038e3bcc497866919d20b1c112430f83aa017c1c5809283ab075403181c7211a0c3c493805f06ea071c499430f80c602448468047038e402c0ca81fd03fe231c132893f061e10541b48f2304f50da6031805f06d205fc1eb4369838e0da41b88a61148a27f45278a5914be150c2de8abc86e3058436f4369838e1c446ee8d54861f011c8058063049607fc0fe904d0122071c77982a70cd246d4163ca070f2907560e388aa832b093402340938126011c0e1819500be0de448f4093924a0e3c02f407d871e0602034c05f038e0e0a023c1c700be070c034838b008e0e244a9406980d201f40498063209a1c940df82c7008e017c0e381d521f23a52163c04700be3aac05a8a0517c227ec88585cd0782045c04d895f21ea005c3358671242e2a1213fc8951c82060a049c09300fa09c40eac04700be120c1e5411780c643e2049c069022e09fc16380930a6a07541e0830e8127011c049430fa42a43d42d687c2858f011c502805e854b228c49b8a8d120909fe023805f140a024c29a81d50a360f0490a41d5837e0752049c05f038e26d41c78b15118d01f6034807d04e6024a08bc04700be071c08b40939d5609dc187806d0d26011c02f80b5140a0a0c2e6900504fe024c163809b14f20a94308830b06221ed43e88ee5217a174439582b0861f1a4c05a85cd0c26007c30b407d84e609dc023805f038e060c1c78ac080d3071c023892700be018c03490f91b1501a618781bf038e011c493807d0c6210940e38527008e017c0318c3b00d10d0e02e8c0a80fb01f41878063037e011c02f89e704e622ec4c98a47008e018c6d7831989062ac203ec30f00c6413403e827313cd03a66ce801f01d101f689581cb00fa40344f3430f80c6413486f8e111c5644ac80681cb04e209cc03e4231a266470a103ca411179011e1188063016602b4260908d0386011c02f81c7140601946a9837914820a12023c23102de018c34d81bf016641343928047015a27e42268fdf0972130410383d285170bc41d842318462071c463805f06f20a16031908d117908c60318af1046205bc34d81eb00c62bc411880630166402c0e3907714062db2118c1c700c62bc4118805f1e5a420c51f806315e2071c1188f2d0386071c0318af1135a007c3ad8b17050a0ac41dc90c523c109fe031904d044508c60318af1038e05bc071852705b23bcc33481c3063208c484680b3209a023c8da8ce91c5e1d6c26e8028846305bc0718063038606fc896875b2106452c02f41d9918e2714415895d0ebe26da0e6c40317d506165af83511841053e56f811986a22d3a088c0991015005626f8da9220232ac0088111002a120c240841b094616cc52e8f5b04d604640a7827f0ade07220a7c4df1f023d441a18065029e0f4c3ad41199a4206d4206875b00c90056088844b1b5200540088cab09be2b148808e4b055a04642ff84190836181460a847b06c206142db8e71227215dc22490210646121487c81d923061f240e6833283b323a45fb88eb0ffe1a3414541858be617fc26f910108323054088841b06c236a400a847b131e18140088cab0262169c58f818503b23a548474185865e1874187411984e216ca088c1191eba044208cd1010232061420d84970925061608c8da9002a004426f81311e4a3d448e3834b0662488c0a78491220242dc0c2813102a2051c256866b06e23a6c26f8ac50e4a053c08c9101216e3e047a8848d091e0f4c39a823116e5044625484df1c963e7c2148ac51fa636a400a8011195604c488084910be617fc20c8c1502222a1422a8ab107ca327a088c11122220da222ac4550ba62a5a248c4df1e4a3d4424844a982da09c436241199b52005400980110262440426f811d08b642dc08c8f251ea2471c19786ff24460dc40a38a6a8927124c45481c700560e443fc44979cba120c24b8cba893b0cdc1a28b72892f327c1a88b78892722bc45588a90a6e))) (q (q (ReplayFast.packedGroup 6 0x19c0d48a7f20a203146c981450185031601d806714fe00b418f8145035241440158d9303a201c65978b7703aa029408c406780ce05140e2824d04e6146401d8549003601c43769121068205240a590f7018a39648bc40c597961722038c07100ce05140e28e23049901c601d814500ce07141259089049a00ac6ba8dd1122645dc0a8814b02ae1d2c1a085c9064e364c13a8883134201c2033c1c50076019c3768519028a15240628d93182e444c16290c30eb626048bb85c9064e2ba41a340c58076019c37681450056030e0618b8e80cf00ec0a2802b1efe35d46e89177038a052c426834121f6030c570403b973e15240d486b10242019c0a2802b018a0c146e891770c5e2134214811d0075031653f81a90d6215240908145083e18bc1628d4922ee00b40cc9147244d030e3ee83910a6901c60d18bc280cf127406180710d421a7c33481450a92006c0338f7f0ad6031418f81d115e2087a062c305012e0314317421f828a41448428a55171e087c0fc8eaa893b00cc7bf40c380e21a840a28c2880e305142a4856d093a030c01780331b5a01c2061c1451b5a05142a4856d0036146472c81c5093a019c0388d751ba217740a581570186188c1a0821d1b262952339cb6d1b1a489a24ece4d1efd0d3e00a8655069e2de41a68b7c869f0d4400a8655069e32ea1dbc351093a0d3c65d884d195a36a40188b07014a392c5f48cb5076e123a24ed08f19320d4424e8b7085e332ac178466b934a3022187c1b5039108961c6838b0449076618789631376057c132826b04e6272c4e6837313c1001e00381d8887b001c21e43b5800e0ed2174c7af05d1199e00386e08817001c2054099800e02621c2c007070919463d792228c93001c4004123800e048a27fc00709fd190600389f48c6b1ebc3c546338f5e2eaa318c7af176918b60038c1a8c57001c7b8429d800e0a72314c00716a118960038f968c471ebc4e4461d800e1db22e4c7af0b9106463d781908c331ebc7cc42e5800e0b9210dc0070435185e3d78cae89131ebc244437d800e0df2304c00717a117fe0038bbe8bfb001c39a455b800e156a2f9c007176117c600386ba8bc7001c6d342ed800e0bb22f0c7af1a29088600382208bbf001c38645dd8f5e37322e9c007110d17460038a9c839f001c0e74233800e08ca2e7c007162516e60038a268b6f1ebc3f645b5800e21fa2d7c007198d16b60038a248b4f001c62845a3800e268a2d0c00710ed025e3d780968b3b001c57e43fd800e0ff204fc007013d10c600384308b231ebc3db457b800e285a2abc00717a911263d784488aa3001c41f454f800e20c2088c0070221153600385508a6b001c532452f8f5e4532295c0071c2d14963d78e3a8a47001c319450d800e28c2281c0071a0913d60038a2889e31ebc8d844ed800e457a273c0071e65136e3d7862a822b1ebc08a44d58f5e1ed2267c7af0f5113263d7877a897f1ebc31244b3800e40e2258c7af1fe912a63d7861c8947001c7c84497800e2212249c0071db912463d784be864b1ebc19241c9800e07220b9c00702e5123e003880a890b001c409444d800e20ea223c0070f5510ce003884e881b001c4234405800e215a201c00710910fae003884a87d3001c42943e5800e1ffa011c7af00450f4e0038834879f001c41643cd800e216a1e5c007100509463d782508783001c40c43b9800e21121d8c00710110de6003886286eb001c40b4371800e21ca1afc00710c10ca6003887c861f001c41742f5800e201a175c00710450b9e0038832859f001c44542c7800e2192160c00710b90a1600384048463001c4354225800e21520eac0070ff5071e003887a8387001c42041bf800e1ff20cac007103505be003881082d7001c406415b800e205208bc00710b103a6003882081b3001c40f40d3800e1fe2063c0071039030600388268167001c44940a1800e2012049c00710cd02460038868811f001c436408d800e2092034c0071051018e003886e80bf001c4284047901e001e034800702d6011c02f8063022e09c44ed808d17f901a6034900b000e017c0e381171d290236003847902d6011c031869b201642547f5917f0c1a399404982cf00fb10cc79782d080d3001c679804680431734010405986a22d5a003c08d000e120c0468007023a017c01dd23116f100de1f588c6800f018c826808d008e06fc05982731b42001c01b80590076018c059904d037e016485e8f7d1d8a017c0e387b505d625c202cc5cd185e0bd4047403b806e001c03180b3008e09cc6d085cd209a3b14046805f038e3df485e8ed30c4e01b401d83050c4645c487a806900b2031c4d08a0880b3017c0e38fe31a4615743a6893e8077011c0038f7d016609cc04680371b421734769805f038e04c44b84037800e2e8402f400780c602cc02382731b42173482685d904d206fc31b8725011a071c32a8653006e1834060807d000e024406c40078182071c72484e9060e0b645be8be900c602846618b07189632d4646817700de0f3c150803b000e016435c86bd0d4e1d8406984b08183011c0318ad31b1101f61398037008e368403e80c101b3018c13481bf008e02cc3068cd70b9a41340e38efd012603a41948b4704490306031826904e6011c6d081bf016600dc30685cd0ca61c94826808d038e02463a180910635) (ReplayFast.packedGroup 6 0x12e42ff899704de004c7e2878f1f26083c108c36f05c1071e77e84ef1f9602b40ae41a5838a06f40d284510a4d06960d1806b04de09b413581530efe07140e38f93124e0694199863905e6084429b899a842301fc29b8328834b0694105c33f07d5071e13781bd04d6071435181a31d7644040f4917309fe270c5fb8b52834b2e5417989ba82a705c4351826b1b8603f42eb81a504b616143e281531b6506966e180fd0bae19f40dc8f9b04b23ab20d1c26d04d601b20cac11d0631061e08e84831ad1060e33f85050306198c33086d10bcd060e33f85650ee21dbc3c3876b034506060228614817f0cf405f4179872616640e340b3844a0e2c1c685990165051620d83e0825742f426a9210825311a403f841f0675048e6428fd10cc617b2082c37b005500265bd8b7f16ae2b5c0048b6481c309cc08280e105b209dc022806d02463b0c79082b71da6003c00988fd04220f9c86a89f6824709dc0368045071a2dcc114812180fe2292082c12101c209dc02281050a3e01b41c681231f12227c03f8b5c824717c41c68227051a1c5437581231156069444b41238f9e11bc22e893a820b048416c81050b42048a090c0e10c1a17ec16c8121025604a42af86528257011434981a90a3e29bc5b6412181c2183416c80450242105c28f8131164e3b0c168412181c20fec11382d9024204a4225864d1c8213344988381005504a6070860d008a25fa07cc93f0bb624f2070c12904ee0384791838d18ee0abc09188a481c304a41c6802b01c2105c16c8277008a1a4c66786110b8e04ac23a83a701f233b4012909881f30e3409180f882571a4c0228c7881c304a41fd82d9008a0414090841d01c20f5427e812b0896194c29c814516ce254a0a2c2d91cbe0482095c27700da01140c38145016a2d62094c0450d26184c2e686151846195c16c827700da17c42258f21071a04a4452891104561f3a094c0450451049e113864e8243048448b412380fe2dca090c3971222041413b902700be0fec232849b0ea616fc70082691486035c03f812a820b09dc1fd81050242260c07483970246263462189610eae1dcc36587550e5a015c283909f014e0d5c1814123820a09dc090898301d20e5c81383fb008a1a4c0e08973010e258402b80ab0d961d5c24d844b0cae189c4c44121820a09dc1fd804520a6387c2258f7d024229d2082c2771151017e139812304ee0fec022869304de05e402f897b020a049c22586570c4e28d422c8a2e820b16b4082837c824f09cc091827700be25ec1348a0f020627041fd826f02f20fa402b8e14820b314c6e7405f87f6048c139826f02f209dc8138269008a18dc0c0805f217a112c70f857b141a126c08187530b7e0514093405f8c4e017c22981051c3e100c2bd807f025106061d4820b0329017e02f820b142905e613b80450d2628444bb8a230896114c32b86271441058602b8484824709cc1378122828b06048298f88824709dc1fd812302f2112c3268161030614740a28b4d044e15e20c1c1c90aaa0e0a0bcc50d04ee01b420c80450d26195c26a83bf214a0d4c0e483f90705048e1fd8bbb04ee073c0228637005605e485e8161089614e450c8b730006048c1ab907e82f3011426a9191044e05e20b0c3fb008a42f450986070896193c13f41218c2e0482022c01f04de192c2ee85a50b52087c11080450306177474a816117bd01162648aa30992177402285ab0d26192c50d901d23e60b24190834305de2e5a164c1c91b52003c160ca63111d05862ee81610b5609dc8ae84ed1f1240641cd82c8808b19540228ac7244d01160228d6f0581011600f80450c96286a022c5a90b4a058432a91f30b562b6c4e78e0904ee0bac0368f2b008a2592175c4cf17b23c2c85680131f8a0c9c6d48f5e8583007c8a942099f0a000a0c1c5ab12a10586325869302c216ac367901d045616ac367864b02c21a4c13b82c10cfa172c50d901d0b9e22540c18d8511ee1c5449c8705041209a448342c18c9605844f482218caa43aa0b0c911091e16a42d284c5127e132c468808702c20e4c41e41618b5216942548161098a24fc3678277133a168c1ac8e1a82c31b3c2d285a90996131449f88d109520bac0b08e93127a1f5c110416185d61b3c2d285a90996131449f88d1095205841638a4b02be021c1c382c101521b6c3648103020a1ccc5218a511bfa11d45c442c18d9e0584163807f05d5058617585a50b52131449f85ab04ee058473487190dba0d1427681271c7e30bc08090c905810d1617585a50b52131449f8e690e3212a403f85a71ba50bae36785a50b52131449f84a904ee0bac4c3899d0b46059434782931c361c6439b83451bf917762d285a9098a1eb409045cf8b562392164c4611cbd07de16481f68b9300ac0e445b78cea1fca0a6c149029901f616c807c85a30b64168417d82fa16da2dcc38f1321064626381908aff15fc57b44cd807613322bccd0b0b9d14362dc803b0a19157e2a481d6867b0cf450545458536265a278d15d073213b224ec299026605ca170c2e113cd10a6343855e821f043c5c7418b83160722092c125083f05046cf42e39b320b8a1c8cc8303de2f6a13ac5792091087e4f484cb0391068e32c8e0a82333b9459b40c5893e2262061c54509e1019e5648e5e80530b6484c8307005100ee0a2802b0076)) (q (ReplayFast.packedGroup 6 0x1a43fa806b07ae0b8c0e89023084a01345948924802f0714014803b0a9201640e08b2b002e09340fa805f09d603c47bf40178d3e00a42a4803b113214442fc860d0a2e14c46de84890292052c00b85911751016601481c1165615ac039827104e6120c02c40738052152401d824d048a078c28885f90c1a145c0e384890022005c00e8f17012d01a621e8389071a024202cc02900760704595856b0056366c2a481f503fa016453c867d00be12fc30685830776174a02fcec9178a46d47fb90c080b317e427580f1244d00a602c8029044e071413885f100be0b64039807500d2022c27e85190a3a144c2b5849f00562e7c4b684a70b76148c39c8d47092d022e045807300be071402c8029005a07fc01586b101262c642a74093828a3a6c8668ec8811701d40e08093065e005c73a808a812707040148d5100ea10fc045407580be00a402c81ff038209c40e2916f02aa3b240a681d11dda3f5c21d817300e902361eb81d48117429402f8029038a00b402c81c10a9607440dc856d0b120c7a03ac217013d01a6034832300b200a40e2827104ca09cc2f881c1020a01e403a808d0b7a1714060823f018d01e604985bd0b8a023c11f811680eb198c32f865b044e139c38887130e161dac03a81c3089a0ee422385c30b82040c12a84730c861e843cf8f5880eb1c44045816b06ea0f2c081836480d3016401481c504e2099413981c1044e041403481bf06ea0f2c05082810a861a143a7861f0cc901a61e080d900d203a414085430c3e1a1433284e680e701cc03c805f005214744b681c10b7601640e282710be209cc132822700ea228c48783b1126e0dcc482407580560dec0df802b06f602842a1802b06f6139c388815b06ea0f2c3458bf880e701cc01588bd06f60752039c029038a00b402c827304e200ac1eb854b0ada1a7c241405f8056075c34f802900b207d40e2805f047e01cc358856d0a961cfc5e391b480e70704014805903ea017c4cf823f03ae1a7c0fe81c5005a07fc79090cf1e9e0cbc00b801d0e121cfc21082dd240a156a02fc1d7005201640ff8ec900e63e54288805e80e707040c680291d92075c34f805903fe1f1c27d805f0ade1adc008807300ea03fc15b80cd02b9017e01485690a2e0312014c029038a017c05780cb02b22bc2065c54b0052032a057c69f015e15b42a58af080bf0164139826504e207147bf80290646017c34f856f0ada00ac58f85f1002200742a588c91b521c8c80b8203097a07940d888cb117a0dec29a82e7079e10441e9405f9592153c1da805f12ce274c32e89e482b300ac0148059163e178c0284029987214746b98f7f0052071410340cd894a489a02cc059187201640eb869f0ade004415b8f7e80bf397c4b0868313a90166066805f00b200ac35881990196152c8108af10a9e2fb42708cd102b22d620ccc0cd0d62016402884e10d3229e4107405180a200fe840803e819b016428e84e1019a3c3484c40cd80b21474270819a80bf016402f80cd07da06640cdd099005314641888028819b075c34f816d07da07ac84c405f80b2017c065c02b21d215b4350869f0bc602c202fc0590332152c5d78af100563b2c2a74059838a093412286990b9a29e41978a33038a093434c82450b9a29e4197801d14de084402c901d119e371c4cb8079019a09e202cc1c5049a1a6412285cd14f20cbc00b801114de00b42b4802b00be3ebc6d4902b05de075c2ad84a70272066c21780590dc9017e01585470ad219c40e2824d0d3209142e68a79065e01cc00e8017002231ac537802d0422183c16980cb0432017c6fa813907ae18a202fc97f08ea017a065c24d048a17343078a790196140c2228dc11ffa099c7db829d15560ada10ccd890ab22f7437e8a3d1fc63fa426982f6842f01cc0ae4211838a07046a88211078a29e2108c1c1065e005c73a854b21d21cea107c0ef065d081e015818f8a6a0dec103402980522e3a0c6c18f0dee0632055c5f31455021604280aa83c709341228517164a402426241c79b7236fa0dcc699047e2d2a0d2c7f50055061e34c81c1088236bc2e6801f0c2501de0b9807682570114095404d809a414a0a9c27703ae10d42664151846e12ca020c1e70f4500fe01f8c77213a337a01fcad9226e31940a885d900ca43945c7803100d60ddc36080ef0a56010401f8187034a37bc0e48ee502a506966c985670815061e78680af0d62061a0a8cad900ca054478686b10e5202bc5c78187a1ca00c407784b11b250546018815106ee03bc29581539d2a40846d18def039105468728ee5039237bc78686fb092504f60a8826d04de48a40a8815304de04f20a9c1c50b4104f609e90b5002600ac29384e91b0e17345cd826b0a8904f6880826d00560ab400188c702a23f9c09e818682a309ac0a98d6d038a05c435181a502a2055c1f1821d0446149c337858114b606f4136826f04c6078c0098fc515e2187415b8f92834b05c40a987df038a068c0de826d04de098c0d28b9b1dd60aec77e8aa4834b01ac2938af1000e18740d28bf306650696035852715e2231c3ef8eeb07163ed20a9c1c502e21a8c0a9877f04d6069410b81c7037205447e582591c62097c25e857d0dc606d455a8aa50bfe003c3c78f93042106e60b881c504d6069410b81c70432054c3bf86a302ba06e405681b30ce2) (ReplayFast.packedGroup 6 0x24b40458370846308a4139847900da011428f841701bd08a6139847900da011428f84170836033c790802502622c9c16881e3125a19aa06fd22716da12941588673137e131c25a40cf80d603748758def04e611e4036802d1ae61954000cf7f01ba19b430a82ad075e0c2406e80510002079c0f4802b01be033c2ae81c507560a3a067cbe703de3302000c23101ba19b430a800106fe32fa000c8ed04060c2406e82d9045232345f484e3000232b413280cf1e3e37fc587422984060c2406e855d038a0a3c067858704520eaa118c30901ba19b4269861500a20b6465a8cb717c643c46598c89193a23b42ae84e30a161d943b08571194e080c2c380cf0612037458782299bfe3f92112c5e104c1087e193826f08fd087677c8e3d039640da0f0c3bd03c1086e16781c514ae36945444219835601e206cccab0c1a07a2046c1a507421d9c04880d90119085e0dd8078842303ac0e1420f9dca01e2059cb050aba2c1a005c00b016505860058160840f002c187418b8016062a07cc00b01f1079600584f08233002c08c41e38016249a003c00b000d0766005866683af002c8b441d18016102a0e4c00b17ed071e0058296838b002c49f41c38016231a0e0c00b0c4906e6005830c8363002c36f41a980161c9a0d2c00b236d066e0058bf28333002c10d4191801617fa0c7c00b0bf90636005867a830f002c17f415d8016177a0acc00b1ac5054e00585ae829b002c2d341458016168209ac00b0b3904b600581348237002c77e411780163a52082c00b135903fe0059132806f002c01b40fb801604b2078c00b0d2103b6005894681b3002c54f40cd801638a2065c00b0a41031e0058526818b002c35240c380161212060c00b11a902fe0058a4e8173002c4ac40af8016254a04fc00b0461026e005898c812f002c4754093801623ea048c00b1475023e0058918811b002c556408b87262fba03cc00b039100e618084e500721e0c2874075801618aa039c3250439017e0058d5280b3301430a404d9e922bc201dcea5118900ae2158cc2805301144604017969202945e0400b8052002c0f382270056090c026863100be005c13881d8802f002c014802b0486013431880590352301401d83fb002e02fc8808f450d11017e01580590d3200ec1fd800b0052090c0268631002e30145b691010c1e0adc00782a907e10136015804d00ea00ae01481c5005a00ec1fd8059002e017c2038a8f00560c7c32383d680bf00a40e2824b0382002c01d83fb03ea24ba026c00b005208fc60282430d3200ec1fd8059214a0c7c2b687b90185002e0e28029049a0164005804d0052091412685cd0d32017c6e4803b07f601646268045005a005c8b0811b00f2011423d83fb22c236fc7ba913908aa0b34039407980760fec743405f8052093434c805900be02e4014824d0d3200ec1fd8059048a3134022860904f1017e014803b07f6016401683210052093434c803b07f601641228c4d008a09e4890801709be458402f8275049d017e014824d0d3200ec1fd8059048a3134022827900be392c7cf8ad500e7137c128857d0e46003c0c8405f8052093434c803b07f601641228c4d008a130c8a0403b802e2db4014803b002e00ac6a7813100e61a5434f8cf300bd01ce00b91771a9e016485286b1005600a414a803b049a39dc2b6827304e2099402f80730896110c22d407380be151c01d8029052a092c00b8339094a12040398bc51dda0e941d180ad01d901ce00b80291ade01cc1bd88a300fe2df419b8a2c80e700a46b782950076093402c807302fe0232039c539044e01cc047807900c60b1c55e83cc80e717c414687111bba0ec470e81be80bf005c241811d067100ee02c8029044e1a64039805f011600ec026831300564294874800b0a9e14e42a883d702fe2d2c1208523039e1dd414687111bba38741d8408b80e601d634c8059017101ce00b80730836353a039c05f00d601640d48017082e2db44cc82b7056a004c25e8e1300e6003c02c801721d234241f8407380d6016401582d105d9017e00b8d4e80b3016428c805f00522e7c1a08147002e144c02686ed0ad215ac28e8def049635d46ff8b0b0892093489087a680bf017c02c851d009a0c4400b922c80bf00a402c851d009a0c441838dff23190166790804d802e2db2014c1c5005200ec0158017066a1c740c780290056147411e86b1069e336a014c02b002e00a404d81d7038a013419a871d22020b947908316809b005c014809b030e071401582070e3900a603580171efe00a47908d4f00561c7435883d707be1ca40e28b3305fa437a014c02b002e1c747bf910105ca3c840e290df0f8643a200bc029007630e400b8029007601ac0d4804d15e20692026c1c1005200ec00b804d07f611040d480fb1a2501367bf8029035200ec0d2804d005200ec0d4801700d623cc0a980290076005c0358072809b005c014803b035201ac026805915e223cc02f8073862a00aa02fc131005200ec4268483056e3bb434a864d001e287202cc029007606a40d2404d8052071401d81a9002e01ac026805911e61fd48634059805200ec0d4841c809b00a40e28017007606a40358549009a0b9421191010d3246440e0901d16962bc445c9053118901360d488f3086200aa00bc0290a92005c8748017005600a401d81c50352)))) (q (q (q (ReplayFast.packedGroup 6 0x30c04c838b05e90266026816f0032034c061818f0a6e11cc2aa801b037a02842f880971d321a6c30d82c0812f00642f880a103aa034c061815b0a6a1414301894c809b030c1c7801901a64604023c1bd01410066023801904da09dc1ba80ad0141011e13b837504da025c00cc09d009a001c00582710b66123c009837502b6165400c80c30d0214dc236863d1b0211dc02381af07622f340b58099027d02760268007001609c42d9801306ea056c2ca80c305ea14dc1c58d70809b123c005837504e2004c050801904ce01342cd809d008e115c50f8227096629a4324409d88ee002c1ba8271002601342cd8a670139006600583750c3e0062056c0ad091d027606186370b6611dc5d6404d818614dc026859b010f09c4009404d82d6021c04e869b04ce0f2c30f80c30d0218fc3cd87990e1e1dcc3be80471aba106c0268eef0761021e13383cb0c3e030c340815b0b2618fc3cb87870a6a021a056c0c302de118c72f8e1f022e051485d83fc813b030c1c58ca905e9025e06181bf0a8205bc0e787c0809b11b40618537009a1d043cb8644809b05ac17a83ff055e11b4061853707b20f6c1ce80d1008e013439887990c89013617a82af08da0284061838b0a6e0d6c191813901a63a0c04e81be8033099c1e540158b2a060a009c013003209b446f4013809a002c00c88df000e2394009804d0016006446f80070b6623b400a80ac8033013400588ef0032025a043c5bd080217a200cc01907ca1e0444d4019810e0f940b2804d001632a447681a9015a025c7f98019052222ca056c04d001623ba043c0970032013400584ff00d6072459f404d809a10cc0438079009a1b3a043c087009a02b44bc827713d902b623488e8810f025c47481bd010d0246704801f1845013602688df0122025c00c8e5f11d1021e74288de809b021c026826d037a25ba048c46111d1021e4748461035601e402683e5012e23a4346801902ce37e474e826d12b9013604388e9012e1f5c04888e908ca058c04b801921c21d4c2df811f009a1032048c8e908ca098c47480970032397c46f4087919a021c0de88df11d2058c04b801908ca43843ae871b1d0a237c7398404810f09bc4748163012e006423290e10eba1c6c73088de810b014c042407d80fe3042030c0dd00d5004e0368012809b13b471e401987260f9200ac06d0bb21d9c31b8015037a089c0c484d90a0a150429b85d91fe210a444d877108e21e1c32c8d2c802b01b42ec876709da3fc431b8687113611c40af818904c606f446e84d90c3e0ecc0818541010e1e4460181430b7629c446d4013834a1d9c0484007a27e1b3c6f781a3009a046c6558015091a02d40b886a3039a002c0308f2f0756384c1d38a8112ea03641018013003211dc0568225050e001a030c015009a32ac158404d802a068c0de819104d601ac05a8061009a24b40f28fce809b01ac1458b58802b37bc0d180b504c605c435181bd04d60734246806b0016018400a81eb026201f40ef804d0729033e0ab80ad044502d612180611b41022e447807480c30904073841b0279005e28482108017002c8758655001609cc6f78061002e250459a800b00c209cc6f780171282071404586971b7a052423c806d21d6112c88c80b5019e4094084814d07260e2c5e68370821337645b98bc90865033e1f98dbf1aea092408540b5928207142f8848f152222941c987ce802f0184005808b0d2e36f40a4827308f201b487591191bde033c05a867502420fd40a782bd11ce044400b845f1811005e1c98109002d053e03683c3177a053c0a880a509d904862258b27204a21341fb8d75024201b46918dd91fc60cdc1a8855d034a2d6a090c5f111da237c04b83e511360e4c2a987ce816b002c045869721d6446406780b5164e0e7c574801309ba0adc18f83ef0ca502d6005827308f201b4147406184e6002c23c806d223237bc34b812100c22fac30991bd1532173405a82c280c309cc0058def00c247d20a8c18507850186045812108f2002c34b8dbd029209cc03691191e420c1c0308135964e0a3a090c00b04e637bc23c8697223236f40a5808b024217c4875864d23ea089c0e282ad09fa3c8418387e9113217e40088539150a0db40a68b730006324c2ab41218302184c79084dd060e1fa42e385cd0a5e00441158095865a0192045c697001609cc23c90eb223237bc067812100da0a9c0458941049a4262045c06d054e2db4326808b06420c6c141909900f22264122836701290486110800b84e608a4090815100160d3c791847900da037c0d283a1012e04262cc80b881bf01b41c9836909da2fa2005c151001609cc23c806d024208a4084851f01be2e8c20a81e302f204d20a8c15102120544139847900da04841e38c7682a3002c139847900da08a45b9823102a240942f78b271bb21054105415184e611e4036812102a2137c60f415184e611e40368121183e1c8c008822904622dcc1398ebf066219541398479091a05441268064846309cc34b84750a3e12b459184df0bde051c328400b824208a4067827308f20b64157800b18ee0ad415b8f21026212f400982d110720eb2005c06d00160b940f282f10741048623c823116e604842474231838a0e4c247422984e611e420d82290462022e36781c500da022c070838b09da2fba045c1c500da) (ReplayFast.packedGroup 6 0x26a002c01f09ba00dc06680ff013e3c84188830709fa0994135827104e6009c03c8ee502fa1d6c002820303963c7c00a82a5058636940e24005855a063c0024037813e3c84188830709ba007c0ac803704ca09ac03c806701c63bfc0a581bb0b6e3cc404c406780f23b9401382ad022e000c0334037813e3c8418884dd003e05641838f0d055a004c0348089022e00dc772801b06d601e40c88e750c66098c14d8d11043e420c4f1834d18b1022604f8f21062202440058def01c632a40448079013e3c8418884dd003e0564071869b01ce052c4b481e10375019e03388c4813f137405380cd052a027c2e480cb09d6028c0ab8b1a814f0a547908027055a027c00181c30d1e0c1c2e48ee50bf2145411384dd09fa318c38b87730aca158429c853f092214dc4f5409f852a027a051c0cd198a06ea04fcf21060e026e03c8ee5031d025603c8ee5022d024e27589dd032502260a38df48107005447f88f901263a2444e403b9862122c83a400d9c92489c098806d01123de44a8808301ba004c1fd8191037a004469b824d048a071c2fd8487001a21e404781b703ed0036006888d111e005408b803b01f1023e590887880770034113888d00760f442cd817a8113020c03680dd07f639241368133032200440448347055a0c44019800513ae3b940d981d8811300340098ceb046a0464829408380da42a40414021849a00841224083802601ac724808301f60b7c0f1822707f603441368277001a24ac63187150e0207cc035859b0155020e724806b05b60d1c1368e2a802f005400b82d9018e020c07583991941005e00b82d900d6031c0dc8015167a02e200bc2d900d6031c00b8b04810b009c20781c120a5015e02b8014810705840e1407fa0a6009a032c0130056304c583800b125617cc2cd80151ae202945be40119efe06f420d83fb060a3b94008806480d300147da4065855a0fec0058723097601a40b6810b19e609c4032832b065e11dc6034011855a002c008803300d2042c09c8cf3012901a62f8818f000601a403f88ca803b0c2c77284fd08360fec00581bd003a2c5c10d807f804e174458b81c520b61f9c2a688bd20da2a1a00ec30b1dca106c07f8105062232ac20a8b6d06560cbc00e8e13244e11dc80b82b080f702940594069804e232c4d781c280c70934755834680ab0714251849504ee377c2338e85004f023c013811e80a700540b387c10cc216e2013c01504ee04f4047889f07361a34094400d827a054c090800d04ee409c09e8027013e03a47e8827304d21d4c00983cd0b7e339416340278242003413b9027027a014c013844f00c5009e09e800d04ee014c02a8141084e0484813826900d2026c4be868d004e18844d58323085901a6006813d04ee014c02a8121204e114c24d87510ea61d242df813d08a6048413b902704e609a40098eb7004e1f2c5214055811202fc4c2868d04e638dc00980d71495014e090800d00aa09dc813813d00a624540228627217a112c031c49b0eae1b2c63e80a880a70154006812104ee409c09e8141008a245431390bd0896126c3a985bf1e02227a013cd190b91003609e8121001a2474013809f00f2073c0a98467224614dc3a983630e5e0d741bc402780f204f448e800d01e204841c2808f121e310c1cd87530e5e119c29b835c801b01e40068c7d00fe03a2006c069027a048445c800d039e018c13383cd0c3e16e404f400d8356009c078816700a6029405184a10ea21d5c3858773123a023c3dd87bf04ce240413e861f0a6e1f0403d8561149a14ec29e85011222163c25b86f5001a069c08386b50176095a034c08f027a020c1cd8c430eae1b2c05388b900d2000c1ab808480d3048403488b904120422041c0631172048409e8083013e054c29b80859aca037459f4083813e01a41af85070a6e119c24c407f80c6027c5cc813c809b1a041c9853708e6013203ec30b041d01560908917011e1a3409f81211172073c82a891b002a1eec3df8911188614143ab8c850bca1b2c29d853d0b1a164c2cb8085096e24742308277113e01f4561807f0106015409280d5001904fe0a9813d922e0486005808f023f247429b8ca307260052085c2711d5504260358b3e8207099400940d99eba134a069c1ff03fa07d46608be70e42316a061c41b1fdd005e2ec8016816b1f8462f40ad8dfa3f8c1808ff8805700ac63740a18972130427784f309ee18d42d84099840607a4009409783fa35ea026cacd0eee1e6c731404784e6004a00cc1451cbd00560618015009a0064069809706ea011c00980c30d02123c276806d0ece001c0508e730a6e1c4c3b58842808f09ac023404d871e05ba023c04d012e0dd400c80d3014239cc389876b13a2030a00ac0c3012e0dd402381bf0032034c00a801304d602b200ac01901a6025c1ba809902de030c02381bf03aa0054056c0a10a6e3a0a00ac0c3000e056c3f885050b2a08e43b880150f0e112c60c85ea8133025c1ba801901a602640568263079502b636c809d84d6004a04cc01901a64604050409784de030c005816f071e0064069917b0141013613283ca808f01341ba80470032034c005823302de11a4061912315261d72026c099009a05bc247801901a611cc06185370c6e02740ad85931ae216cc1358096813b006424780c3000e02842f889ae8133)) (q (ReplayFast.packedGroup 6 0x82004c2d9001601c42ec8009058a045c64e8bdf209630dc57f8ca31942134401c4009805200246d4808909be0ba4007804508f60d8489c82d706ce1122004cd890012182c05380ed00f60052014c02900fa36a489c8ad509be18042fa800f05ae094413a867d22220d9c22a834a80fb00a43058085038a0e3c49e4071849201c4305809f1939002e6c4800b22ae446c2d982490c16029c6a1807d02220e4c0e24085a2b23ad40428be880fb04e409a4061807600d40f38079049a09142e6820d0426023c0308601014900ee03e803b000d00260048b76814f02ec5bb407d806a01f4053829503ce081c03c82450366004410a82130c5a194c0e3825c814f00d47b78295040e01f401a81e70146229c05382e90641029e030803480fb0a5401a81e700fa0034122820d0146181403040a38baa00d204fc089184901f601a81e7044e0a5401384e70e2a1c0403e812b013e03440f881f30396162c7578df5186a039204fc03503ce0a5403e812b00f206cc1038da1041a173410980610c0242dc04f407d852a00d40f3807d12920c8403c81b3138d01f614a803503ce091c10a8d91040e2b8c030c1ad1a460d446ec403580fa018401a81bd00e900d601a800680972c2431d8b02807b0e8431d8be4806b01e40d5802700fa004c11381f503fa07fc139827101b2139c38a86eb0e0a00d401e85d9047e012c0bf8c3120ea30b417d83d11f4a15cc37887610b3e029c13d404b804e0fec113819f00ae23d4450892b01e63f644928417124500f61138271004e139c38a86eb03fa36240ff81f500f206ac00b824b040a028c0bf8c3120ea30b40aa8fa500921bbc01e804b0155028e0f187d5034100d6009827100fa09cc03c8011006a08fc07b80791b32028c18e4035802609cc03e80790022071c13881fd03ea0fec567824b044e009c27387150dd601e40bf81b3015213d44ca818b034202fc08a84db056600d205fc7691c8202bc282895481672cc464e407d8166001a038c07d00e102f600a807b017102ee59881da816735bc00981ff03fa07d405e82ef017e02cc06080bb06ae12bc5ed8c7b1e76320a060c0d318fd02fe1778b0916022c1457a8ae705f22be205ec1ff03fa07d4156800313fe02cc1a88cbf017732d462e810d17d102ae2698cbf189201bc055403d9b122b5c0cf8b0715ea2b9c5798afb02ea00f405b82a1057d02ce5ab8b7f16d22dec79d8b76815706846608c5b17ce31242b18c8a815330f403c40a7855a0d4400140a3855a106c5ff80a2814b137c13a8a368147045c001409f852a0a7412e407f828a05ec03f841c8137015c0034037847600da04bc1050036046a00cc90d00322492048c29503ea081c6c8846b142502262f7804522c1021605e853701d901560de8052800f025c00388c5011222ec02a80851191015604488bb004e001c4628015038603844658e89112e01542ed4089804e070c00a8007118a0e6c8298e5f07f6112c048812b1739001e0058089000e02460488026812f06f40314091802a059446581c303362b241c989a88113070c00588cb0d020054044805300c6009c85787170ee627ca044c1bd1192070c00588cb0d02005401390af0e261dac044826504e222dc44b83b3117d022600a81c30016232c3408027215e1c4c3b588c9002616540cd8ac90c8901fe01382350382004c03f89b51fda370c48481cb151a09c4454404384da0224135826f0d3a01ac06e861522a615dc8a088c30d3a010c0308aee811309bc003819480fb0c7c6c982c503a1018e13781c300fa231403180530a821f04465407d802a002c02981c3119614a4136889680a7014c45840778c3e08742c58e0680a701e413788d900f201dc060800700a6234a03bc8d700ee234c2ec8c01018200541cd80630a0a01e40918239013901de0608077002601f42ca800b0bb216cc29b8cc280fb002c46c407784d601e2031c1670029015620480548057006c002813704da018a00dc0050a2a007c6b9801b005606440998137095609b41388267004e004c00691bd00ee19a455f807d111e06ec6748117019e07740f6407d825e04cc0c8801f03662bac43c80fd1d6603d408782351ee901de00691bd0026001455789b1016a0d5462c402b803600ac006826b0056106c00d800d0bee1fbc24e84190a2a146c002807900fa01dc0da81b7012e10dc4ef4077800a181c26d847c805700ac6b9801f237a024400d851b000a022403c826b0d3a18cc3f5853300ee1e8c6744089800a00ac00f80890fd61a4c91440899ae6001418d802b003e46f4048851518e62ffc8d78483000a489a03bc32708f900ae6b98091003e146c00280070d36039c0e680790c320c6c5ff8288803700ac00f800500360c2c20d841904e602641358271075601e408e848306a63b942da8c9e803700ac6b9801f000a09cc04c826b04e200d400d81cd2451006e0028d73063601e400f91bd0a2a379c63986e903762ffc00d80e700ed00ae00f8013000a00ac7da909906920e42033c015038a24f44a18e89114900de48d88ad12b62a34485400589ba00dc0658105013e3c8418883071e1a0ab400f8005002601a4033808904c6024c04c857f1362043c3de80a505960a12044cf21060e0c4404f8037003e001403382ad002601a4013807908263b940e88b8e80cf0ab400980691bde) (ReplayFast.packedGroup 5 0x4e03b8012809b06ac031404b83ce024a00ec01d00a501260f3808c808b079c06f403d83ce028201dc1ab00e900e64478052806b0124029403383560574009403183562aea017c1ab197900b60f3822c8053079c1b7402583ce3682011c1e71f9500860f38f2680333b94029400d800e3a944aa906d015d002e005800900a200340098027046a001a007c00101ba02cc0078d92801b002c06e800900a2006401784d703f2080402c800c8033002c138827301ba0024028800103f6008400c8027000e14ac117806701060a7c6e18f0a8033002400580dd0032454c01883770c82085a010c00b00120374028801901860734010852b12d62c3c14f402181ba1bea00cc00b001209c41398051004e001c02f8535170608ec026895a801b03bc039875a8017002c0048273016200340228126801b002c139800d0025002e0058009002b009c00382350161004601384132131003e1ee8e03055500360048027082602c2005c013001209c40058007001a001c5788271032a013c1e4400d88360652005c01304e201e4004800b040207ec6c4800d0022075c003817315e20bcc0da81b303a633240038af10eb6366456c8c6d18de31146278b5918ce318426881770a5a01bc05b82a30aea37c2006c009000e0bcc19083b70339002e01381a904e2099403c8009001a0fec008902705261c44385800715e20bcc0da81b3001e07e4664800a801f001c5788173018a009c04c81cb156e16dc759867d0202186c129813b18da02fc0c3843921950036004866d11920bcc05e819c8017134c0d5875b1b3231b46378c4518e2313c6308573176d00260018c13052a003458e8009001a04c43664009801a002400180a3006a0bbc8ab910103ce0bbc040800f015a3794045800a801f28cc55f82b900661ef447e84b90a4a0b52006c003044e078c006800f07f6005448681691249003e00680030012028c01a800f08960062007cf7f04ee079c0078a33157e04bc01987bd1a3a008c7579149088a0082007c2771256003c880803d00963ad42f9402180ba0324658400f828a328a006cf7f006a079c007800d0012028c3028003082e019409c81e3004a2c9c1b48c9a801f00248ab80a2801300d40f3806d006a079c004800701362c14573850703490026001803503ce24b45f38be9125a078c2ae8bde80070a5401682951efe002401d803503ce09dc7aa803503ce00ec0048277055a000c182800d1b120fec06d80a30832106c04a85d920962bfc6518ca11bb2321c1d5805b183e03e40c6400383ce00347d780070122000c69183510359002e08b860a80130c8401d803503ce018418f80090066))) (q (q (ReplayFast.packedGroup 4 0xc000802b012e00141318021137202d400380410cee0d5c841400f80060034000800f000e02640058055012e13e413182990046065c025803117a607bc620400f800600040029098801b0274005c00d0002001400580d10006006c0438103008e17c401381b10e321b7484c8007004e2e0c09d823b1c7e11cc4ad400b80160036000800300360014008400b8002007c01380470206021c00080030036001404c81cb000e00dc84c4003852a000c0008005001604dc913400b9596000e00080050006021c6cd822709fa0094679860d054e044c106808b0331000e0008d9b000a003430682a7044e002c27e803b02263d0410680028017009c00680011b36001430682a7000e089c27e84e70e2a00cc005400d804e00046cd8227000a086400783fb003a0c2c00c9027025a09ec2da800c801f00046cd8007000a0a9c10c8027044e13f4273871500171bac0d0817f000700e40cc4001801609b40008f6f00a50006000826d00150006001800b0002010c00340018016013c001802f0002014406e8053009a08e401680b9174a00f400788c2807b00f442f402f8016001c0018055005e002c1378053000e000c02191c9055a002c137800300a6001c0218069008a0122029c09d0015013e02a800a809301240e2400f83ce003a015c1e70055) (ReplayFast.packedGroup 2 0x1c4438986dd0e161dac2f881e31142240c49084710025001610c8007000201ac004805700162c0400681cd006a0b740028688801b051457f400b800201ac10c80090016073401a8f7f000a1b32005c3fb000e002402b803f0002011c03f40098012000e0028f7e800300046b98001003e002c02a800f001a)) (q (ReplayFast.packedGroup 1 0x360048015000b001c0008009000a005c005809d1e99002e0f180c7000e1f546364005813a009c02380090002040c04385f1000a078c4958e670e32) (ReplayFast.packedGroup 0 0x1200040028003002e00a40054003801a002400380030085))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24082 : (runProg 6 (evenMask 217) (s24082,get4 s24082 0) p24082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4738 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1333 94),Z5463,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2245,Z7133,Z2245,Z2245⟩,Z3110⟩,⟨⟨(R Z268 u22 22),Z4879,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5788,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z7255 u18 18) u82 82) u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨Z618,(R (R Z4991 u12 12) u76 76),Z618,Z618⟩,⟨Z1838,(R (R Z6759 u18 18) u82 82),Z1838,Z1838⟩,⟨Z2660,Z7681,Z2660,Z2660⟩,Z3566⟩,⟨⟨Z922,Z5136,Z922,Z922⟩,⟨Z2037,(R Z6968 u70 70),Z2037,Z2037⟩,⟨(R u113 Z2953 113),(R Z7851 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1390,Z5546,Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7165 u118 118),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3140 63)⟩,⟨⟨Z353,(R (R Z4911 u12 12) u76 76),Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2479,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2479,Z2479⟩,(R u127 Z3299 127)⟩,⟨⟨Z680,(R (R (R Z5014 u12 12) u76 76) u106 106),Z680,Z680⟩,⟨(R Z1870 u104 104),Z6845,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2695 u84 84),Z7754,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3641⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5174 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2108,(R (R Z6999 u70 70) u118 118),Z2108,Z2108⟩,Z2990,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4807,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1427,Z5647,Z1427,Z1427⟩,⟨Z2342,(R (R Z7187 u18 18) u82 82),Z2342,Z2342⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1788,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R Z6868 u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2815 63),(R (R Z7780 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5231 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2145,(R Z7026 u70 70),Z2145,Z2145⟩,(R u63 Z3030 63),(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4849,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1499 u85 85),Z5751,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u38 Z2359 38),(R (R Z7229 u18 18) u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3238 63)⟩,⟨⟨Z484,(R (R Z4969 u12 12) u76 76),Z484,Z484⟩,⟨Z1822,(R Z6727 u70 70),Z1822,Z1822⟩,⟨(R (R Z2593 u82 82) u118 118),Z7651,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3460⟩,⟨⟨(R u15 Z761 15),(R Z5062 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,(R Z6898 u70 70),Z1978,Z1978⟩,⟨(R Z2882 u24 24),(R Z7823 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3774⟩,⟨⟨Z1285,(R Z5276 u84 84),Z1285,Z1285⟩,⟨Z2209,(R (R Z7047 u18 18) u82 82),Z2209,Z2209⟩,Z3087,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4743 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1364,Z5505,Z1364,Z1364⟩,⟨Z2253,(R Z7152 u104 104),Z2253,Z2253⟩,Z3115⟩,⟨⟨(R u15 Z309 15),(R Z4886 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7260 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z4998 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,(R (R Z6763 u18 18) u82 82),Z1848,Z1848⟩,⟨Z2667,Z7736,Z2667,Z2667⟩,Z3586⟩,⟨⟨Z960,Z5143,Z960,Z960⟩,⟨(R u38 Z2041 38),(R Z6974 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2961,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1395,Z5562,Z1395,Z1395⟩,⟨Z2317,Z7171,Z2317,Z2317⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z4917 u12 12) u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u104 104),(R (R Z7279 u18 18) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3318⟩,⟨⟨(R Z695 u30 30),(R (R Z5019 u12 12) u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1912,Z6851,Z1912,Z1912⟩,⟨(R Z2699 u84 84),Z7759,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3649⟩,⟨⟨(R Z1048 u22 22),Z5186,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),(R Z7011 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3002,Z3978⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4815,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1443 u76 76),Z5713,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2347,(R (R (R Z7199 u18 18) u82 82) u85 85),Z2347,Z2347⟩,Z3209⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1798,(R Z6544 u104 104),Z1798,Z1798⟩,⟨(R u113 Z2536 113),(R (R Z7469 u85 85) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3392⟩,⟨⟨(R u79 Z743 79),(R (R Z5045 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1936 38),Z6873,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2840 127),(R Z7794 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5247 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2149,(R Z7030 u70 70),Z2149,Z2149⟩,(R u127 Z3049 127),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4855,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5766,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u38 Z2363 38),(R (R Z7233 u18 18) u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4975 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1826,Z6738,Z1826,Z1826⟩,⟨(R u113 Z2621 113),(R Z7660 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3506⟩,⟨⟨(R u15 Z768 15),(R Z5070 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,(R (R (R Z6904 u18 18) u70 70) u82 82),Z2016,Z2016⟩,⟨(R u88 Z2892 88),(R Z7827 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3800⟩,⟨⟨Z1291,(R Z5290 u84 84),Z1291,Z1291⟩,⟨Z2219,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2219,Z2219⟩,Z3094,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4747 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1371,Z5532,Z1371,Z1371⟩,⟨(R Z2264 u12 12),(R (R Z7156 u104 104) u118 118),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3119⟩,⟨⟨(R u79 Z334 79),Z4900,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1629 u30 30),Z5835,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1858,Z6823,Z1858,Z1858⟩,⟨Z2678,Z7743,Z2678,Z2678⟩,Z3614⟩,⟨⟨(R Z966 u84 84),Z5147,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2045 38),(R Z6978 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2975,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4776 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1401,(R Z5569 u106 106),Z1401,Z1401⟩,⟨Z2327,(R (R Z7176 u18 18) u82 82),Z2327,Z2327⟩,(R u127 Z3165 127)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1736,(R (R (R Z6035 u18 18) u70 70) u82 82),Z1736,Z1736⟩,⟨(R u49 Z2511 49),(R (R Z7283 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨(R u94 Z707 94),(R (R Z5032 u12 12) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1922 u102 102),(R Z6856 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z7764 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3675⟩,⟨⟨(R Z1154 u24 24),(R Z5212 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R (R Z7016 u70 70) u104 104),Z2137,Z2137⟩,Z3013,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4821,Z141,Z141⟩,⟨Z1465,(R Z5733 u106 106),Z1465,Z1465⟩,⟨Z2351,(R (R Z7217 u18 18) u82 82),Z2351,Z2351⟩,(R u94 Z3216 94)⟩,⟨⟨Z459,(R (R (R Z4959 u12 12) u76 76) u106 106),Z459,Z459⟩,⟨Z1813,(R Z6643 u104 104),Z1813,Z1813⟩,⟨(R u49 Z2542 49),Z7643,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u79 Z748 79),(R (R Z5050 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1940 38),(R Z6879 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),(R Z7800 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩,⟨⟨Z1262,(R Z5262 u84 84),Z1262,Z1262⟩,⟨Z2153,(R (R Z7036 u70 70) u118 118),Z2153,Z2153⟩,(R u127 Z3057 127),(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4860,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5773 u106 106),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2367,(R (R Z7237 u18 18) u82 82),Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨Z512,(R (R Z4979 u12 12) u76 76),Z512,Z512⟩,⟨Z1830,(R (R Z6748 u18 18) u82 82),Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R Z7669 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3522⟩,⟨⟨(R u79 Z794 79),Z5090,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z6909 u18 18) u70 70) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7832 u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩,⟨⟨(R (R Z1309 u18 18) u30 30),(R (R Z5296 u84 84) u106 106),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2236,Z7112,Z2236,Z2236⟩,Z3099,(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,Z5539,Z1382,Z1382⟩,⟨Z2276,Z7160,Z2276,Z2276⟩,Z3123⟩,⟨⟨(R u79 Z343 79),(R (R Z4906 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5846 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2475,(R (R (R Z7270 u18 18) u82 82) u118 118),Z2475,Z2475⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5009 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1865 u104 104),Z6840,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2685,(R Z7750 u104 104),Z2685,Z2685⟩,Z3618⟩,⟨⟨Z979,Z5155,Z979,Z979⟩,⟨Z2049,(R (R Z6994 u70 70) u104 104),Z2049,Z2049⟩,Z2981,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4781 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1409,Z5583,Z1409,Z1409⟩,⟨Z2331,(R (R Z7183 u18 18) u82 82),Z2331,Z2331⟩,Z3182⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1761 u102 102),(R (R Z6194 u18 18) u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2525 113),(R (R Z7287 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1928 38),(R Z6864 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2806,(R Z7776 u104 104),Z2806,Z2806⟩,Z3697⟩,⟨⟨Z1174,(R Z5224 u84 84),Z1174,Z1174⟩,⟨Z2141,(R (R (R Z7020 u70 70) u104 104) u118 118),Z2141,Z2141⟩,(R Z3017 u106 106),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4827,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u94 Z1479 94),Z5740,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2355,(R (R Z7223 u18 18) u82 82),Z2355,Z2355⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z480 u12 12),(R (R Z4965 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1818,(R Z6719 u70 70),Z1818,Z1818⟩,⟨(R u49 Z2549 49),Z7647,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨(R u79 Z752 79),(R (R Z5054 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1944 38),(R Z6889 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,(R Z7818 u104 104),Z2859,Z2859⟩,Z3762⟩,⟨⟨Z1273,(R (R Z5270 u84 84) u106 106),Z1273,Z1273⟩,⟨Z2157,(R (R Z7041 u18 18) u82 82),Z2157,Z2157⟩,Z3071,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z249,Z4865,Z249,Z249⟩,⟨(R u94 Z1549 94),Z5783,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2390,(R (R Z7251 u18 18) u82 82),Z2390,Z2390⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4987 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,(R (R Z6754 u18 18) u82 82),Z1834,Z1834⟩,⟨(R u113 Z2636 113),Z7673,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2033 38),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),Z7839,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩,⟨⟨(R u94 Z1320 94),(R Z5312 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2241,Z7117,Z2241,Z2241⟩,Z3106,(R (R Z4733 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4739 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1338 u82 82),Z5484,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2247,Z7134,Z2247,Z2247⟩,Z3112⟩,⟨⟨(R u15 Z302 15),Z4880,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7256 u18 18) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z4992 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1844,(R (R Z6760 u18 18) u82 82),Z1844,Z1844⟩,⟨Z2664,(R Z7683 u118 118),Z2664,Z2664⟩,Z3572⟩,⟨⟨Z925,Z5138,Z925,Z925⟩,⟨Z2038,(R Z6970 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R Z7852 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4761 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1392,Z5547,Z1392,Z1392⟩,⟨(R Z2293 u76 76),Z7166,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 Z3151 127)⟩,⟨⟨Z354,(R (R Z4913 u12 12) u76 76),Z354,Z354⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5857,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2492,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z2492,Z2492⟩,(R u127 Z3300 127)⟩,⟨⟨Z689,(R (R Z5015 u12 12) u76 76),Z689,Z689⟩,⟨Z1871,(R Z6846 u118 118),Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z7755,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3642⟩,⟨⟨(R Z995 u24 24),(R Z5175 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2121,(R Z7000 u70 70),Z2121,Z2121⟩,Z2991,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4809,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1433,(R Z5656 u106 106),Z1433,Z1433⟩,⟨Z2343,(R (R (R Z7189 u18 18) u82 82) u85 85),Z2343,Z2343⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1789,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1933 38),Z6869,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),(R Z7781 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5232 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2146,(R Z7027 u70 70),Z2146,Z2146⟩,(R u63 Z3035 63),(R (R Z4090 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4851,Z174,Z174⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5761 u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2360,(R (R Z7230 u18 18) u82 82),Z2360,Z2360⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z485 u12 12),(R (R Z4971 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1823,(R Z6728 u70 70),Z1823,Z1823⟩,⟨(R u49 Z2597 49),(R Z7653 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R u15 Z762 15),(R Z5063 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,(R Z6900 u70 70),Z2001,Z2001⟩,⟨(R Z2883 u24 24),(R Z7824 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3793⟩,⟨⟨Z1286,(R (R Z5285 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2212,(R (R Z7048 u18 18) u82 82),Z2212,Z2212⟩,Z3091,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1366,(R Z5514 u106 106),Z1366,Z1366⟩,⟨Z2254,(R Z7153 u104 104),Z2254,Z2254⟩,Z3116⟩,⟨⟨(R u15 Z320 15),(R Z4888 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1606,Z5832,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7262 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5000 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1852,Z6819,Z1852,Z1852⟩,⟨Z2668,Z7737,Z2668,Z2668⟩,Z3589⟩,⟨⟨Z961,Z5144,Z961,Z961⟩,⟨(R u38 Z2042 38),(R (R Z6975 u70 70) u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2965,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4770 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1396,Z5563,Z1396,Z1396⟩,⟨Z2318,(R Z7172 u118 118),Z2318,Z2318⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z4918 u12 12) u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5870,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2503,(R (R Z7280 u18 18) u82 82),Z2503,Z2503⟩,Z3319⟩,⟨⟨(R Z696 u30 30),(R (R Z5020 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1918 u102 102),Z6853,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R Z7761 u118 118),Z2700,Z2700⟩,Z3651⟩,⟨⟨Z1129,Z5187,Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z7012 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3004,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5725 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),Z2348,Z2348⟩,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1799,(R Z6624 u118 118),Z1799,Z1799⟩,⟨(R u113 Z2538 113),Z7575,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u79 Z744 79),(R (R Z5046 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1937 38),Z6874,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2841 127),Z7795,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩,⟨⟨Z1235,(R Z5248 u84 84),Z1235,Z1235⟩,⟨Z2150,(R (R Z7032 u70 70) u118 118),Z2150,Z2150⟩,(R u127 Z3050 127),(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4856,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5769 u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2364,(R (R Z7234 u18 18) u82 82),Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4976 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1827,(R Z6741 u104 104),Z1827,Z1827⟩,⟨(R u113 Z2622 113),(R Z7665 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3510⟩,⟨⟨(R u79 Z786 79),(R Z5071 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z6905 u18 18) u70 70) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2903 88),(R (R Z7828 u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3823⟩,⟨⟨Z1292,(R Z5291 u84 84),Z1292,Z1292⟩,⟨Z2223,(R (R Z7052 u18 18) u82 82),Z2223,Z2223⟩,Z3095,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4748 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R Z5535 u106 106),Z1375,Z1375⟩,⟨(R Z2266 u12 12),(R Z7157 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3120⟩,⟨⟨(R u79 Z335 79),Z4901,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5836,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7267 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5006 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1859,Z6826,Z1859,Z1859⟩,⟨Z2679,Z7744,Z2679,Z2679⟩,Z3615⟩,⟨⟨(R Z967 u84 84),(R Z5150 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2046 38),(R (R Z6980 u70 70) u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2977,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4777 u84 84) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1403,(R Z5571 u106 106),Z1403,Z1403⟩,⟨Z2328,(R (R Z7178 u18 18) u82 82),Z2328,Z2328⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z4923 u12 12) u76 76) u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1754,(R (R (R Z6036 u18 18) u70 70) u82 82),Z1754,Z1754⟩,⟨(R u49 Z2515 49),(R (R Z7284 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u94 Z709 94),(R (R Z5033 u12 12) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1923,Z6860,Z1923,Z1923⟩,⟨(R (R Z2750 u85 85) u118 118),Z7765,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3680⟩,⟨⟨(R u88 Z1161 88),(R Z5214 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2138,(R (R Z7017 u70 70) u104 104),Z2138,Z2138⟩,(R Z3014 u106 106),(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,Z4822,Z147,Z147⟩,⟨(R Z1470 u30 30),(R Z5734 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2352,(R (R Z7218 u18 18) u82 82),Z2352,Z2352⟩,(R u94 Z3219 94)⟩,⟨⟨Z465,(R (R Z4962 u12 12) u76 76),Z465,Z465⟩,⟨Z1814,(R (R Z6648 u104 104) u118 118),Z1814,Z1814⟩,⟨(R u49 Z2543 49),Z7644,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u79 Z749 79),(R (R Z5051 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1941 38),(R Z6881 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),(R Z7810 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩,⟨⟨Z1264,(R Z5264 u84 84),Z1264,Z1264⟩,⟨Z2154,(R (R Z7037 u18 18) u82 82),Z2154,Z2154⟩,(R u127 Z3061 127),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4861 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5779,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u38 Z2368 38),(R (R Z7248 u18 18) u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z4980 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1831,(R (R (R Z6749 u18 18) u82 82) u85 85),Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R Z7670 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R Z810 u76 76),Z5091,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2029,(R (R (R (R Z6910 u18 18) u70 70) u82 82) u104 104),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z7833,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R (R Z1314 u18 18) u30 30),(R (R Z5297 u84 84) u106 106),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2237,Z7113,Z2237,Z2237⟩,Z3100,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1387,Z5541,Z1387,Z1387⟩,⟨Z2285,(R Z7161 u118 118),Z2285,Z2285⟩,Z3124⟩,⟨⟨(R u79 Z344 79),(R (R Z4907 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5847 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2476,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2476,Z2476⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5010 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1866 u104 104),(R Z6841 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2687,(R Z7751 u104 104),Z2687,Z2687⟩,Z3619⟩,⟨⟨Z980,Z5156,Z980,Z980⟩,⟨Z2050,(R Z6996 u70 70),Z2050,Z2050⟩,Z2984,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4801,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1412,Z5585,Z1412,Z1412⟩,⟨Z2339,(R (R Z7184 u18 18) u82 82),Z2339,Z2339⟩,Z3194⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1762 u106 106),(R (R Z6204 u18 18) u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3353⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1929 38),(R Z6865 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2808 63),(R Z7777 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R Z1181 u85 85),(R Z5225 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2142,(R (R Z7021 u70 70) u104 104),Z2142,Z2142⟩,Z3018,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4838,Z164,Z164⟩,⟨(R u94 Z1480 94),Z5741,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u38 Z2356 38),(R (R Z7224 u18 18) u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z481 u12 12),(R (R Z4966 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1819,(R Z6721 u70 70),Z1819,Z1819⟩,⟨(R u113 Z2569 113),Z7648,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3455⟩,⟨⟨(R u79 Z754 79),(R (R Z5056 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1945 38),(R Z6893 u70 70),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2860,(R Z7819 u104 104),Z2860,Z2860⟩,Z3763⟩,⟨⟨Z1274,(R Z5273 u84 84),Z1274,Z1274⟩,⟨Z2162,(R (R Z7043 u18 18) u82 82),Z2162,Z2162⟩,Z3073,(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4866,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5784,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7252 u18 18) u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4988 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1835,(R (R Z6755 u18 18) u82 82),Z1835,Z1835⟩,⟨Z2645,(R Z7676 u118 118),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5111,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2034 38),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),(R Z7840 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩,⟨⟨(R u94 Z1321 94),Z5443,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2242,(R Z7130 u104 104),Z2242,Z2242⟩,Z3107,(R (R (R Z4734 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4740 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1341,(R Z5490 u106 106),Z1341,Z1341⟩,⟨Z2248,(R Z7135 u118 118),Z2248,Z2248⟩,Z3113⟩,⟨⟨(R u15 Z305 15),Z4881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5820 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7257 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4994 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1846,(R (R Z6761 u18 18) u82 82),Z1846,Z1846⟩,⟨Z2665,Z7684,Z2665,Z2665⟩,Z3575⟩,⟨⟨Z926,Z5140,Z926,Z926⟩,⟨Z2039,(R Z6972 u70 70),Z2039,Z2039⟩,(R u113 Z2956 113),Z3859⟩⟩,⟨⟨⟨Z35,Z4762,Z35,Z35⟩,⟨Z1393,Z5548,Z1393,Z1393⟩,⟨(R (R Z2294 u76 76) u106 106),Z7169,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3152 127)⟩,⟨⟨Z366,(R (R (R Z4914 u12 12) u76 76) u106 106),Z366,Z366⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5863,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2493,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2493,Z2493⟩,Z3316⟩,⟨⟨Z693,(R (R Z5017 u12 12) u76 76),Z693,Z693⟩,⟨(R u38 Z1873 38),(R Z6849 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2697 u84 84),(R Z7757 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3644⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5177 u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2122,(R Z7004 u70 70),Z2122,Z2122⟩,Z2992,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4812,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5660,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,(R (R (R Z7190 u18 18) u82 82) u85 85),Z2344,Z2344⟩,(R Z3202 u30 30)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1796,(R Z6266 u104 104),Z1796,Z1796⟩,⟨(R u113 Z2533 113),(R Z7379 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3376⟩,⟨⟨(R u15 Z741 15),(R (R Z5043 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),Z6870,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),Z7784,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5234 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2147,(R Z7028 u70 70),Z2147,Z2147⟩,(R u63 Z3037 63),(R (R (R Z4094 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨Z180,(R Z4852 u106 106),Z180,Z180⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5764,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2361,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2361,Z2361⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1824,(R (R Z6729 u70 70) u118 118),Z1824,Z1824⟩,⟨(R u49 Z2598 49),Z7657,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R u15 Z766 15),(R (R Z5066 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2003,(R (R (R Z6901 u18 18) u70 70) u82 82),Z2003,Z2003⟩,⟨(R Z2884 u24 24),(R (R Z7825 u104 104) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3797⟩,⟨⟨Z1287,(R Z5288 u84 84),Z1287,Z1287⟩,⟨Z2217,(R (R Z7049 u18 18) u82 82),Z2217,Z2217⟩,Z3092,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4745 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2256,(R Z7154 u104 104),Z2256,Z2256⟩,Z3117⟩,⟨⟨(R u79 Z328 79),Z4898,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5833,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5002 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1853,Z6820,Z1853,Z1853⟩,⟨Z2670,Z7738,Z2670,Z2670⟩,Z3591⟩,⟨⟨(R Z964 u84 84),Z5145,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z2043 38),(R Z6976 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2968,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4773 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1398,(R Z5567 u106 106),Z1398,Z1398⟩,⟨Z2319,(R (R (R Z7173 u18 18) u82 82) u85 85),Z2319,Z2319⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z379 u24 24),(R (R Z4919 u12 12) u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨(R Z2504 u104 104),(R (R (R Z7281 u18 18) u82 82) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3320⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5029 u12 12) u76 76) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1919 u102 102),(R Z6854 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),Z7762,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3654⟩,⟨⟨Z1141,Z5190,Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R Z7013 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3006,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5728,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2349,(R (R (R Z7201 u18 18) u82 82) u85 85),Z2349,Z2349⟩,(R u94 Z3213 94)⟩,⟨⟨(R u65 Z450 65),(R (R Z4952 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1808,(R Z6633 u104 104),Z1808,Z1808⟩,⟨(R u113 Z2540 113),(R Z7630 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨(R u79 Z745 79),(R (R Z5047 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1938 38),Z6875,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),(R Z7797 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩,⟨⟨Z1236,(R Z5258 u84 84),Z1236,Z1236⟩,⟨Z2151,(R (R Z7034 u70 70) u118 118),Z2151,Z2151⟩,(R u127 Z3051 127),(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4857,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5770 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u38 Z2365 38),(R (R Z7235 u18 18) u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z4977 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1828,Z6744,Z1828,Z1828⟩,⟨(R u113 Z2623 113),(R Z7667 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3517⟩,⟨⟨(R u79 Z788 79),(R Z5072 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),(R (R (R Z6907 u18 18) u70 70) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7830 u104 104) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3826⟩,⟨⟨Z1298,(R (R Z5294 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2224,Z7108,Z2224,Z2224⟩,Z3096,(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4749 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨Z2273,Z7158,Z2273,Z2273⟩,Z3121⟩,⟨⟨(R u79 Z340 79),Z4902,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5842 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2454,(R (R Z7268 u18 18) u82 82),Z2454,Z2454⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5007 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1860,(R Z6827 u118 118),Z1860,Z1860⟩,⟨Z2681,(R Z7746 u118 118),Z2681,Z2681⟩,Z3616⟩,⟨⟨Z969,Z5153,Z969,Z969⟩,⟨Z2047,(R Z6992 u70 70),Z2047,Z2047⟩,Z2978,Z3875⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4778 u84 84),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1405,Z5577,Z1405,Z1405⟩,⟨Z2329,(R (R Z7180 u18 18) u82 82),Z2329,Z2329⟩,Z3175⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6038 u70 70),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2522 49),(R (R (R Z7285 u18 18) u82 82) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3327⟩,⟨⟨(R u94 Z713 94),(R (R Z5034 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1925 38),(R Z6861 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2756 38),(R Z7766 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3682⟩,⟨⟨(R u88 Z1162 88),(R Z5222 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2139,(R (R Z7018 u70 70) u104 104),Z2139,Z2139⟩,(R Z3015 u106 106),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨Z153,Z4823,Z153,Z153⟩,⟨(R Z1471 u30 30),(R Z5735 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u38 Z2353 38),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u94 Z3222 94)⟩,⟨⟨Z466,(R (R Z4963 u12 12) u76 76),Z466,Z466⟩,⟨Z1815,(R Z6682 u118 118),Z1815,Z1815⟩,⟨(R u49 Z2546 49),(R Z7645 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨(R u79 Z750 79),(R (R Z5052 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1942 38),Z6882,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),(R Z7813 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩,⟨⟨Z1265,(R Z5267 u84 84),Z1265,Z1265⟩,⟨Z2155,(R (R (R Z7038 u18 18) u82 82) u85 85),Z2155,Z2155⟩,(R u127 Z3062 127),Z4138⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1545 94),Z5780,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2377,(R (R Z7249 u18 18) u82 82),Z2377,Z2377⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4981 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1832,(R (R Z6751 u18 18) u82 82),Z1832,Z1832⟩,⟨(R u113 Z2634 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5104,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2031 38),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2932 49),(R Z7835 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩,⟨⟨(R u94 Z1315 94),(R Z5307 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2238,Z7114,Z2238,Z2238⟩,Z3101,(R Z4658 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4755,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,Z5543,Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u106 106),Z7162,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4908 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1649 88),(R Z5849 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2477,(R (R (R Z7273 u18 18) u82 82) u104 104),Z2477,Z2477⟩,(R u127 Z3297 127)⟩,⟨⟨Z669,(R (R Z5011 u12 12) u76 76),Z669,Z669⟩,⟨(R Z1867 u104 104),Z6843,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2690,(R (R Z7752 u104 104) u118 118),Z2690,Z2690⟩,Z3620⟩,⟨⟨Z990,(R Z5165 u106 106),Z990,Z990⟩,⟨Z2084,(R Z6997 u70 70),Z2084,Z2084⟩,Z2988,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4802,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1418 u12 12),(R Z5601 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2340,(R (R Z7185 u18 18) u82 82),Z2340,Z2340⟩,Z3198⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z6207 u18 18) u82 82) u104 104),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3355⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1930 38),(R Z6866 u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2811 63),(R Z7778 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5227 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2143,(R Z7022 u70 70),Z2143,Z2143⟩,(R u63 Z3024 63),(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4842 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u94 Z1483 94),Z5747,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u38 Z2357 38),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z482 u12 12),(R (R Z4967 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1820,(R Z6722 u70 70),Z1820,Z1820⟩,⟨(R u113 Z2570 113),Z7649,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),(R Z5059 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1948 38),(R (R Z6894 u70 70) u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2871,(R Z7820 u104 104),Z2871,Z2871⟩,Z3764⟩,⟨⟨Z1282,(R Z5274 u84 84),Z1282,Z1282⟩,⟨Z2189,(R (R Z7044 u18 18) u82 82),Z2189,Z2189⟩,Z3085,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4867,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5785,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7253 u18 18) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4989 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1836,(R (R Z6756 u18 18) u82 82),Z1836,Z1836⟩,⟨Z2647,Z7677,Z2647,Z2647⟩,Z3560⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5127,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2035,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z2035,Z2035⟩,⟨(R u113 Z2947 113),(R Z7844 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨(R u94 Z1326 94),Z5461,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2243,Z7131,Z2243,Z2243⟩,Z3108,(R (R Z4736 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4741 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1343,Z5503,Z1343,Z1343⟩,⟨Z2250,Z7136,Z2250,Z2250⟩,Z3114⟩,⟨⟨(R u15 Z308 15),(R Z4885 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1847,(R (R (R Z6762 u18 18) u82 82) u118 118),Z1847,Z1847⟩,⟨Z2666,(R Z7734 u104 104),Z2666,Z2666⟩,Z3581⟩,⟨⟨Z941,(R Z5141 u106 106),Z941,Z941⟩,⟨Z2040,(R Z6973 u70 70),Z2040,Z2040⟩,(R u113 Z2958 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4766,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R Z5559 u106 106),Z1394,Z1394⟩,⟨Z2295,(R Z7170 u118 118),Z2295,Z2295⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z4916 u12 12) u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u104 104),(R (R Z7278 u18 18) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3317⟩,⟨⟨(R Z694 u30 30),(R (R Z5018 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1911,Z6850,Z1911,Z1911⟩,⟨(R Z2698 u84 84),Z7758,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3647⟩,⟨⟨(R Z1046 u22 22),Z5183,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),(R Z7006 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z2995,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1442 u84 84),(R Z5710 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2345,(R (R (R (R Z7195 u18 18) u82 82) u85 85) u104 104),Z2345,Z2345⟩,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1797,(R Z6286 u118 118),Z1797,Z1797⟩,⟨(R u113 Z2534 113),(R Z7431 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u79 Z742 79),(R (R Z5044 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1935 38),Z6871,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2837 127),Z7788,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3732⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5240 u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2148,(R (R Z7029 u70 70) u118 118),Z2148,Z2148⟩,(R u127 Z3045 127),(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4853,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5765,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u38 Z2362 38),(R (R Z7232 u18 18) u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4973 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1825,(R (R Z6731 u18 18) u82 82),Z1825,Z1825⟩,⟨(R u49 Z2610 49),(R Z7658 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨(R u15 Z767 15),(R Z5069 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),Z2015,Z2015⟩,⟨(R Z2885 u24 24),(R Z7826 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3799⟩,⟨⟨Z1288,(R Z5289 u84 84),Z1288,Z1288⟩,⟨Z2218,(R (R Z7050 u18 18) u82 82),Z2218,Z2218⟩,Z3093,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4746 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨Z2259,(R Z7155 u104 104),Z2259,Z2259⟩,Z3118⟩,⟨⟨(R u79 Z331 79),Z4899,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5834,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7264 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5004 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1854,(R Z6822 u104 104),Z1854,Z1854⟩,⟨Z2671,(R Z7739 u118 118),Z2671,Z2671⟩,Z3613⟩,⟨⟨(R Z965 u84 84),Z5146,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2044 38),(R Z6977 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2971,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4774 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1399,(R Z5568 u106 106),Z1399,Z1399⟩,⟨Z2326,(R (R Z7175 u18 18) u82 82),Z2326,Z2326⟩,(R u127 Z3164 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z4920 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u38 Z1723 38),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2505 u104 104),(R (R Z7282 u18 18) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3323⟩,⟨⟨(R u94 Z703 94),(R (R Z5030 u12 12) u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1920 u102 102),Z6855,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z7763,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3672⟩,⟨⟨Z1142,(R Z5208 u84 84),Z1142,Z1142⟩,⟨Z2135,(R (R Z7014 u70 70) u118 118),Z2135,Z2135⟩,(R Z3012 u106 106),(R (R (R Z4054 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4819 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,⟨(R u38 Z2350 38),(R (R Z7215 u18 18) u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3215⟩,⟨⟨(R u65 Z452 65),(R (R Z4955 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1812,(R Z6634 u104 104),Z1812,Z1812⟩,⟨Z2541,(R Z7632 u118 118),Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u79 Z747 79),(R (R Z5049 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1939 38),(R Z6876 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2847 127),(R Z7798 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨Z1259,(R (R Z5261 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2152,(R Z7035 u70 70),Z2152,Z2152⟩,(R u127 Z3056 127),(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5771 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u38 Z2366 38),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4978 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1829,Z6745,Z1829,Z1829⟩,⟨(R u113 Z2624 113),(R Z7668 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3519⟩,⟨⟨(R u79 Z793 79),Z5088,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z6908 u18 18) u70 70) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z7831 u104 104),Z2912,Z2912⟩,Z3827⟩,⟨⟨Z1304,(R (R Z5295 u84 84) u106 106),Z1304,Z1304⟩,⟨Z2229,(R Z7111 u104 104),Z2229,Z2229⟩,Z3097,(R Z4561 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4750 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,Z5538,Z1381,Z1381⟩,⟨Z2274,Z7159,Z2274,Z2274⟩,Z3122⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1645 94),(R Z5843 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2465,(R (R Z7269 u18 18) u82 82),Z2465,Z2465⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5008 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1864,Z6839,Z1864,Z1864⟩,⟨Z2684,(R Z7749 u104 104),Z2684,Z2684⟩,Z3617⟩,⟨⟨Z978,Z5154,Z978,Z978⟩,⟨Z2048,(R Z6993 u70 70),Z2048,Z2048⟩,Z2979,Z3876⟩⟩,⟨⟨⟨Z88,(R Z4780 u84 84),Z88,Z88⟩,⟨Z1407,Z5581,Z1407,Z1407⟩,⟨Z2330,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2330,Z2330⟩,Z3177⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6082 u70 70),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2524 49),(R (R Z7286 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u94 Z716 94),(R (R Z5035 u12 12) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1927 38),(R Z6863 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2767 38),(R Z7768 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3686⟩,⟨⟨(R u88 Z1165 88),(R Z5223 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2140,(R (R Z7019 u70 70) u104 104),Z2140,Z2140⟩,(R Z3016 u106 106),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4825,Z160,Z160⟩,⟨Z1473,(R Z5737 u106 106),Z1473,Z1473⟩,⟨Z2354,(R (R Z7222 u18 18) u82 82),Z2354,Z2354⟩,(R Z3224 u118 118)⟩,⟨⟨Z478,(R (R Z4964 u12 12) u76 76),Z478,Z478⟩,⟨Z1817,(R (R (R Z6714 u18 18) u70 70) u82 82),Z1817,Z1817⟩,⟨(R u49 Z2547 49),Z7646,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩,⟨⟨(R u79 Z751 79),(R (R Z5053 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1943 38),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,(R Z7815 u118 118),Z2855,Z2855⟩,Z3761⟩,⟨⟨Z1268,(R Z5269 u84 84),Z1268,Z1268⟩,⟨Z2156,(R (R Z7040 u18 18) u82 82),Z2156,Z2156⟩,(R u127 Z3063 127),Z4182⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4864,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5782,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2378,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2378,Z2378⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1833,(R (R Z6752 u18 18) u82 82),Z1833,Z1833⟩,⟨(R u113 Z2635 113),(R Z7672 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5105,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2032 38),(R (R (R Z6912 u18 18) u70 70) u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),Z7836,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩,⟨⟨Z1317,(R Z5309 u84 84),Z1317,Z1317⟩,⟨Z2240,(R Z7116 u118 118),Z2240,Z2240⟩,Z3105,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1389,(R Z5544 u106 106),Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u106 106),Z7163,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3128 63)⟩,⟨⟨Z349,(R (R Z4910 u12 12) u76 76),Z349,Z349⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R (R (R Z7274 u18 18) u82 82) u104 104),Z2478,Z2478⟩,(R u127 Z3298 127)⟩,⟨⟨Z671,(R (R Z5013 u12 12) u76 76),Z671,Z671⟩,⟨(R Z1869 u104 104),Z6844,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2694,(R Z7753 u104 104),Z2694,Z2694⟩,Z3639⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z5173 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2107,(R Z6998 u70 70),Z2107,Z2107⟩,Z2989,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4805,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1424,(R Z5634 u106 106),Z1424,Z1424⟩,⟨Z2341,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2341,Z2341⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1787,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1787,Z1787⟩,⟨(R u113 Z2529 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R (R Z6867 u104 104) u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2814 63),(R Z7779 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5228 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2144,(R Z7024 u70 70),Z2144,Z2144⟩,(R u63 Z3025 63),(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4846,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1492,Z5750,Z1492,Z1492⟩,⟨Z2358,(R (R Z7228 u18 18) u82 82),Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z483 u12 12),(R (R Z4968 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1821,(R Z6726 u70 70),Z1821,Z1821⟩,⟨(R u113 Z2575 113),(R Z7650 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨(R u15 Z760 15),(R Z5061 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z6896 u70 70),Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R Z7822 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3773⟩,⟨⟨Z1283,(R Z5275 u84 84),Z1283,Z1283⟩,⟨Z2191,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2191,Z2191⟩,Z3086,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4876 u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5786,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),(R (R Z7254 u18 18) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z4990 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1837,(R (R (R Z6757 u18 18) u82 82) u104 104),Z1837,Z1837⟩,⟨Z2656,(R Z7680 u118 118),Z2656,Z2656⟩,Z3561⟩,⟨⟨Z917,Z5135,Z917,Z917⟩,⟨Z2036,(R (R (R Z6916 u18 18) u70 70) u82 82),Z2036,Z2036⟩,⟨(R u113 Z2952 113),Z7845,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨(R u94 Z1327 94),Z5462,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2244,Z7132,Z2244,Z2244⟩,Z3109,(R (R Z4737 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24082 ok24082)
