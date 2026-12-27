import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s34309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 9003074058645175894072) (lf 57349)) (node (lf 99517413531813) (lf 13691805772) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 9298113863140357341214) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 1107970729880502284) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 1335440) (lf 11342520455) (lf 11342520455)) (node (lf 15771984011) (lf 112161461502028) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 95669054717996) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 1071953478740197424) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908618) (lf 95668787241006) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751766697) (lf 711654508266242076) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304852) (lf 117659421818926) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140753999085758) (lf 9002749775282748817420) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12282224791) (lf 954862087988478004) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 7896125303430559924288) (lf 8389369933) (lf 8389369933)) (node (lf 3375405) (lf 140749836845088) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3342703) (lf 134155988795496) (lf 1335443)) (node (lf 56628540203047) (lf 14227767363) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 95668786544686) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 738675560972320788) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 864776894858919964) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 900815592649981998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 7527136367765052981292) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664461525) (lf 2097275) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936845489248256140) (lf 138549740404803) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 105565196386356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3416479) (lf 108861181181966) (lf 3416479) (lf 3416479))) (node (node (lf 101165137297544) (lf 864791194952532022) (lf 101165137297544) (lf 101165137297544)) (node (lf 12416622761) (lf 6641602572536254922782) (lf 12416622761) (lf 12416622761)) (node (lf 6510338079) (lf 13422411848) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 140753326932000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 738671712145571973) (lf 3506557) (lf 1153055660864077932) (lf 738671712145571973)) (node (lf 8486285992611741450374) (lf 16912769148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1135007172930797622) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 1107970730551590934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 92369916772382) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 954863186225037366) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 116559775957036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 7305586267904576503816) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 954870334929666092) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 6715425576528734748700) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843401) (lf 9298122882434240004148) (lf 1843401) (lf 1843401)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873428) (lf 107215269249088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 9297942726354516951070) (lf 1548459) (lf 1548459)) (node (lf 1585320401323032608) (lf 138552156323916) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162439) (lf 17181229094) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 100065222246435) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 774706006990356510) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466154191170060422) (lf 1135019267558703180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 86866653634590) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 116557896908878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734800) (lf 864786791201767470) (lf 123159329734800) (lf 123159329734800)) (node (lf 14020088513050138345532) (lf 127552476479496) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117110136283269) (lf 1008901980485435427) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 7896071240443822080028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 12214452278) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 1071947978161569824) (lf 3408159) (lf 3408159))) (node (node (lf 53328528793629) (lf 109962102161480) (lf 53328528793629) (lf 53328528793629)) (node (lf 8389107765) (lf 7822284265248361283614) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 138553498501216) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 1153035865627951152) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 129755660517446) (lf 1106053)) (node (lf 125906229469349) (lf 117653516173379) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 738675560569667598) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 138548129792067) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 138549740568700) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 1071957876786708536) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015053) (lf 100066833752118) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912544936) (lf 9297870667660967264284) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916693) (lf 7084369478396991160372) (lf 14295916693) (lf 14295916693)) (node (lf 17249050849) (lf 17181016076) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 963869282075697204) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 9298167905236374257692) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 12885540928) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 15838576672) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3375481) (lf 17181802604) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1135023667417153620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 864790095776448564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 85222217744406) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 918841536836894748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1135002773273673774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990906280989769868) (lf 105564659515436) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135041812513980596) (lf 1107994370387132486) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 810742494416699427) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 7822194192156302082076) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 9298059832039456702516) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 9002902898769591320590) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 1008906383028650038) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 774706002561171486) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 117661166649416) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 8707691955289546227748) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 107212853870620) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 92369446895644) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 963875884648546368) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 96767425511456) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 878296495940796446) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 900825488254632000) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 123156845821996) (lf 1712209) (lf 1712209)) (node (lf 7986913337) (lf 1098953083653980168) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147925139) (lf 11543273516) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 7896017197248293535772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 7527136373262611120182) (lf 761931) (lf 761931)) (node (lf 3178773) (lf 114359276273686) (lf 3178773) (lf 3178773))) (node (node (lf 18144022421519) (lf 963875879145439267) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564827) (lf 810734799580200990) (lf 1564827) (lf 1564827)) (node (lf 17248821469) (lf 14362001486) (lf 17248821469) (lf 17248821469)) (node (lf 3375437) (lf 7674674293757002055728) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 105562780491840) (lf 13355901063) (lf 13355901063)) (node (lf 8560081976655523119240) (lf 900806796556959774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453641) (lf 1008922876038611028) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 11141341222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 963857187447791646) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 14228258900) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 109962840309806) (lf 5839167571) (lf 5839167571)) (node (lf 141304224653501) (lf 135249057988616) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47830836371475) (lf 11677319203) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407757334) (lf 9298059818845317169180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 9298113876334496874550) (lf 1728715) (lf 1728715)) (node (lf 3244321) (lf 936845484885409824) (lf 3244321) (lf 3244321))) (node (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 109961766567966) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 792718755695558664) (lf 1925315) (lf 1925315)) (node (lf 3539285) (lf 1153055656837546032) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 17181491270) (lf 1597573)) (node (lf 125906229436549) (lf 1335374) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 864785697729937452) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 10403037198) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342585993) (lf 107213659275292) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 864785696119324716) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 98967589650476) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007157) (lf 15570526312) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559503) (lf 112163273637964) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446778294416) (lf 864783497901375516) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364884) (lf 8264961099116549947444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304157438144) (lf 747675606019473422) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 864783498035593246) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 9298113881832055013440) (lf 16980353237) (lf 16980353237)) (node (lf 3244337) (lf 2097184) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 9002947965552190685254) (lf 2483134469)) (node (lf 127005338443943) (lf 14362001475) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208974138999439392) (lf 1008905283852566580) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577781927) (lf 828747553654112278) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 954870333855924252) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349391) (lf 98965710815284) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472298815628) (lf 7822338316140471222316) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2023543) (lf 1108013062084804712) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255893) (lf 9298077846437966217268) (lf 15101255893) (lf 15101255893)) (node (lf 3260681) (lf 7674674278363839266836) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 9297933719155262193694) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 954875276826361932) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 11275624592) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289447) (lf 819740903752515612) (lf 128104984289447) (lf 128104984289447)) (node (lf 47834057990151) (lf 918844286421270600) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 114359611818016) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 810734798842003486) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 1008911879311720512) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 7379517380278345973806) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716105818168) (lf 7305658325498614562824) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10537312389) (lf 1135014320024813612) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 819740899323330588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 9298023804341949300790) (lf 778315) (lf 778315)) (node (lf 3277079) (lf 747687700647411744) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550798350) (lf 1008913531800387648) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 855787295240175770) (lf 7527091324072197799966) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843843) (lf 16912449614) (lf 843843) (lf 843843)) (node (lf 3490125) (lf 114361021104176) (lf 3490125) (lf 3490125)))) (node (node (node (lf 145136138895364) (lf 10939924558) (lf 145136138895364) (lf 145136138895364)) (node (lf 1400875) (lf 1008893187614048286) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 14362673238) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 1071947981182058534) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (node (lf 167130062790702) (lf 1135030261064368224) (lf 167130062790702) (lf 167130062790702)) (node (lf 16309215443) (lf 963865983540903982) (lf 16309215443) (lf 16309215443)) (node (lf 1153060608667254972) (lf 8781587002582412951560) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 47832447049751) (lf 1135002774548742190) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 9298077833243826683932) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9298167919530025418806) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 1107982273275625504) (lf 3309861) (lf 3309861))) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 698140415009931276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473751) (lf 134152767569976) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 134154378182736) (lf 1597575)) (node (lf 8412526037914533249156) (lf 963886874261880899) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 11544100908) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 1044920335231418382) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 954857688666898476) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688531386380) (lf 7822239236948668891180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852433461) (lf 16375570548) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 123158389915744) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170899) (lf 1008898685977493532) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 7527136372163099492404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 1071934784021987342) (lf 3227907) (lf 3227907))) (node (node (lf 1515671) (lf 1135006073083625524) (lf 1515671) (lf 1515671)) (node (lf 12953526455) (lf 963862689837924382) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 138551351017536) (lf 16980353181) (lf 16980353181)) (node (lf 3424565) (lf 1071971067906097184) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 9003074071839315427408) (lf 11074084997)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 900819992307105846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 936833944711200790) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112709673787531) (lf 10940022812) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060943) (lf 1135006071808557108) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 963864884029276204) (lf 44535523106831) (lf 44535523106831)) (node (lf 13798700558169410289718) (lf 140753864188020) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1220629) (lf 864785690951942188) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 783712102304301084) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761481) (lf 7896161325630509187124) (lf 1761481) (lf 1761481)) (node (lf 3522827) (lf 8707800032884510294036) (lf 3522827) (lf 3522827))) (node (node (lf 85837127663781805736280076) (lf 1135014320695902262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1007667) (lf 783713201815928862) (lf 1007667) (lf 1007667)) (node (lf 12986944728738600452128) (lf 9298113888429124780108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473729) (lf 7674674288259443916838) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 95668451541038) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 954848892573876252) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 13423149128) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478765) (lf 828752501791981604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980976582794) (lf 878307491057238046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 13422952520) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 100067235512366) (lf 123709085524113) (lf 123709085524113)) (node (lf 2072701) (lf 7674674271766769500168) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 864786796906020910) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508519) (lf 9297978754052024352796) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 7896125297933001785398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 140748494503968) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459926) (lf 1135012670153392192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 100066161770526) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 138552693194836) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 7674737344151785357360) (lf 3457359) (lf 3457359)))) (node (node (node (lf 145140366778372) (lf 123156242235488) (lf 145140366778372) (lf 145140366778372)) (node (lf 11611234443) (lf 95668787085358) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 16912810108) (lf 15638077641) (lf 15638077641)) (node (lf 13503516619794991923246) (lf 11812429872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 6420178592157042720796) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135158293) (lf 8265096203806836424750) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001663) (lf 828739301008474124) (lf 17249001663) (lf 17249001663))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 135801968320663) (lf 1134992876326469660) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 109964048269376) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 936849882931986464) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 1008918473160097859) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 963857187447881758) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 891797947766325260) (lf 7047258149) (lf 7047258149)) (node (lf 3440987) (lf 8707800052675719594040) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 1153051259327840312) (lf 90119)) (node (lf 95119098552453) (lf 1135019264605519939) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 140747891376140) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 1179715) (lf 110512261111943) (lf 110512261111943)) (node (lf 8633859947400709554314) (lf 11275468878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 6715425585324827770924) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 1107982275759226928) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 107214062026798) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318390276241) (lf 7822131141761518780444) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879316) (lf 123156980039726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753998954686) (lf 9002803818478277361676) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 14429708439) (lf 954862082686738484) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 112163071557696) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 13288128544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3482023) (lf 17181769832) (lf 1597587)) (node (lf 10846928735012479320070) (lf 14228676692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738221944865) (lf 954858789789138990) (lf 35738221944865) (lf 35738221944865)) (node (lf 16577798375) (lf 747682760227078164) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 878307490923020316) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 918829991159496750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 864785691690139692) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664461493) (lf 936857584546742342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 936845489248256136) (lf 138551552704636) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 16577650899) (lf 9298023803242437673012) (lf 16577650899) (lf 16577650899)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 918834390481076278) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 6715389548831227346974) (lf 12953526441) (lf 12953526441)) (node (lf 6376054863) (lf 1135017065582280776) (lf 6376054863) (lf 6376054863)) (node (lf 3408183) (lf 140753461166112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 16912449603) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 900825489865244736) (lf 614467) (lf 614467)) (node (lf 1049465172316979368) (lf 140747891458070) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112709673787525) (lf 107213659291678) (lf 112709673787525) (lf 112709673787525)) (node (lf 91276186993368266130636814) (lf 1008906381753581622) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364581849158054887438) (lf 9298113870836938735660) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577650871) (lf 7674521149379438624776) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 963864889196724268) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 7084360458003596869660) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159665344712) (lf 123157382692916) (lf 123159665344712) (lf 123159665344712)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 954868685058244672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 6715425577628246376478) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 14227767374) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 8781587019075087368230) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 100066498052150) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 783713206245113886) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575395639430) (lf 117659019165774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794827) (lf 107212987547678) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781505959783715651726) (lf 1179726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329702032) (lf 7822284274044454305838) (lf 123159329702032) (lf 123159329702032)) (node (lf 114852565098911132447113276) (lf 129751499767816) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822230220957683957892) (lf 1008901984982138926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 105563585773596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 1135007169977630774) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 140748628738080) (lf 3440927) (lf 3440927))) (node (node (lf 53330676293663) (lf 109956397858883) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094009373) (lf 7896071241543333707806) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 1269883) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 9003074054247129382960) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 130855172161606) (lf 1138821)) (node (lf 99517413499013) (lf 117660831105102) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9298167906335885885470) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 734173611149213724) (lf 11342520453) (lf 11342520453)) (node (lf 26941055082509) (lf 783720902826508332) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 810742496161595436) (lf 13758980235) (lf 13758980235)) (node (lf 16577880243) (lf 13288824902) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059469) (lf 105564391891008) (lf 114908697059469) (lf 114908697059469)) (node (lf 797232803100295312) (lf 774711505353801756) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482325) (lf 7379517383576880857140) (lf 16443482325) (lf 16443482325)) (node (lf 17249050817) (lf 8707800028486463782924) (lf 17249050817) (lf 17249050817))) (node (node (lf 100615985488019) (lf 1008905283517022260) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 138548935098396) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1135012667535769664) (lf 16980386013) (lf 16980386013)) (node (lf 3359023) (lf 15972810784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 17181818990) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1008923977362178134) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568160) (lf 900818892795478068) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 738675561106538518) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 85767142006812) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 864790094165835828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 9298023798844391161900) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135041812513849524) (lf 1044949473161969744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5570207763) (lf 810742501865848876) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 7822338320538517733428) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 8781587005880947834894) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1008913531129298998) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 7822194193255813709854) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 9298122893429356281928) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 89620802043934) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 774704907478728732) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 1008911880922333248) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1269792) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221931) (lf 918839886764146752) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523156041) (lf 9298167914032467279916) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986815033) (lf 140746615422984) (lf 7986815033) (lf 7986815033))) (node (node (lf 14295408787) (lf 13087637548) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 98966515908636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 864791189248278582) (lf 1007709) (lf 1007709)) (node (lf 3277077) (lf 127553416003606) (lf 3277077) (lf 3277077))) (node (node (lf 52229017165847) (lf 963875884313002048) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466539) (lf 7822230222052832739358) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 1135024762163740750) (lf 17248821457) (lf 17248821457)) (node (lf 3391821) (lf 8707691961886615994416) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 107215269789760) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 918821195066474526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 14228455508) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598604) (lf 891803996086911014) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961593105863866925062) (lf 1008895937332641822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 1135023663994601556) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 9298059828740921819182) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609204256988) (lf 17180983304) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 47832446984211) (lf 11678277678) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669491) (lf 7822338307344378200092) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 117659958689846) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 1062946276330831904) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 1135017065582231619) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 9298059819944828796958) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 10402988040) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 108863999754296) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 127557308317776) (lf 1138823)) (node (lf 6641602578041397330052) (lf 639043) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 918828893258481708) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 9530466318) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 878296495806578716) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651620) (lf 900814493138354220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389566579) (lf 15838961772) (lf 8389566579) (lf 8389566579))) (node (node (lf 97316510998665) (lf 116559508168788) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 900812294920405020) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 100067638165556) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 792711602964267022) (lf 3162371) (lf 3162371))) (node (node (lf 12416376981) (lf 12080930868) (lf 12416376981) (lf 12416376981)) (node (lf 101717107974313) (lf 900812295054622750) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832803997) (lf 117660629778496) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 140750776483872) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9076734941847163109446) (lf 2483200005)) (node (lf 100616656707719) (lf 1135024762163740739) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 12080971828) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 10403102742) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 963856087936163868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 954862086713409588) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 7896125292435443646508) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986896951) (lf 140753058881640) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 819749694678155308) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 6715398554930970476572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 963869282075787316) (lf 14430150857) (lf 14430150857)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 13087719478) (lf 18143888187405) (lf 18143888187405)) (node (lf 516123) (lf 6715398556030482104350) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 13690847308) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 1153051257985663012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 94567664025635) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 864776900026302492) (lf 128105521160359) (lf 128105521160359)) (node (lf 98530627489893313900199942) (lf 109962437705800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 130852286480416) (lf 16040943787) (lf 16040943787))) (node (node (lf 6346382602072256233604) (lf 819744752982736926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 12886081600) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791076940) (lf 7822239238048180518958) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 206716105719864) (lf 7674593206973476683784) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12147990677) (lf 810743601377476654) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 7822239228152575868956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007711) (lf 109963377180726) (lf 1007711) (lf 1007711)) (node (lf 3375389) (lf 792723697592205344) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 819741998834958366) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539277) (lf 127555160834096) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1188989884648439812) (lf 9664315459) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154485291) (lf 10604380190) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1135024765116842070) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 1107976778201088038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387271) (lf 10603749406) (lf 96216999387271) (lf 96216999387271)) (node (lf 167130062790700) (lf 16912613500) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430134419) (lf 1008901980485697582) (lf 14430134419) (lf 14430134419)) (node (lf 1139544861982818492) (lf 9002947931467330224136) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10256777044239291965458) (lf 819754099167117364) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 135801968418983) (lf 954848888547295260) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 138550679928886) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 140749299908640) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 112160789856286) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 738675560435449868) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 17181376568) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 135253889826896) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1135001675372658732) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1071941932995690510) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 878300893853155356) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125901) (lf 11543904300) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 7896026213243641315372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329169461) (lf 16510050422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 792713258540826760) (lf 1376419) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 11275567132) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 7822284277342989189172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3260675) (lf 7674593210272011567118) (lf 3260675) (lf 3260675))) (node (node (lf 1220745) (lf 1135006070465912884) (lf 1220745) (lf 1220745)) (node (lf 12416639145) (lf 1008898686111711262) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 112163608428616) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 1098992666072973344) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 1153051260938453072) (lf 10000375941)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 954863187835650102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108474212521) (lf 1044920335768289302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 864791193677463606) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 11543363628) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880279) (lf 81372987424776) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 878307491996762156) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 7822203199355556839452) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101239497) (lf 116560312827956) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 1153051256911921172) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663780156267462668) (lf 918839882200670272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 7822203200455068467230) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348640) (lf 117661435084876) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 108862791794726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 107214061830190) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 1008892088102420508) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 1135017068535447624) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792233005) (lf 11007123492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 918821190502998046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 954875280852942924) (lf 131404458745999) (lf 131404458745999)) (node (lf 123159329734856) (lf 9297978763947629002798) (lf 123159329734856) (lf 123159329734856)) (node (lf 14020088513050675347548) (lf 9002839845076273135624) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295670933) (lf 918829992434565166) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508503) (lf 7527136358968959959068) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 112162400469046) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 792724797103849504) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459918) (lf 1135012667535679552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 9297978755151535980574) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 123159664394326) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 8781587024572645507120) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9731907719) (lf 123154966773827) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 100066833596470) (lf 15772000427) (lf 15772000427)) (node (lf 14027399305) (lf 7084333445201925619756) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 891809493645049904) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 1135014319085289502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783081) (lf 6641539521041959993372) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531287651155091538) (lf 116559910174766) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17248936159) (lf 9395503116) (lf 17248936159) (lf 17248936159))) (node (node (lf 12282159251) (lf 918833285130903604) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 9298059838636526469184) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 1062950674377408544) (lf 3260711) (lf 3260711))) (node (node (lf 10773348927599370608674) (lf 1008918479804039244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091037) (lf 10603839518) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1044920335097200652) (lf 7852630117) (lf 7852630117)) (node (lf 3473755) (lf 8781587028970692018232) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 114362497499206) (lf 155655)) (node (lf 125905692598437) (lf 1135019269370642508) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 698140415144149006) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907717) (lf 1597584) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 123156577779808) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 7084360466799689891884) (lf 7181295691) (lf 7181295691)) (node (lf 16443662547) (lf 12349300792) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 98967322124340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766673) (lf 8264852999531353325596) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287651155091476) (lf 9298167915131978907694) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 140753462083774) (lf 8707691942095406694412) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12282159239) (lf 954870335466537012) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9298122869240100470812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 9298077853035035983936) (lf 8389369885) (lf 8389369885)) (node (lf 3440941) (lf 13959299104) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 1135023665269669972) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35737953509409) (lf 11678318638) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257863) (lf 10403086356) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 900805692213452828) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 95667175931950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664330421) (lf 1044943975603830854) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936845489248239752) (lf 783720904101576748) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 7527046286976412385308) (lf 31339638579237) (lf 31339638579237)) (node (lf 14967038151) (lf 7822320306140008218676) (lf 14967038151) (lf 14967038151)) (node (lf 3482023) (lf 134149948997646) (lf 3482023) (lf 3482023))) (node (node (lf 237595) (lf 918834384642531382) (lf 237595) (lf 237595)) (node (lf 864792845495992488) (lf 7084324430306089467934) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054815) (lf 116561655005256) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 140753863868448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 918839888374759488) (lf 680003) (lf 680003)) (node (lf 128108541313192) (lf 90170355646496) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95118293082253) (lf 774708756708950046) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 12214992950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 117659287601196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1112522164304265398) (lf 828737101985218568) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182981059645083369476) (lf 1008900880973979692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702859460773) (lf 810733700068573212) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 138550545711156) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 7674674279463350894614) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 7084360459103108497438) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1135023662652096590) (lf 17248821471) (lf 17248821471)) (node (lf 3293511) (lf 9002947947960004640806) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 100065222352950) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 810734804009386014) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1376334) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 792724804284579878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750407) (lf 954849988058832926) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959783715618958) (lf 138548129792078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229187940496) (lf 105564793733166) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141304224719085) (lf 130851011411976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 1008901980485607470) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 7896161326730020814902) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 828759092217905184) (lf 3473695) (lf 3473695))) (node (node (lf 53330676293661) (lf 109964249645128) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389107757) (lf 105563719991326) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 130852286586990) (lf 1892515) (lf 1892515)) (node (lf 3473749) (lf 1153051258790969392) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 134153707094086) (lf 1204357)) (node (lf 125906229502117) (lf 123156241842254) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 138549069316126) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 792718756098211854) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 878288799225069596) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416805) (lf 810742500590780460) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 7822230229749414133804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16309182643) (lf 13288562758) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316511015049) (lf 107215269986368) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912544912) (lf 783718704608559132) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803989) (lf 819754093462863924) (lf 14832803989) (lf 14832803989)) (node (lf 17248821441) (lf 1153035863212032012) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488007) (lf 1008905279020490804) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 774711505488019486) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 7896161332227578953792) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 16375513120) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 17181868148) (lf 2483101701)) (node (lf 100617059377319) (lf 14362001443) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779502624) (lf 918833291304992820) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911015) (lf 747682760361295894) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 107212853329948) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 900818891184865332) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 109962706092076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1103514964915290292) (lf 1071971070926241872) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 7896125296833490157620) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 9002947934765865107470) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 12214255651) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 7895981169550786134046) (lf 1007677) (lf 1007677)) (node (lf 1827031) (lf 123158724870216) (lf 1827031) (lf 1827031)) (node (lf 3391803) (lf 114360215797796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 86871082819614) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 783712106733486108) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 12886278208) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1007648) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 878297595452440606) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524477583) (lf 105562780581952) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 138550008840236) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852597305) (lf 90169080578056) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339626131) (lf 1135001672419213347) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 7084369465202851627036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 8265006136212335362102) (lf 761883) (lf 761883)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 86441664234464075638292494) (lf 1008911880586788928) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 15033172046) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440973) (lf 1153022671488221232) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7305658333200028598407) (lf 112159850332227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 86871082909726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 1135023665605214292) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 936839992360697894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365067) (lf 1008893184392585246) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 14362476630) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 1153060609204256956) (lf 7674737322161552801800) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 30238650327047) (lf 11677491246) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505339063) (lf 7896125283639350624284) (lf 135802505339063) (lf 135802505339063)) (node (lf 1663131) (lf 9298122883533751631926) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 1071953475719790624) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 112163272900684) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 918821190637289502) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 698136016963354636) (lf 1990851) (lf 1990851)) (node (lf 3408215) (lf 114361557975096) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 129756331606096) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1597518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 94569274916908) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 891797947900542990) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 783715955829489692) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307651596) (lf 918828891647868972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285802504266) (lf 7084369473998944649260) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8389566549) (lf 15973179502) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697043081) (lf 117659019796566) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 918826693429919772) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 9297978767246163886132) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 9529720846) (lf 3195139) (lf 3195139))) (node (node (lf 1237141) (lf 12080144436) (lf 1237141) (lf 1237141)) (node (lf 12416639157) (lf 918826693564137502) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 9298122889031309770816) (lf 16980353229) (lf 16980353229)) (node (lf 3375413) (lf 1044949469739221024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9076843028238220197958) (lf 9463472261)) (node (lf 127005875314855) (lf 1135024766928781398) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305118384) (lf 1135006073419169844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 10067337238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 1008895937198424092) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189316623) (lf 1008905282241953844) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 112161729380396) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798647) (lf 1099008061853302892) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 878301994438541356) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761493) (lf 12080234548) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 114359142055956) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1007679) (lf 7084333437505344225310) (lf 1007679) (lf 1007679)) (node (lf 53332555735073) (lf 7896161338824648720460) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 1153055656032239652) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 94568939913260) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 900805697045331996) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 954873083440300104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 17181138976) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7526974222789667537028) (lf 864780749256523806) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 1135012668878323776) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 7896026214343152943150) (lf 114912724066449) (lf 114912724066449)) (node (lf 206715971502136) (lf 96766150443016) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 14295474325) (lf 878300895061114926) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 918834384776822838) (lf 680011) (lf 680011)) (node (lf 3391773) (lf 1062939679260966944) (lf 3391773) (lf 3391773))) (node (node (lf 855771350710796430) (lf 12885450816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 7822239229252087496734) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 134152230699056) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989884648439812) (lf 13087408206) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7181033515) (lf 1134993977180651550) (lf 7181033515) (lf 7181033515)) (node (lf 13490512009) (lf 15033761888) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413527748780) (lf 140748629696550) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526761) (lf 756691609286066204) (lf 97318524526761) (lf 97318524526761)) (node (lf 8929188018558074372242) (lf 11677581358) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001711) (lf 9003074032256896827400) (lf 17249001711) (lf 17249001711))) (node (node (lf 10256777044238822162438) (lf 864790095440904244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 963856087936253980) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 7822320312737077985344) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 12348489760) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 9298077834343338311710) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 747682759690207244) (lf 7315726437) (lf 7315726437)) (node (lf 3359067) (lf 7674737348549831868472) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 17181573200) (lf 1335435)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 900815594260594734) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 1107970730014720014) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 878301993364799516) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304007577741) (lf 1135001673762045996) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153036) (lf 100067101294636) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664576213) (lf 2097179) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936828446616682632) (lf 1597608) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 1134999475544096796) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 7896071253637961613364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 7674638246268285353998) (lf 3293443) (lf 3293443))) (node (node (lf 1515669) (lf 1135014320561684532) (lf 1515669) (lf 1515669)) (node (lf 106115288703145) (lf 11275583518) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338135) (lf 954873077803106376) (lf 6510338135) (lf 6510338135)) (node (lf 3506485) (lf 140751447654432) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 9076870055333542608976) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 1135030262339436640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231119024) (lf 1008906383364194358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108541542600) (lf 1071941933532561430) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049810471) (lf 918834389206007862) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1135001672419491884) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880247) (lf 6124994647185017716744) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 900814494413422636) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 7895990175650529263644) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843413) (lf 8265105214304626065460) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 1098960780235374614) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 918841539252813888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 9298122895628379537484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522881) (lf 114360350015526) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 98966986424372) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 10470162460) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 954875282463555660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429720636300764741676) (lf 891802896575283236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980976582788) (lf 918841536971112478) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7010555477762724118670) (lf 13691387980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1008921229187940496) (lf 7379562416274619760686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14020088513050675347516) (lf 108860778528776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99516339626117) (lf 95668451000366) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 864776895597117468) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 9298077847537477845046) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 936839987327189024) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131)) (node (lf 3342673) (lf 9002947953457562779696) (lf 3342673) (lf 3342673)))) (node (node (node (lf 92918464454791) (lf 123158389719136) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 105564391735360) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 783720898397323308) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 936845489918836784) (lf 16040911023) (lf 16040911023))) (node (node (lf 711647915559436422) (lf 94569275613228) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524493969) (lf 7084261378811794538524) (lf 97318524493969) (lf 97318524493969)) (node (lf 1531274456545771540) (lf 9298113871936450363438) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17248936127) (lf 1062926485121400844) (lf 17248936127) (lf 17248936127))) (node (node (lf 14429642899) (lf 918841538447507508) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 918839882334961728) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 1071957873766367264) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 13691543628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9298023808193998979228) (lf 1134993975838097438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693605) (lf 1062934733606715404) (lf 7315693605) (lf 7315693605)) (node (lf 3490139) (lf 9002947957855609290808) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 116561319460942) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 9298122870339612098590) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 85221680873486) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 138549405024380) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 1376400) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 7379508371979579588652) (lf 5302214667) (lf 5302214667)) (node (lf 16443662515) (lf 891813891691561016) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 100066832859171) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 86871887822876) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443416787) (lf 138550143057966) (lf 16443416787) (lf 16443416787)) (node (lf 135255903944894) (lf 134149814779916) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 963875879145553984) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 15570108448) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3277175) (lf 135255768875116) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1135023662652096579) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96716463925156082222497824) (lf 819754099502661684) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257831) (lf 891797948303196180) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 11678122030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298815690) (lf 7896071249239915102252) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135041812513980628) (lf 1071965573368102982) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 774704903049543708) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 109963242962996) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 17181032462) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 954863182198366262) (lf 253979) (lf 253979)) (node (lf 516157) (lf 7527046288075924013086) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 9298113886230101524552) (lf 6375989279) (lf 6375989279)) (node (lf 3506487) (lf 9002803831672416895012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 89620667826204) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824421) (lf 711654512695427100) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 954868685393788992) (lf 1630403) (lf 1630403)) (node (lf 128108407095464) (lf 91269867290656) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112710479126669) (lf 774706001822973982) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524510375) (lf 1135007171320184886) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 9298122878036193493036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913385) (lf 9127067656) (lf 7986913385) (lf 7986913385))) (node (node (lf 10537312403) (lf 11544059948) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 7822230220953321111580) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 7379562420672666271798) (lf 761939) (lf 761939)) (node (lf 3326223) (lf 108861718052886) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 7527082316872943042590) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 1008923970718318670) (lf 15101305041) (lf 15101305041)) (node (lf 3342663) (lf 9076734924254977064998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 105564056191040) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 864777999537930270) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 138549740404814) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 828753601303609382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 954870333990141982) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 1008922874427998292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 141304224653533) (lf 134149546344456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30238650327059) (lf 1008913530592428078) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 109961632350236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826971) (lf 116560447045686) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 11811553312) (lf 3522847) (lf 3522847))) (node (node (lf 1297089473536073758) (lf 963880277192015939) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8389107741) (lf 9298023791147809767454) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891)) (node (lf 3490133) (lf 9076897059339120836656) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 135253218738246) (lf 1335429)) (node (lf 125905692565637) (lf 123151745400899) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 783720904437121068) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 828747553117241358) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 92369916755996) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416781) (lf 819749699845537836) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 7896017206044386557996) (lf 1679437) (lf 1679437)) (node (lf 1108019665060905138) (lf 13959913552) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114908697059465) (lf 112161461657676) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912512144) (lf 819747501627588636) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416725) (lf 7822239241346715402292) (lf 16443416725) (lf 16443416725)) (node (lf 141304224555201) (lf 7674521152677973508110) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782210711) (lf 1008913530995081268) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 819747501761806366) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 116561118134336) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 16509747232) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 8781587036667273412678) (lf 1409392645)) (node (lf 96218610196615) (lf 14362632278) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238511067168) (lf 954862088324022324) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577781959) (lf 792718756635082774) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888517) (lf 954848888547205148) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189349415) (lf 918833289694380084) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 9298059827641410191404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041811574325428) (lf 1071984265065775208) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 878300894926897196) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 112162266251316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 9003074035555431710734) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 94568603549726) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 138551887888456) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 17181212708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 107212988088350) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 810733704497758236) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834058006599) (lf 1135012670488936512) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 108862053597216) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 810737553727979550) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221927) (lf 954868683783176256) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 98967723868206) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716105818216) (lf 91268592222216) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 117108525670547) (lf 1135001672419401772) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 7527091322972686172188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 105565330604086) (lf 778323) (lf 778323)) (node (lf 3211543) (lf 9076734915458884042774) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 1008911876090257472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 1135030259721961550) (lf 843877) (lf 843877)) (node (lf 3457357) (lf 108863462883376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 112163273441356) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 954849992085504030) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027399367) (lf 1008923975550238806) (lf 14027399367) (lf 14027399367)) (node (lf 1067481769849749676) (lf 1044926383417786406) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387275) (lf 1008913529518686238) (lf 96216999387275) (lf 96216999387275)) (node (lf 167129056133164) (lf 15033565280) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916691) (lf 112161863598126) (lf 14295916691) (lf 14295916691)) (node (lf 1153060609204125884) (lf 9076689871766028861448) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 47830836371463) (lf 13087653934) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107859607) (lf 112160655638556) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920077649821850) (lf 123157516910646) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3227941) (lf 1098975073886666784) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 954875276826345539) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 7822338308443889827870) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 698139315498287116) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 127555697705016) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 130855843250256) (lf 1335431)) (node (lf 8412490009117514285188) (lf 138546787237955) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 963864889532268588) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 936833944174329870) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490266249) (lf 878297595318222876) (lf 13490266249) (lf 13490266249)) (node (lf 90673421238057828838834188) (lf 94567664304172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249052440094493458444) (lf 819749695416352812) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389566517) (lf 16375832692) (lf 8389566517) (lf 8389566517))) (node (node (lf 114910844559501) (lf 123156577935456) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 963862689703706652) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 7379562419573154644020) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 1062927584633028622) (lf 3219847) (lf 3219847))) (node (node (lf 1237129) (lf 13087703092) (lf 1237129) (lf 1237129)) (node (lf 106115288719529) (lf 92369580572702) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832738461) (lf 123158187999296) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 1062963868517138464) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 9003056057440805912656) (lf 10000343173)) (node (lf 127004935774343) (lf 15033720928) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445602264933595545776) (lf 864791195288076342) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 891797948437413910) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 1008913529384468508) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 12080775220) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 9298077842039919706156) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 1108016360619688046) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 7527055294175667142684) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843415) (lf 1135006070466002996) (lf 1843415) (lf 1843415)) (node (lf 3490059) (lf 127553281785876) (lf 3490059) (lf 3490059))) (node (node (lf 85837127663781805736280084) (lf 1135007169977540662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 417835) (lf 7527055295275178770462) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 116561923440716) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 7674638259462424887334) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 94567664214060) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289445) (lf 85771571281948) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821732469624815622) (lf 1008916278968844360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 864777994370547742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 109960827093064) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 8264961095818015064110) (lf 123709085556881) (lf 123709085556881)) (node (lf 1024123) (lf 101164197019656) (lf 1024123) (lf 1024123))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 7822338321638029361206) (lf 1007699) (lf 1007699)) (node (lf 3440925) (lf 1098968476816801824) (lf 3440925) (lf 3440925))) (node (node (lf 999886538786652302) (lf 13087801408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 123159530176596) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 17181311024) (lf 3408207) (lf 3408207)))) (node (node (node (lf 145140366778374) (lf 116557896908867) (lf 145140366778374) (lf 145140366778374)) (node (lf 11745468587) (lf 94569275457580) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1135030262674980960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 828759098861748272) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 6346391615862070296604) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 7896161322331974303790) (lf 1744981) (lf 1744981)) (node (lf 17249001695) (lf 1152999579327774732) (lf 17249001695) (lf 17249001695))) (node (node (lf 10256777044239291965446) (lf 864790088998453300) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 10469621788) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 7896107289032050409536) (lf 8389402717) (lf 8389402717)) (node (lf 3211559) (lf 891813885987192864) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 954849988058923038) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 10403020812) (lf 7852597349) (lf 7852597349)) (node (lf 3391835) (lf 9002902921859335503928) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 129757942218856) (lf 1597579)) (node (lf 30239724199943) (lf 14228414548) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564831) (lf 918829992770109486) (lf 1564831) (lf 1564831)) (node (lf 6912794663) (lf 140747891392526) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 864786795630952494) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802504204) (lf 9297978762848117375020) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104664576181) (lf 2097307) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638247921714299016) (lf 138549740724348) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308953267) (lf 6641602571436743295004) (lf 16308953267) (lf 16308953267)) (node (lf 12618104419007622332438) (lf 8265006135112823734324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 7674674275065304383502) (lf 3350935) (lf 3350935))) (node (node (lf 1515657) (lf 864791188308672547) (lf 1515657) (lf 1515657)) (node (lf 12953526453) (lf 1134999475678314526) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 963880277192065096) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 1099008059235991584) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 9003074085033454960744) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 1135030259721961539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620096901296) (lf 12215189558) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108541542568) (lf 1098963531296833558) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 86321394720901) (lf 86321394720901)) (node (lf 34637770711055) (lf 100065222443062) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 7896161321232462676012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781975) (lf 82472499068936) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 954857684640227372) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 95667980976156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745097) (lf 117659824472116) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 140747554947094) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 105558351282211) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 95668115193886) (lf 1548467) (lf 1548467)) (node (lf 1585320401457250336) (lf 123158993305676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 134151559610406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 98965710725172) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 1134992877669023772) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035937878814244998) (lf 13691584588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 89620801503262) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 1135019265948090444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912656949392) (lf 7527136368864564609070) (lf 114912656949392) (lf 114912656949392)) (node (lf 14020088513050675216444) (lf 114358336749576) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 117108525670533) (lf 107214061289518) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 954863182198456374) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1062940778772611104) (lf 3359007) (lf 3359007))) (node (node (lf 35736342749213) (lf 918844288233209928) (lf 35736342749213) (lf 35736342749213)) (node (lf 4094074909) (lf 864777995108745246) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 138552827412566) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 9076734929752535203888) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110510650499207) (lf 1179683) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 109962438246472) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 8264925065921484406828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 1044931880975925296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 107213927809068) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783057) (lf 7526983236581629083676) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879316) (lf 8265105211006091182126) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753999085790) (lf 1098955282677235724) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10671546503) (lf 98961281540148) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 7822338327135587500096) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 1098979471933243424) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 13690830915) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517)) (node (lf 3539291) (lf 9076734934150581715000) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p34309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fa1b9c37306ee0f428cac6230c7d090e0f98242a32707ac024914b8c3a452a03cc64b0cdd01de20e83d0800301dc0008078a323192c33f518f84fe0f428c6c625088e11cc22f518b845a18fa8c4c1eb0c3e08a2879c62721e5461e20f85b10e0544ee0f58357227601da8c2c2b5044d460e3e2917f044d206620f87358b62440203ac0750e6a1ec440c8638a3031b14314849ea2ff20043be517d856e089a8bdc66d0bce1a9a8bcc6e907a145de03590cea2db0d7c8b645178c36145c22b473390021cca1c1c62f00be11821c0c381078a0e0a321c6030c8545d6353831b0ce945b60f5916ca2e7104c824477983d60ad411380e90ef21d164128744a2e314a4230516f83d6089c89c8074a2db1854029822888b7111c22d516b80ca117a1a9c20702c20d3e1a983bf069d45a6293845aa2cf0f6c1ea83d7192545962ad916388321c0a357c1f1007a084a355c4050b42441a33ac6af0bb21aaa338c6750bae19c28b0c83f0f0f208c3c3515f8d2e1a646c842c584e60b121b6c6830d510dae1b6836b07a1457620a837aa2b717bc01241fd83d200c414881fca2b3027c06b5079835641e42b750c5882610ea0ecd0c503b11e9641787a4838706a40e15157835e06a406a515589da1a3a8a9c09f01f945460fa82790049453e37a868ea29b012c89b514b86b208a28a4c40f0869451e156867ea28b005c2f851438c3e11562208454a2830c5c1e8513f87860f3c150513d83e618b42f8513b845244e6081872aa25711a4895513580e61db63b688350e591e464128790902718e4113810310251e36419878ca25744ac89a8072a26f110422a87c180e61f0489ac8330e5544ce27d9131907a1f8e41787e2a25f2b4c52e81df14e544ae22081eb225544b62d98710a2571dd43e082290d6e115a894c6210c7d20e620184288e4320e43909127900a16ea892c3d9085520b641e86d10e471c8c41646db8aee1b6a891c8330f8144862b0856d0951447e0f481fc902b205431c46dd8dae1b7288ec2dd0cfd1b6e36b86daa23708bc33f51198c4218f288bc6850add445635286eea227120c2ba849681bb16c420f870481b3036400580dca0bb105c82e5107a20e16ea888c5ad0d861c0a887c1a70816039c0e850e78806439a886c6a10d3a17c2885c3e50cb61b82884c5bd220f10b4882c80910161eea880c1ab03b1152620985a90e1a1c0c31483ef0b161bc4325843e893f16a488044998932152424f51038ae616da880c70d21ff104c38250fd8a3a43ee3f787628e2f1654378443f8dde1bc434186070be110f621f83bd08791c5600387170e2943e6328848c88c701a4231509185ee4242231c4470a5a18bc23150f7883a1c1a87ac605049a1902879c1f306de094c12150f18bf207f286cc44721b143be20c8700a1db0de486f50eb863e0f42874c31706f9439e1ed842c88bb111c22e50e588de4352871ce1b0add438641a876ca1bf1a0c362445d8a5211bc22e50dd88e2436e31290d4a1b314a423784608ee704bc1e8471f8e3e1dca857c025015306bc054475fa15e1d7a86bc44708b94356223845ea1a718cc16f50cf888e433a3b3c20300491ca63b385bd0e522032665c5850af2332a0afc15f0ebd1d9626087250ec94346166826a848b091431686310e0d433e319845ea19b18c412150cb83e60912864c3f70381057e4228802829f057c0a78024a18f052c0ac80248383164c0e050c582620f42861c44708c543061d183eb060210d2855c1a9215542fe0f9863304891cfe412873ea17b36fc3868d82a15306a485450bb9b7e1c246e047d5908a1f523a5c81f0e952076412881ca1731a0c353479f8e521e7a85bc58b07ea1bc285ac8030fd721143f547d98eaa2012392c7250fb11e0e41d8782a167414c40250b18fd642be42288368fe7202c3f947ef8e461fba856c7f310161e9a84fc1a9213d42ae2cb90a987da070a21bc2fb086d429e2ca84aea14b0fac845475b8b2e1d6a851c799105e1d5a84fc599213d42860d581af01f9427e1fd81c2a13b1a5c1f086dea1370bec847509984ee0b7a323c6230c79191632285d50c8d425e3938840a12b02ac32b908aa127414c842509187d610d2842c3df2109423e1d18434a0930e7c824508d83ea07dc1e8508b84ee0a9a844c0df05cd421e1fc86690de5417e36b905ea10b1b5c2c286970dbd420e2009060a103419c215507f8f6a1d5641d8754a0fb419c214507b84020fc41504caf87b60f5c6575079826607623cbc83b0f2d41de224844b0add41d627484fea0e713a428e5071819e082c154506f862e41b613b83f107a141ae0d28585036d41a636b838f0d2e10a436e9067a0a61ed2832c3f302a610ba56bcad701ce29a2668c40308023342831c2c5076e0d92830c31506c9417e2c286dea0bb06ac0c081d8a0b7180c31e50598ed6040e4198774820304040098102a0af1ecc21447bd8e521ef23c5c8450f1504b6096802483b706ac0ed5055840e09aa829c83b107141463d9904f908a1d7a826c0ab054d412e1ce904987d210d2823c3f105451d6e0d480d107ee070a393c7270eb541162f385d707f6166421781c10de6054c35641c1835205540e044318bce177c0d581d903060604362442f835207021d3c431074e10ba821c1a50af20f640f281b68b83069c2d08405039d16fe2e085450b7d) (ReplayFast.packedGroup 6 0xc8204ec487013a1c6c3ed8559077613142da842303cd494601691352481493e9168770a49b18542fc8638a49716a438151c780ca471a3c0c03d02491436031850c857f011403842bb8bf200b430a80450e5a1cac8708103101207fc408918504520c541ee82bb057e1d443c08294a28f451c11351ab8bc246aa924c03d042d491e23c863ca15b42b428e45ff8bfe0cc4038876d03fd491612682188d0f1a1c19052438fda1462920c5f9242948fe2069048a47b1e44177523b8c2611ac01692398bf201d291bc653050548d62f385d70d5948ce014804500e548c63078639245f205c916c73300011fd63e787f4a4570a2c1775207849a481a8bec61922f948a61969228a1b701a486d44718c4a11c2914c5ff03fd19562448654a44f0c5c1bf52258c4a45aa911c73300e14886156916ea43f11e4322447188e245aa90ec633048144de30b804b005212dc89b521b808a1f048d652198e7602ca90bc42505e54856018828b223d484e0298357045148463f187f6a41f182c10c520d87e2422a905c0c9095548260be8136a40f189c30292058486090410c906f042d480e01c8212902b17e487088149077054c1f98597085d12c63d18364895712ac2af84b08f8f187c02b82b7096e1f1a286c2d9107514262868508a1db18c487651f5873210d214dc29b0c9e47d2900c5bb0e7220123e1c051235a0ae43e151ff862e0d228fec631048147ee13f85f0a3f3177c33551f78ca647d60508282a3e718848c851f18c0244a28f7c59723bd47b6300863ea3d710641e851e98782070a8f3c62b2185442e027910aa3cb107c8f1c5b103b51f761de83848e331c6407544d381d6134c3a387dca3c3075420b841b0479477e1f6842ea3bb10440ea51db958a05c457651d995620e3c566474583e618b41218025063a04da38cc7450e31475e2b484a8a3ab16c40eb51d3849e017442250af83ae158c85751d180be435a8e7c05f105d473654184cf150942be0ea81d7078a0f1c2b28137215d46ee24580a8a35339742b751a1809e46ea8c2c615044d460e300863c8f8f1f1c8a1512b882a0df2889c0b50049442e22a861f056a1f1a878c5ab03b542762c681be8f8f1f1c3bf8226a1070ad48d04845859e20ee3168240906b1d2c00348338c661182417c62508c1209e30e912a904b15e42dd4133a0ee04ca3bcc04f0ef11aae0f186aa9027185440948238bea18e240fc617230509160f98244902301148dd480f809246123e2c0570f89145e22085169017015c8d4480983d243c2400c6d7221515262a4849e8fff133488941b7834a06da0e8c1a703a11b8e36b86e283f707a40fd41ff83d207fa0dcc1a5037106ee0d281ba836b06940da47fd8712420a0e9c1a703a5073e0d381ce839b069c0e6422b83d608aa111c1eb0445115e2208456844f07ac113422583d608923dfc6d721391b7e36b86de88a7110422946e18dae1b8204ec7bf01391ea63df87a88ebb1efc3ae47ad90161eb238dc80b0e351f9e40588088fa3202c3f347b190161f423a3c7b10e8d1c76400871c8e8320043a047cf90461f3a3ccc82f0f311ce641d87388e6f20ec39b47cb90761f2a3d7c8450f5d1e8642287a08ff7207c4134769904a1da239ec8350e791c4e41987128ba720442e947f9901e174a2acc7ff0ab11fde3fc85588feb1fec2ac47af8fea15623d6c7fd0ab11ce63fb855887771ebc1dd47378f5a0eea04ec73901391c6e39b809c800f1c6c00347198e32001a389c713000d1c7638e8006a2f71b94303917a88ab187c02b84b908a946960d491a4a39718ac22d51ad80a246b28c4c057231145ae223916a83fb17f40fe514380ae450a87cc44921f1443e2d3910ea123103c848445d80d2117286cc06921b143d631390f4826f06b409b428383ea0a0a120c1f3048108fe0f9823e891b112424645c183c617020dec1a9037906fe0d481be838b06a40e2421b83e2086a10cc1f1043108560f88214842f07c410b423d83e608f2230c44708c10c860fb832089eb112c27a421383e2084a0ebc1ab03ad07760d581dc83ab06ac0ea505f87ce417a866c067219914b6317852ca1e7019c879429983ea0a62888c419222142fe03590bea10f165484351c987960f1c1be42ab82f20092152c2a507820aaa8e3c62b21a90e0e23a84470a4e0e0a837c41520dd1dfe3d8877e902707ac15b8812a19b07cc1bc90cca2d318bc8b451c5900a1f8641d87e0a38741fc2134133a22e15bc09984f4a38307ac1608226845307ac11442998c9e0a628dfc3f507a1460e0f591ad0582460a8dec629232145f60f5917ca37718548c2517180d245c2284c5090add14b622380690a5a118222fc44700be117a33cc6490cf11d0e4198742a34307ac8d051b98cf21dfc3d888208eeb1dd4419872b00e146de232863ca36b16a42e647ab8c4e18f23a8c8450f560eea398c751103e1cc28d9c3f106a146160f59184a36319fc2f386c4a35f180403c51ad8c2e12f422a51ab8bce19fa8d4c3572311469e22a87c381d61d143e151a58b2606fa8d1c5d70cfd468611382f10f1b1e343ba519f87820b728cec40d06f60efc21a474d90661d328a5c1eb2295466e324865ca3331a2c1e851978a721b128b8c625088e11cc8b8517f8bc6179401247c588820d7c28b918922fe1f1214cc2c90532029414143778c4e)) (q (ReplayFast.packedGroup 6 0x57c2dd535594a607845335319a03a3bac2369022a5730fec3774cada6322fa465692b8a5db1664976533d8b324cf295cd2b91af14d4e0a9834ea69f0f5c175934ea6a3182c10d533f8b324cfa9a4c22f04c90b961cd823304c90b8617283c705c14c560aa91a4a50f0fcc98a48018aea4a1c4004cada6322fa49a48caca69f09cc14a4cada63232b46bc526f89d21eba657c22d070132b65b3926f195a14dc9a293410a7a36bc6938caf1b4a36a499c857d269b13a4899926c995b32b42e5934ca63f1b0c98f4d0b871e0e34685534da68a3fcc1c78d26a39308b48e482dea697181410d5293871e4a4a95ac41d0e0932b698c8be9195a4d1495a534983be35e29a3d05324c54d162c69064a67f054c99e4cada6322fa499f8caca687031c84f53418b1616a438485cca67f35e40ef858b033a2d9c99ec3fb085d32b6656839b18b132b69378be926324ad46bc9167080a0e1c0d38ad9195a349c6d78d530dae0c548348d9b018e067484e533b818e06fa95ad2b51af141a634b865b25f641a441b883d0ea21e6414353398d2e1a646d3533788261c3499253358f421e52988c58b26214c6698c8be885871e2c1615319a632316211fc631047d4cce05581bca66315dc3df532f87de104c385843aa6334c64386925d15b14cb634d8334a63336b499683a326322b62996c1e107da2d9a84dc40f21354a9638683ef0b161bbc952932b87de1c3c2ac532987de1bc2993c58d07da10bc209870d033a10e2992c3e9073e10e2991c0b105294c86296883306f94ba6974883ca63f06241bf531d8f320cca98dc4130e1610e298cc30725c14c5e20782ff08694c560a981bca52304e494852fd881e4bf2989c3e324d61a6c3ae884325f54c4638786f08d131a2427a530f8d16079a986c82d20bd4c2e24c91b58e1a46d2984c4db207508563048214a60f0ca40dd449b893615442db530587820ef41df822d05be1bd41be5303862a0e2c19953018c16182437950ab818e42aa97fc3ef0e16496a97ec2ff20914bee32d85810dc54bb61fd86f08f0b1604400478387f607021d8c3d70f061ed421483b1075e0a5419a87990f091e0e3c1879725d94be61cd8264850f0edc1438332a5ef10a41d78334a5eb04e427e52f38906126a978c6f125df181c35685e70cdd4bb614a83b706694bae3cf8830a5d31f8c27f47f98472457238ec71d0ff147d620691f4a5cf210c931526fa4de2fa2972c39708694b8e100831906914b862098434a5bf0fdc06281bd028e0544929855f00f602440129151254e043405452b78b160fe42d4870908321bc438187050cc24ada96dc0c125b54b761008348a5b702dc01252d98606080413252d7891612a296ac7a10d6e1ff2969d07d0dbd4b463cf87e8a59f0c54966c69b25454b2e21492c9a0ce1b82963c58b0ddd4b160648124a5871c2437752a387c24a8a960c4090b4a05c435b81d306ca4afe3d28762a57b18b411f52bb883a0b72937cad924de35e40ef92b916ce4ab61fb92aca573078c6d652b78c5210fa95ac1df16cd4ace2778136a56308e407982dca55f1d743f452ad8b1a494a937c3eb15b20c14209926f086a10ec824839907461c2c6a98dad03c24ab45b392a7818a4a9a956c2711a4e102418a8daf034e1b5c2bb83e10ea220dc3df52a7837a0a9c1508151254d4aae2d380e703a54aa615092a78c120862952c537093e104c2d487030c52437a951c3350f3220f436f52a188260fac385843b253f427c2cc829d0de14a761f385850cae1b8294dc15306994a6637282a2a52f08041a5525587d60bdc92a5295818a427a949c6990da14a46348834ca51f03140de528d89061312945c15b06994a2603180249a4b1a5434b8d24a50f2104942c7e70b6d4a0e06482a6a50315f43df527f8b56417293ed161052549ee1f7925aa4cf106c93352798c5e116a24cc49924ef0fac182926ea4eb195c15352738bbe18f2938d0530f7d49be209870d087512663868498a4db15f434a86dea4c71a5482f52618cb62e2a24cc49907d20e7c2a4c4130871126626b84990b161c3c1f786ef0de2181c33785e90bd6152292fc7e309f5496e17f9255881e10ea75ec5070add3ad622785208fb70c543a84499a4be135c33887db0992104c2d4870d0e06498c92a8db316ee3af469a8dd10cb612646e185870a62498434b918109021a0c2768eb50add1266935925b093149ae1ee857b016249a60a181baa4ab1c3426b925524c9499e07a90f0a4cb497462f5255a4c6497c264926509062d2c6a2858324a94996241870d24be13249308c7924bb0c1c92e52638e1a104c2c683ed0386045c21d52618cb616041ee86970dc620fc3e78494a4bf3064183870d24bb0e8c21e525b8f9e1d6292cc60b0429495e246856ea4ab196c40080b1107e1f3c24d5253818a070a8e7c6070d52179c33547db8fb644d638683990879084e01f82129e832ebc0588b069def08b416e47db881a044418390f1173a1c3408b82ff060e0c1408884d71d821f6c77b8b1b18be02c460c4ed181ce32ea760c58d21513af665d8db301622dda3edcc6501ce309238dc58d038516d603490d68ab310341cc843880ab15642da805700aa3af22dac5591da2014c7604559808e01240258f4088ef11dc8e744878c0a4462096c0610259108e30f8226877744d490a41e7825e) (ReplayFast.packedGroup 6 0x18fa0fec1fd05e22c34869cdeb08d637f2586c1fd12db37ac2368e8e85e307f42328e7905e237ac2358df7079e0f240148e8b0d960b8c4b68e6324821dc4399938e92db1b2c72d8e11051649043c7939088c3118458642f183fa37ac0d781ad03e2119473c846b1bee3a2c223802505e21b2e1e783c9035e06ac08290d322d50bc601f8e2500523a541e781a907920b8c7088099008a0ae44b68c25167e25a41038ccf02761c54124c72d00e107f673c8deb03fa37dc01486cb04923a2c02580730e561cbc891879105e2387e74a846fa35a3842178c1af0356428408282ad1c9632b426a84d9035206ac17782f11c3e0a140588f4103c62e1a124c6cb03fa0f3c1e481af035611bc12490d50c660b7c867c10502351b2e0fe8dfd1bd637dc014804b00e61cac8918e9f0dea3a6c36585171d0a06647194461a19e09a20fecdf71bd607f42b68561035e06b491d84a9244618240f88deb088e0094230864b0cde0a1410180010e5e1e4473c8a8705de047c156938a88c337ac91d81af035a07c422380250ada158425492231d2a48bc30786390bee3a5c2308125150d11863048207040619bc2f385df0d5a14fc29a8460a47739e46f5923b1cb5208e7458a931cb507f60148637035e06ac7458e8f0c26453489b84b91d2a38440fe8822a49f02b4389523ba49e4902549c04b24750926850846f1cf20f3c1e183c9079a0b8c53f8aa1271a18cc865883321b2149c1bf8249072e0a8456482eb1525387e0d481ab16de2fcc0f08dbe8f87026425e87c29c3b387c37a8e1ca737192c89e53998bbe19ba9c9c08514914e1e10582a0a2b706b40d785ed22b54e0691e9222a6fb12a4337537991d6077c4e6517f835a06bc8bf5247879e0f240d781ab0c42189c16f8104a47b1804923523388fa18f2911c0031cf139de0cc8e7681fb06bc0d591c7011203f2001c0031d2548561268376a1cb011c0384e59813202ca2fac5cb0875000e1e183cf054e4e040018deb1bee0a3c0d480371c4a392c0d980851495000e0018df6895b012c0d781ab020a0b646fa80758c3e4882001c0752702009c00184ad1bfa3a4402585f508d64de26fece8b0c564392411ce911bfa39a2256d37d0ada1584256828f00de0f0c1e782a7104537f602486152441379e232846d238e3a92411c1251529000e03a9381004e208c2fe92150ee21ccc6fe80030e7f012c03840038bfa48543b887330ede1cfc14780271cb211940388003008a02cc2498de69cb317f490a876f0e7e0a3c1dd800326fa02ca6fec8230bfa48543b8873300ea4e0401381af035643746fe83bb2466012c0248e1503fa39aa6fec4650ac215b42578e9f0b96136a6f3ce17238e3a8a411c0750c420a3c9c083c3079e0a9c2b685611046396c01f8605040e096c2578de71bfa491c9be4dfd8c42322482d8e2503522c940a1853f1961379e7428e971c4a0cbc6484823851e0f0c1e782a718310dbe0d781ab03fb0b64082407580ea0ab49c0836f03fa37da3c7d0e10f1d07f614782ef0f1e43840fe8deb0072396a3c9d23d0edd0dbe1e783c900ea0b7c1719381055a009c1b78df7051e0bbc911879286df0dbc000872f0f224e1c177436f80961194745863322d501d64118dfd1d2a4e4c9cc8de700ea1e3472b407590464e4c9cc8de707860f3c15393811d2a37f4013939b00ea432c1b782531cb24e74397879105e61094722539f8b424d629cec0270ada159c2b0856b273a01cc0258047235245c4715539d804e15b42b385610ad61194038804b008e46a4715818910650dbe0138de700ea09bc72f836f1c56011c038860f0bea15b42b385610ad61cbc3998791102e4e4431c8e0908ca11ac8b591a880eb183431986271cba397c02585f508d601d29cdc1af0356303c15c81051c114e666fb88231d2a37f40fe876f0f224e440d781ab020a38429cbd38b02354e56024917ca7274e044118e951bfa4e4c6f985fd0c92009c88f876f103a1e4432e937d01f64e446f640fb835e06ac07d539390463a543248dfd035e06ac72d85fd03fa1dbc40e87910cba4df49c880fb1c214e4615c82eea71f15b42b385610ad606bc0d582bf26ef0414871482390463a52730c6270481208e9c083c3079e0a9c4118df7051e3062411c0391bee0a3c6f588231cd21e3615b861900920bbc3c68226904709241268e910c1e398491788229cc30f241e6846508d611b47458e8f217e20cc31990d90a4e0dfa6fece6126ee37f2730c28b051e39829c6d38d05720ad4738538d8ada159c2b0856b1c160adc871538b835e06ac0825381a70239e29c4ce69056a38429c1c1ad035e4e0a9c0ce9327024e1e1478df6a70b0f3c1e4911ca44306bc0d5922102094e0e10b81f10bb600929c0c3c3079e0a9c0d681af128e252c012537f880a10aa9bece8f092637da47fd0a1035a06bc9be8025012223fa9bec09111f94dee08790a081f7043c07d53798c2601d2493c1ad035e249c4928024a6ef0a346f951158b220fd488a5375816206e29b9c22d073609b29b8c6510add4dbe0fa81f305b94d4684f803b26790d1e1a39350a6db09f4171536b8892129a979c57525e54da634f86a30be14d9e20b85af031e44029b2c5e10baa1ab29b1c417030207529b0c4c126bf1c943f8535d8b5e060c880535b882e06340ea47d98fb216ea9acc1d126af))) (q (q (ReplayFast.packedGroup 6 0xf24150824b1d1639a425682df1d2a03ec15b8e11097a257a256c3cf07924dec16e919081fb488c1e783c303e217ac25640379cf20f3c1e1803703e20a8448888fc806f07f40d480fd007200dc72585f51be638840d993928beb07f407e83c3079e00e4150860d006e39e42fa828b1bdd17d672583c3079e07f407e8039054239e40d485f51bed18360428a768beb0a2c2fa40fd835e06b448e8024811f3a3c0fe80fd03e639e40d681af1bee023c12a824b0c1a111c04580248c1b3a444938e8b1cb6184c40a9240811f1834456808f124f119c745408f915a183407e808f0c5a09041568df70cee087474591430c26014404c84b9234d22b673c80fd03fa07cc1e781ad078606bc223802500720a844888c188c1b488c04791f11d21023e73c81fd01fa183412589110ada07f407e856103e612a430683c3079e092c1508e8f011e488c49e808712ba2a5a047c1f3035a06bc2238633004a023c86a460d9d1e07f407e81f3244606b40d7860d0c1200e410c917f004a090c91f8447035206ac4ae8e4b115a238c0ef89c08f1f077c725460d9cf207f407e860d124e0f3c1e182a1150248741568df71d22396c90a878f24812a0660a895d9d1612dc74a493d835a06bc01285db0bd219ba493c285122200e49c14911922237da306c0fd0c4e07f412a91ed244503f630680fd16191f06540892681fb1834850860d1cf207f43e083c3079e0a8449e8e4b01fa23fc04991c691ff15b42b385610ad637e414591a881fb06a447f803701fa021c71385f51bf1183673c93890c19216670c82b51cdd183642c83c9079e0b741e187c1054206a43068925112a02c4890895a8c1b3a3c1e483cf05ba24f40fe81ad035e18344ae802495032a2c0438c0e90b30f241e782dd127a3a3c0fe8e791bf237d46f682b5088e06b40d7895d22fe009486a8901012a21624aec56d0ac212a44ae8aa3154a29e4265808f154125760448087184230742658c1e927b3a3c0fe8e79079e06b41e481af161624f416e8a811bea37b425c82b518422574552808700492a061e483cf127a0b741e187c105423a3c73c8e5b1c2239a414584b9056a31f249ecb0b07860f3c3e082a11d1e07f473c856d0ac237dc5868c13095224f42338e90927b06a40d5893d2456023c0448a49150202c453b493d835a06bc012893d0126428249ec1ab195a24f41458e449827488c1e183cf0f820a8491d4b0d879e0f249c54b0b87860f3c3e082a1244615b42b085db0bd24df2488c28b1cb51f0674781fd1cf2488c1e781ad079206bc0f8803922fe009430687c105ba24448c8938c9223257c25c8e108f8307f473c92231bee06bc0d681f10072009430490a1007206a472587c104b2086419f8e25036622423e0ce4b07860f2421a8e85084a0244486460d888e3a2a2fac1b3161512b6150866e83fb17d47478deb272e1f040fe90f51d22488c25684cb00eb3a2c02584b709723a54708864b0c4219fc16c80751cd112b66f590f5122237e423485f50f82123c91181fd1d2218041e18561229a183430b861f0c3637fc6fa8e010c9612b40f986f50cd6047c43a843e922337ac3e0848f03fa43d474892231d1611a448883c3079e0a840f8922303fa17d47488601035a06bc5718a15023e00949238b0c8f831f046f54b15874209923e0d0f50f8211a474547c19bee07f42fa90f51d22488c2b683cf078615843e081f9054212a47458911a35e4e823e0c5f503fa43d474892230ada0f3c1e185670ac215ac3e082a1235244dc9ce47c1a45e00a473c85f5244607f487a8e910ada158425487c11222093412d8e6b1d0e0124039872d0e561cbc39e81030f2239648be9376922306bc0d681f10352304c6288b151222009401f820b1c4e30b40a1853f18b91f06014804b0f82399a8a1ce9522863842733c04b0ada17d42b084a9245e00a473c81fd1d22488c7338073226e1cb4397873d0f2239649109377849a07c40d681af26ee192c31091af0cfe080c10082ad004a25f41c782eca44315b42fa85610952488c0fe8e910c022a0408f92470c7d450e2868e689ccf00a473392212756450c73453ab896e12e48f893778ada0f3c2b383c90ac215ac0d781ab05be4dda9d0d1371d29488630083769ccf012c126825b1cce115430f92211c1d48be2fa922303fa43d4748922f1d154e76731923ba24246ba917d137050a15b42b084a9235e3a52915ccad1c9544e6039913922f948569158e5a8eeb01243ba917ca1eb463491d45f583fa3a441e183cf0bea0a849178e790792485417193a108f24e7487a938d18394ea63118706a74737d47388e6b0f86382a9d0c4650c8a4e761e183cf0bea0a849178e79242a43d49c683c905c607c40d681af0406009408d885aa7170b7c9c55397805237da90ac3c3079e17d415092230c0248bc0d783cf079206ac082921505bd17d6917922327424e7430083cf079217d43d582de8beb48bc9d0939d27464e5c1e183c90bea138a9d1d38b1cf2046c9d3539d9cf20f3c1e484d5273a0b8c9d193a7954e2b4c9d2c2eb15354e8e73c83cf07920b8c1e18aa7271a189c120825308694e8623c922324e71804939866ea73b1354850539189aa18f2917d22f24754e3e01680291be54e063009118a47707f47484347807e0d1a759c6f51d6548be3109380961b080c31f42f1849a) (ReplayFast.packedGroup 6 0x19406d829f1cb601cc6f18e69057638421a0c72b02064614734433fa142042c747423782ce00a411b833f001200f41a0846f06de183e72d85f924623a52237c03d0076111c7498e5b1c4a38442fc804500e61cb439990e1102e07fc31c83310c22183c74b8e9b1d2a192c341860722790d06014833f007a08dc72d8e69009224f219fc23702ce111c0d681af0ba20cfc1a080730e56040c73c8e5b1cd207c4408802500ca38421a0c1ad035e010c024802503e2395a19fc23702ce111c2e88341067e01ca1a0c733102e4934734433f809239a211bc167088e00a40378e9303d3009c016802b0ba2396c712860915020a7c10d833f04d9059e014806f0356059c013802d03d2132411b41e99d2606a40d780e901b60a7c72d41678682059c749846f01d2012c039872d21c23a4c0d481af01b60a1414f81e888df3a4c0d481af1d46129453b810b01b63854142829f008a3974039876d10110d06264806f035608de23f922a83d3202472d4167807a208a074c4a51d1d02ce14f80da805300c405980631cd200c4059806301d2059c60f8029272e00c402180730e56040c8c28e95056e39e2014c031008639fc6fd8e6f1d5e00a489c40e982ce307c0598e930c9600c4030806302ce010c11b80e91bf239ac71b802900e61cac081918522da0ab44b38ea881d300c402181670166018c0308e930c9607a411b834101d21bd470143419d26192c2b383c9035600a4039872b0206448c2378e2f1c5a49448c28e2b055a04044b38e410e0638a4363914b195a38fc71884d50dca0d048e7446f9d26192c28b83cd230a0ab44b38e9a879b39cc37a8e74846f3a946fd8e6f1c7600a430f87c500e63ac4395895f12cd07a6749864b006202cc030806302ce08dc23781e91d4a39bc71d87c512ce3ac20f4c167016608dc1e68167016608dc2378e930c9600c4030806312ce07a47358e3722da3aa20f4c03101660184031804303d111be018806100c6010c15680f308de3a9473583cd230911be0188043088211bc6fd8e6f0052187c8b7446f8062010c03781a9079a46147328df51c5a00a4543887f14ba01cc136872b0e5e06743c88e2305de049c92743cda45a1df211bc8cd1d5611ac75141e981d200a40f48c1d1cde38ec3e28eb083d311ac039872b224607a47168e39104e39020f4c5171d3503a66fd8df11bea380423587c48167059c0598e8a811f023c2b383c9079a15ac34786e50e0502ce07481670062010c0f4846b0c2608dc6fb802900e64534396872b0e7a448c05987c308de386a3e1c0671c0a19dc3e140b38062019c7498609002e002400c83cd0ad6026425e87c31c7a192c316913d0cfe08bc10c8217050a02cc247866b1c864da48a747c38086145c74a87439d361bd474f4237a72e01bc018806d08d6010c2b685670ac215ac039872b020608dc7068e0b22fa438c70e80730e56040c8a581991c1d08de2358031008601cc395912302060f241e782dd00de01b474991ad046e3a04732864b12ce3a0c8a58e76846f468473441e98062010c73f8dfb1c3200a460e80730e56040c0f48e3b00ce39bc30f880e83d339fc70c8dfb006230743e18eaf008600a4039872b2246145c7598eb081d3059c0188043079e0f240d5913f271e307c039872d0e56438489188ff088208dc15682dd0472019c11780e91cfe397c6fd8e191c7607a41dd828b01321c542e78b8d02d2115a074c4410062010c9c780730e561d0c891861308ae2a4c7048df31c560264074816902e2241c38948ff9d4a39ec47f88091cb908de0188c1300de09a411b8043271e059c60f80730e56448c7488c2d15263052616d1911d25307e7458c1d88d63a4260ace09235a398a609c06f02362a1a42cc6c30a5d059e018806500d601a40218e79272e38440b38e691c6620443be873321c9059e7088dfb1c7639bc42c80290132059c39590e497374e8c7324a81807a2a025c9d1950e0d2c2e36183849503182414f821693a32a0445bc9d103be078c45b49d1914607844e84a81835206ac477c8d9111a07944774a77894a455a4e0d0a1020e043401849678c5219fa4afc2ad0206089a2e8c1ad035e07cc035802482cf07ac3a18103044e088c07485d102ce1c4a4aec5410a6e116a49ec46d0c2a48e2488d17f21a923362348de6915b07845ee489780c6041241acc4b1632077c5cd48159cfa3ab48be8e6c8f8316141f386e08f734144215474198a630740738b928c1b081425d84b91d4d17d62c286e084b31e1c3dc424b8792159c38242058ada159c2b0856b1c2e438c25b8e1483fb077c72a40fb88d244da047c6f5087d00de41a81448063023c0fe847b244607f404780371cf20f3c1e181a9079206ac07d803105420814101866303e2092c12c917f22b617c421a85f51c9500c607d922303fa023c01b8e79035a06bc01881f10c1200e4125821b004a45fc72583cf03520f240d5904b0beb12b408784d705ba46449c68967112e078446644ad835206ac424884f03be21aa018c0fb1bee39e424781fd011e00dc72d891126f600c41e783c91c2239643a0877124823a4412a82dd1cd20ad43e040fd886a4e9a07dc1fd01f6023c01b808709bd03ee0d681af01f6176c2ee802481f706bc0d680fd004a17a4911866f035e06b407e8025088e45fc91181fd011e00dc73c83cf0786)) (q (ReplayFast.packedGroup 6 0x168c27493610a3501ce097868680df06b40d781e880b70184082404b87460992013c04b004e017c23a8073122100a6064866a804f009c6f5802900de06ac039805b00ea01f46568e4f1ca2020c25c89c11c0d020e0d681af13c22794012407d924e3a3a03ac05b005201bc1e783c90356017402c82dd00fa3a8c70a892700e901f6037802900b601640d5807d1c2e119c04e407d80de00a402d83c900ba0f3c02c82dd035601d42338e8e80eb1d0403e8ad71541016e03980291d2601d401880b31cf2016c02e808f1cd637e47278e370c2a020a059c0591c2102766568e06811f016c02e8e4b0c2637dc7348e33010702640e48778805300a4748406f809611ec0378073801200d4018406f80de00c403f8083150d01be2328e93035206bc03980d301aa198c73c806f00ba01647458e8f1cd2442c708406f835e06b48bf806f110a0092037d0a103e64e14438860d040a01bc7518ead00ae207a039c09500fe06b40d7891d12360092014c027005211f46f540458c3e015c081914680533a4c30087ab1d26180488c8e930c02009c1e783c905be00a4022804b00b24e34039809d011e0f3c1e18a8b14f20974150409d87860f24142864500fa098c07e40739d26011400480270c0200a4025807500b201cc047c07d0c8901ce74a938d079e0f2416f807280eb045453b404b804e37aa022c0270062011401a8dea808b3a4c300804480530f3c1e482df1bd239940148031006a01168bf863c805339ec74080591c1a12f416080811841009e74980450052009c31380e8804f3a4c014804508ca4e04022804b004e08da039c1ab02022a943068205097a3a8a013ce93004e3a5473c80730eea39a2037ce6d1c1612ec738404b808a119474980290c4a460a022c04500963a2a022c02903560114725404b80de4e5c037802d1cb63a4c014806f0056012c540816704b638947348e850c3e44ec0ca8e3280e700b40d481af272e396c25280b280df012c0138e93057601bc03a8a77021601cc39591231c3d01d603782bb0096113473c8027005201d404780730e56448c04e82050c1a46b4756409da29a185c74a408f83e6012c0d681af0356018c8ad9153004a0414039872b22463a3c04e914d08a6185c289808e82cf0934540409d809601cc3959123035e06b40f9802522b606ac25b8e53195a14e4047ce531d2606b41e181ab011e3adc28b8e3d21e606447449317045a1094486408f8c4e18048c586c480eb02ac025844103460dbc03a80df161a0184039914d0e5a1cac397810322461da40b3881508ae12dc25a8de51ce238f40f584232312145415982af06ba05ac0b8809d0e2901d61b7844d229a0814306833f1cd901be15d8e9300521804325806f0cd619b4142829f0192396c74984a50c42192c33f82ad00ea0b6422a822f1d1e384425c8a8280eb012c039872b1cd2040c211406f80521884749864b0576012c0138601079e06a41e481af011e01cc39581030cfe0ab421183cd05ba44f403780db094a3a4c300864b0c420d042268e8f00ea453430d874280df012c749802705760eec039872f0f2239e414282ed084201bc72581a9035632b426c89d080df01bc0914455809601cc39690e1089a3a4c88f85cf1d1e01d48a643cd85b239a21ddc1a9035e035433480d2868300648a2408f8c42192c2f685ef011d0bc6325808e857700c4749802905760bc403080630c42192c02580730e56448c081867f055a108c716851707990bc6310864b079e0f2488e91f10c42192c88d803085770aec02580730e56448c0818e791d2600a430084550682189c23085cf0c2e37fc1dd82f1182911862b685670ac215ac8a6846121c612e423c8eac88c312dc25e84791c2d1156018806303560f3c1e482df020201bc23c812486df185c30f8e7085773a4c0149381035632b402580730e56040c73c860105761eac1a0c44d17364e3421142bb809601cc39581030062018c0b3ce5322fa391a074c601236d009e0138e78808b11cc6564027804e00a4749804502ce03a415d83411d163a5490d8e10868300a40b380e9001200c40d781ab2142041406080c30c4e3a4c300866f0bce18f431f822d0ace0f248cb87068577189c91e823681d300a40b38627001200c40088e930c02192c074913c82cf39a402280090062003c0088e930052180415d81670682192c31085f101d303a4325800f0022023e1e18561011d0d0610e802700122c3419f8e151c2e1f1c70d433f80920874039872b0206448c8be881508aa3a9a0b3c00900621804252847902cd0aee00480310c02119411b84a502cf48f42ef866f0182059a11bce8b08d23a3a0b3c4a509bd03a633580cf0cd901160148009231900a60378e93079e06a41e4802902ce119473c8e9108d611b44b680e91d1608dc0048027007600f48698e251cb63a5436582e30bf2384402282b908c201c43ba872d0e5639a4870874d0c6620cc85f81ff21b2144c1aa813b02ea38ca11bc4471d2606a40d785d114ee036c734810b050a0a7c30a8e111cb6203c01690591011059e0b38e9083d307c401e802482cf00a40378e9302ce111c0f4823702ce00a419f82bb089a37f4747433f8052059c223833f0ba200f4307433f8052059c11b82bb1cd20cfc02480731cf24e341a042bb9d2603a405581a3035206bc004804300d6) (q (ReplayFast.packedGroup 6 0x862758c03904313abe3ae88430f7d0cbe3aa905320d60cbc82f4ead82864cb2755c3df0afe050c0db4ea98b0a050c9664ea78f6a3a96200842a9d3f0f9c2c2875520a63a7a331c4090cc53a8e2ea86a89d3f035484a86e09d3705e41904e978eaa06da74ac1710b4a0d9495f81ce9d23180c3544e8fa1460cd2039c07307a13a2e2c292a29c3f16141f38e1f01a93a2615382a3007a483a743c03d00760d221a1c3f5068610e2742c39f0a2d0a4e1eb82928e7b19ec39e48ff87ea23fc3794e8385c60b7c03191529d03004c00480d69cff007c00880d29bd7081c6f54e7d87ea1a942c886f29cf7163c25785690a2139e61f98e5e9cef39a401c83489cbf054c72f92869ceb196c6df4e738a8e147236ec27d017a46ea144c2890db939c63028603069d20c62f385df0d891ea63d488309cdf4ad438085ad1cdb18c4362418d8dea0632735c1f503e60b7a734c3490c16085a121d161052d063616a837c831706340c5802480cf090c03382dc9ccf00ec01e834e84870b8c16e862d0485399620f8c1281ff002407f434386861152731c0a5246d37d62cc81a925da38ac32580dc82bb0fcc0ae8df493f70f5c21649f793ee27ec0124e5f8c1649241a44e5da0a649b272dc83724d9182e1a4860b0699395e1f9815d069e00f40de4df387ca0a548b086e291ff0d2c30488fe8e3b0f94936422182ae37ca10fc221043e1c72729c5a30faa1fac26285550a39393e833842c9c8f419c82f4e09862e3822721c6c50e81390620881da9c7f163c2534e3d8b5e063c0ee4e3b8d6e13a40b8851c9c3f1d7470f4e398b6241da71bc62127510d0e1a1933c9c6741fc2154e318d6e13a4126c5a5049938be13b82f5054538b62cc933d06861bca3fcc1850ff138ae8c380dd0b6218a46fb4e298e164952705c3f10416382a713c3f10d46199c3764e2587ce41aa711d0cd0e8131f61f38c7c9c430c5c1bd4e1f90861b8a70ed10100c2076a70dc3f102ba032c0de4e199eb63c4c1608f6c9c2f1a9c1a54b93a2522e4a70ac3130e6d38461f3906b0eba4b9a707c4f50add09060c0816706fe18c4120423fa57a08fc380405d85c60b74316805d04853836180904a90671074419435186260d42705c0cb054138260c7837e9c0f160424986e09c0b1c447b942458b62107c1224e038b6203748c3910103b619dc358816501be418a700c3db0dbd37fe36187069bfb0f442d88ad69bf71ecc1d34df982b60d3a154c3f105520d22419c67d0cf620ca169c415035606040b383d105a647526fbd077087d37d610383489be7081c1a74df1883a19f416f8def8c621d026f6c41d0b6241dc2f8890d0cfa0b9a6f5c157069137a633b86b10e81379e20f85b1182937960cc91009bc707dc4384c7da0a61d542c280d50dc202ac32b920c98bb15c48324c5384f60f42155c17f055520461ed8811085931461c68fcc98972a048354a798b4a29e261ec6910ba130b60bc92b2984306b418c906c983b16141f38c1d036d243607c890c983f1c448c349d183f20d22120c167030227441204c1da12e417a60ad2871827076c04f87689737019c1204b0d8b624172161c40321ce09cc16187b295af076c052876895431a9c1a64a93871a30f2541c3cb05bd2a0683f842c94f310b482881d094ef100c2028bbc93c3122c3b449d180c64752122c24500c6478a4e0c7b312db413c8878dcc92bf17548d1493d81560352493c3d104f619fa112c103044924461e583c10695243607b8024904f0824413490782920092347c31b0d1d23fe1a5834d007e085a466ca3b146e17c2438c319004920ce1f8906d211a0c6c2f84827812e09ba411d04f03a11cbe360872e903f107436086bd102f42348fd83d0902b10142008bd68f8f100c3e348118f6a414c074480f80c6090a3e3c40119ad1f1618d83d08bb317642ea86c48f870aa41a8478987a2423413d85f08ef3019c1224769a202076c03080fe8e9b13847ce4743814a0a0a3a0c5b1083e1c1a39ec67d0be11cbe35e85f08e5b100484047178f7a10aa365c5a503a11b1e20281d08cf319ec32a466382e218e62d281ce8c67082413742a987960aa230dc7b10f1118561f9842e8c27080413745ff85764b7a019c0330bfd114e2268452850f0f7414346118b3a41ca03ec07d1d21183e20c931e85cb0204172460d899a4bca015c02b21c917461f9929a8b9f0fe494f456b87e24a5a1e6c2f507990eee1f183ba81ab0f9c06a442380ae108a001c2e90005145e1f7931a89770f9497d44b987ee494a25ac52b21d911f6302924488f3111c8b4446f882243c2230c4bd0c2e0ae433c433d87da0702039c33d00e5115e1f7931088ab166495c406b80d620ca229c5b101ba461c82e86290d891136208935c879b107433e823121310eee2c1937486df160c8e1937486d3160c215907f26e90d9e1f385850eaa414c0db929120bd0d761fa815b0d4a0d321a0c22d22b90cfe2d491628577031494342b38b4205c428e85c10a8e4d5a14fc0c72629097638880dc84b71674412424da1fa073a11bc3c7077a0c0c151420587e6070201bc099005e00da0f4c3050875068e20a8ef682d744142de41678302105c1bd410187960efc10082a281fb0b7c171809f251103a61ed926c81ab16140dc40b38b2e070a04ec6690e2d023e303939a81070da41d7836680eb) (ReplayFast.packedGroup 6 0x170c2e390769a8f15a471f4d178baa4e62685c6a525152bd62fe911e91df13442678db2906b2bd441a48b7916e23ba3bfc3e721021f02115c1eb0d020d7c2e9877f045529c66858d470716345a52dd24714e22b440ef8a5a8b6b14a42da511f851a447a9dbcaf30cb62b729dac3ed0379475e2c791d70a214ece20285a122113a961c68ea4a76316ac2089100924f0fc48368926a75f031c25553ad865a4062798c3311e614eae933867e9503410c0f28a80a753330432d8db6a7472b642688adca7430fbc37647c387e208043e1539d8b0a16dc859905ea5170c5c1ca928aa72f20b470053938d2a1604274859d22064a5c402538f883616c48f2910102f224329c6c38908514e2e312845aa71315e452e46558cbe19529c2c6650d421bca835c3d520d54ba6940869b25d139861ef81b680c7018c7304e3b8b4a38ea948c3d9252146be20491aea0c70e6c831422187420882616c14b185919e613f8678a7070f3c013865707860a9a9c0c02d1f5941a61f2906881fb39ac07e52a787ee4a9a159c6b705650dbe1f1836e85e31784178532180d24c8246cc3d911b14dee1f286dea63f0f8c0dc488d8b662232948c3e3263d222e44592909c67004c00480da9bf737ec2e048d99c6606e2279c14909e5223645b88d903ca22329bbd0970f094dd63aa80d501560fc415383cb06cd41361b380d507964132892c40522494d861ec9108a6b30f8c0db535787ea1bca9aac3c5077a0d2a00dc01b001a035a99ac31b22a94c460f89310a65b1664379514987d245225b4c5770af22da298fc3e719550da61f18368a6370f640dc531183ea0a8a97dc5750ae635fa676c5750ae633b2979ce6722b1482632b802689e713cc90452e78c0618141a552e58aee15cc6c852dfa0a227ea966c5790aea15cc5b549f18aea15cc4f852bf87ea4da437952bd8b2a129a95cc597094d2bfe0b2925094c307c40f9826a8e531ca45304a4783e22bfa394ca47077629aa0e6c5a10e52073295ac20700814a7e5d68c070cb62fc2061c0c300494a6e18b841906f5482618c92089f2b3e547cd86cd1ef13af62bb85790aea2dc25c8c5770aea2b7a285c50b1d792b2656481e514a9292653e81e5149114b63a0841f0a5a44023c4c3f10f112bd65c881e303ca2bd294bc7e109f54a4646a81e1113d222e0f181e5111547b62bb85790ae62dfa8e7d1ed239d2e469488b90920f00ec4834aff83e60992161c2eb058522b657f88ad16b52bfe0f181e515fd4a460f08b10a1e3106435e90f0a513055c020526981d22a22929c3d907ae0f6c59852518b424d5c0e7524f94d602c452351eb862e47aa926c5d9217149262ce85ba9bf7413c6fd406180c2018c7105247a6aa07940f18a46a48b2a8c1758a94a48315dc2ba8bf4a47b1344400523b8aee15d46c24871a11a21c41e8523980be048a7b0c2b9056a3d8291bc5e10baa1a9a70bc1f103ee385a8bad17526a5393e1ed8e4f1c012c561008b148167031c0594e178bde177470b52318d2a196c6f9522f81d20f6c840522d94c20bac531522b8b4210140afc5bd02be0742911c7b903a1488646e88c90f0a23ea90ec38d1745486e20190e713f62ec290ac5770aea15cc6dc520f8b4210149ac4aa1869a1a0c3058aa0a3f7167428c51f198f60f9467351ed989e0f9460851e38bda178c36251cf988e49b462751c3a16218428dbc5930971058e00a800902c546be2d2817103a541fe1dd907f13f546b62f685db0d5907a620981e8866b4cd419a41e987d607a2739ce730f7d353610a86af095517d61f3875520a603542fa80ab1a99442e34c910a9d171a5c74551a98d221bba8d3c6b10cee1bfa6fbc1a91bed43161f690c49bef16646fb51a383821ab28d0c67d0d8915261f685489beb03fc1e84375883e06a41fd908d1be904c60658151037903fe1ba81308017002c07f5197921a259a8c6c26704ca025c31e518b8b5a4ad2098c131230546161d08207011609928c1c68b06413a562048e94a2ff0f7c2bf9268a2df06940d38b04a2db06f434d81392545453e2cb8151229d418e0bd9062a2d30f6c1c4928122c7419c41c42cd8156427a0b3c167059a4d8a8b0c38f1a85456e1ea8334a2af05943fe51538f6627ea8a7c0cd037d45361ed86e0a28f1e5c1438736a28b0abc1b051438fd6146a89fc4e909f527862b289e0a27709cc1ee8736a2730f843715137881a0e5c21c4e759bc239d4664409d87f20272894c3f907a1448e116839b02cd42561ef9094a23b0e3c1d3511b8b1e12ba885c3df1d1e3aaa87ec545036d43d635b86d09c57107c0d5908d1c561bc2879c69920e938ae3308e2a9a9b195c15247db880e1f6a68fce9f0f6934466a68d111a3d35361c7838b1a9943c618f837ca1db0c5419950e585ea08b420a909882ef138c7ce4173881a4b92002c177000a05ca871ceab212e4a0286cc1f103e6099a747c1431d1d434e10180cf0549423e208908ea19b037416891e49bff10646ff50bf82861a6419a4d11871a344271ec4171c79063611681a305c20f2c0c650a1a142068a541c1cd02ca32bc1a086f51505428e10e80df05b942861e58340a12b424c3da906b871e10aa197c3e7065d418e18e8340a0b30b441864fcd87a2398e16b8e629edb03748c3843112cd3ac63048eb09def08e416e4eb7863a0f42759c03d0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e3668a3b035217a42f1867f00464ff483b8f091152138446188e30b6e2014829810b0b261b3451d92fd148a45244c286da804717a42f1867f0d9a0fb40d48413004617b437d847b05fe0b2c27083d110761564190447b8df64312085c47b02160fdc20985e90bc619fc17b81a904ee0f44714c0230bda47d4824832092a314e42ac91e2821711ec4a886cd0bd2178c33f841d021612e43ad84e082170fdc0d485e90bb6165c2cc84e10cd60be4085495188f61b34a0f892312a211ec366941f147617a42f1867f05f2508a4a8c47b0d9a507c2f485e312a219fc728855b1c51429e287933c9c530fdca0e8a3b0bd2176c714866b280a1152714c3f71c5139462f485e308f61b3451d941f12a219fca0e83f70bb63c243358e29a1160314a11495188f61b34a0f89238b6238e2461c5e90bc6504a085c27707a2178c2ed8023003200442f682a70546042c16e9205045a08041904891912214ec491486b91220784461478f8a6e15648c046cf83ca21aa23dc8850d9e28ec33b85e90bc619fc23d9411281a3e1223dca3b142a167c17c88bd0af25044a06853b0b7e29144018805214e1f543aa8a0109b6120c23d84c501be046c05581b907b238a44eb46cf917a17a42f1867f110a499c47a86cf0b8e1264840878f13ad1b3e93388f50d9e15844a846cfa4ce23d44fa925513ae077c3674951a36a42044eb81df1ca119ce4a88672836b04e405581b4a8473e7492a9402a78b112422585090a164f12a10c3e3051e06e2a0fc6fb1e121c42a0ec4490b2e03442545403a80621aaa0dc5e90bb6112473f84a9095650662ca866ca7e3165c9f8484f90920784427541787da10d2a0ac0230bda104c38583ef24b64c942ac832113b9504e33f941181ea4792a07d3991f0927762f4801f08760f441828282915315c445481a920ed271e2bc83d9276525e62ba85a103c616dc40089c7100a24ec82982bb250225e246ec9bd03c6237247dc8fb03c62772a06c8f503c222f29f6c0c7213e4fb2458c5790ae622c2a04d4092026502e2358edea813111c8025407889e12faa02d065038246b2a01c1e3109d4f4e882842a90b316b4223844b10b128d626685bc9373111c2258a35137216b442cc18910b138e68c3897da0ba4f4a497c1ab1c71226e4be892f0776226aa00c5b724e349c440253ff8b5a478a471c59f0b42238a9fec1a90b2e41da9fdc391087122a62bc857511514fe620983d0a7df0cf41f68599267e46b49f786f28d4f176c2f686a9040a1a9a9eec0b3252a4f72903c5e90bc616c420f91e520ba440407a867f240d4fde2bf90f2a7eb3aac9e3d2af09fd4a8e9e38fee8e2f0e3c34b83db0f7e4a8c42183af0e2d4fce35486971edd3f361908fcca7e3031c25453eba52a4faa9f7c5e90bb642ac94a866ea7db17a42ed84490b2e031c25784b90cd94fae9a1866ea7d30a2c0dd53e78e1610f29f2c70b22294f8e833937ea7c30fec35453df860e0e7421e41c58b2e031c0e253dd8cde4bb29edc3fb03894f662c98510a7af16b429748bf87d222fa9eac67f0e814f4e2f185ed27a31b149e7c41f26b94f3604881a0a79716c42b753c9833214ba99dc59726754f1e76b846b1fd54f162c885109d2b0c541c586b71d29429e22486690192429a969c3db25a541f61f0907d25013c260d4859920ed2816080856a930b1a544c248bf862e0e441a64673915222fc2f485db0ce6224c32d902892a314ec5028011003e036c4a880b11e114f0e2668800930b1a5c4c248758faa1d4a42dc84f10ea443c42d429d8bd2176c22484a709520a7433653c1900a414c94053bf8b1642029dec4d90c791b360d486cca14b0bdc85251499402196c4a54821862a3aa23a3c39f229103ae04c88210e8e03aa9ddc4251f9d387e1458e1ea773137c2718589210145f620d935c8c2f185c8be53778ab610ba514c6192425063620c818c933b28a434c899ca40f178c2f681831c8546e634a8f9e892312443d749198836076a43ec58926d51b362c690808a77281c29d84472372481c7c18f8708d63b1c43e85bf100a414c82f819f0d9a3dd243ec4471f0614ec9038f8708d63b1c43e8091123146e629d9377273145f602b82b7237245f29ccc4471f06119c7c353778a76481e23291218bc6176c31e4e3f862e0fc496e4e07a6ee0eea515c1ed03de1cda4d5c2ff247d263e1818201054914ee29d8f850a761b3c4d589e90b0a1b647c8898f110a13543888413140202c44a58a15060a167c2de880520a61efc8248996931f14ec36789ab131e035250ec6952739263e3aa88050b7d1b3e71f8f848a7727a4367898f0a762874503cf911c9627d62e485c520ed14ee367853b135717a42f185db0bda23324c7c6d90bb617b427b86a70d2a3e32367c5850d9e381c402853914151b3e2c289ab100a20ac367898e93571d5482984c901aa1f0405586570956447a4c7c5bb1416167c2998a068d9f13dc36c85db0bda1a9c2a084c907ce49b4420872701aa02ac4fa91210a72384409c869521c613242c28447003200445059399131e28ac23f86370daa1b3c1c386b10d6e0d3c4d59207083243a2505ca0b0b7527d601180190022007c4fb825b0a7227d29ccc09310f9282e2cf859d1415381e1f3875520a6381c06a511f942a13345004c1d8d2204e460e50818b5241da71fc5cb1caa) (ReplayFast.packedGroup 6 0x3862353c0c5054119ce38590fe8c830e44913453b8a2e1c2c1cc86408893000c3a085b112f9006600c888486730e8c28b401f8d2e4e7200cc91d07460c1c2568a3b000619cc00c840f2136505c1e082e301ea14ea00cc3390bc6176c00c9391003d006648e83a301220c1c2f185db00320044137826d043648fc865401f923a0e8c04883070032004400f8413240e505c2244673923a0e8c04883070672178c2ed80190022007c1f793ef213647d484790cb04da18f426a84488c83000c209870527fe14be20987008893036c86743398a5e111c22480930a7211fc19c80030bd2178c2ed8019003e18fc183925d0746048c320866d26d6104c903855b086a1c1c082930523c5190629784490126111c2f185db08fe18fc18381230032007c1f7909b211e0412224c52f067217a42ed844928364ae433683ed0006104c38589510e01166e3ec931e8a5f27a42cd91210a5e50222cdc3390b36506c0cd91ee8b37024419c8673020e42ac2f185db0c82065c2cd4673889212a433984aa8b37503c2568a3b23ba5032297c4ad1476133c50a44af87da47d219cc5e90bb619bc19c8003095e14bc994855b21fd10de20784368a5f17a42ed866f1c5112be2f485db0cde0ce438586ce86730ce4256c003093d129e233846d1db911ee06484a885970e64848429d853a27b426889e4853b133426789de8217112c0aa93d8804703d448c4003821628ec001911f0006008c085829d110a28ec2648449059611ec25480ab0192238c2bc85bb100a1d540dc83e3129511ee0d885950a750b2e4618884853b221400184c9053a22f422493f0853b042c51d911f0005042e00180230bc6176c2a089e90c7a4e6203ec07d2101008e00180230b52042c0d589f51c71042e264829d2102161c4fa9341021621f42d486cd0bda0b2c20993370e061e3c1f588bd148a252c5008a232626265a165c8bd13ae077c47a429d8bc6176c22385410c7a01f4656410b8bd2176c32b866b0b120a7401390808047000c2f485db0046042c23d888527d60b2a23dc92f0dce248a165ca3b110a2234385925d10d5042e51d84c908924af488f40239476000c01186fb02164ff488f410b9476008c38886fd0006132408583390596506a19cd11f1475042e51d911f09920fac4428305019210d40cf8124804728ec00184c90bd2176c08580230cda5074335410b9476042c165c8c32819042e51d8923109d008e00184c908924ae488f40038892042c01182cb00060ce425384ad147622dca0181a925da11ec83b859b0a5e031c257452f91f615dc2db880520a62374910880103c624ea23dd2ed11f61a9ca0185970b26237423d897920821a5447344ad8d9a16a4256852f0b12171c367c47b202914be008801f1cfe173406984d701b512b62c593bf07861bc2253c0031f2112964c2899c8673248c001c2cb0046042c37e86f50df6000c2e48a3b283e1c442c88595094a0ce425388a3240e1b3a253c1e5240e212219cc5bf100a20343aa87bd0672129c45e83bb240e21ba253c89307b23a9482e8934894b28ec45b85bf10062014406904f0eaa1ef419c84a51126250446483d920863a940a185c126fe24d444d8165070e489a252c5bf100a1d5445e83bb14010ce6451893b077626f2001c0190022007c497907703523a4c19c80db08f6000c3848a3b116e16fc40687bd13ae23d420289c713f6224a19cc1a9125e112425385cb116e392a165c023021617a42ed86570cde19b4339892f05961bec38493fd20ee28ec45b802705d222f44eb89c711e90b2e08585e90bb619b4339892f0cde008c22482cb1476221419c84a91f3a031c44643398bd2176c336866f094a427c45b8f9085974efc9a084d7095a392a011c10b0bd2176c16588a9110a0ce4011866d07de1bbc8d693df1239008e19c80230a5e28ec44288c311524ca429d433982160ce4339c5e90bb6506433743398ac2221445482cb082619cc1f7851724f64e844ee8339235919ce01186730a5f2214454810b214e39442f485a90a5d429e2f485e324f619fa73fc5e90bb619b42249077095e11ec7494e518bd2176c33685890b8e38a623d903a9153008c454489190d62242165c023059622a6386870b0ce728ec44288c30a7722f4522940d0a7511ee8a48a4485970b2c2f485e30ce64f142c893290cae009c23d891c8ce7008c08585e90bb619b44548e7f1ca219cc29e8a3a8ce738a43394e518892446a714c5ed08a6213a454c8a90b0e163c29f84db203922a616585e90a5f178c83b867f0786496a165c023021617a42f185db0bda112c2ad85670b621bec2d4867f147614fc297866d05960bfc97e843d0d52067428842cb889239fc42784af059514be2f485db089250549948e7f27724df2165c5e90bb619bc99486728047042c2f485db0892008c16592b927fa19b437d8455214e20ec8d642cb8d9a0fb4209810b088e0044225801f05960cf42a185ad1152035c0de8195033a14bc37a843891530fb42f485e30cfe16b4223844b24b64c5c37a93c88597008c20982cb0bc6176c223809308fe18fc36dc3070746505a165c02307da06a4209810b0bd2004400f80d711520b2c1e8909b05050b2e011810b0022007c06b88a90db60b2a454c3ed0bc6176c223863f08fe066c0de46db8bd2178c23dc2fb0cfd0b2e1f684131c51)) (q (ReplayFast.packedGroup 6 0xa3c7a94a2593321a6451249818d2a2602694c72f21dd0a7620a827705c606a41fb83d1063a0c7c14e80bb01960092692c08b04060992613cad9099e2b8a522c22d21d128ee9db8a9a944715dc5c54a158fce1e9a451c2e311460b72505ca6d099a29aa503c4cd15c528061718e6b115127d60b8838b0d6e102483047b98f72073a4a8c013001225424ebc317072a0d324bec6d70afa1ce22aac4970aaa13f232ac5ab11cd173620182eb20fd09fe13f86548a932b142e68d6f1ac2167c4be85491a9e26bc943909f262a344c6b98d670aee4a0442087e713ea078c5ec85b1083e479488080ed0556453c4eb49f592fa4a1c68993151ace427c6b9928110821f9c2e68d6f1ac2167c47d49b3880626ca4bec9af12fa2f6456280bf016a0aac40c49f1883603d40ea49b3a82233624becac5018e356c2e68d6f015625f440287cb0ffe35824bec5cd1ade15d42d085491a9e078c4be4979a0a2443a2e6c5cd158925be17588388b9b173429e8d668b9b4d14689858d12de16a42e685410a6e239c6b084c91aa635ac6ad84830b46113c27486990af613ec3ef87d50fd612fc8d3851892a316ac15580f103ad15264d98bd9158a2544855833d1ace15244d793270e1635bc6b98979018a17fc18282bb024a344c26489eda50242cc88149799ae6356c64e8979100127a630190b893cb103c17d904a8a9315241d18c3e93bf241c38149c781da000a4d9c9af138e0fb42c6871b136610ba4e3c9c71add275e4eb85b693bb167447d49c787da07042268d671ad6271c2b9859d100a16dc56290ab1ac2275e2668d5a938f414c3f083ed0382359c2b98411135e271c6b992811a26419441d92870ab6356c0ed91010f0a027c64e8e1b0555271e1f681c11ace11346b584e9267e4cf468981390d3213fa4dec6bf0d7617c24dcd1050b7526ce9d8803b08dd26761ed92c908590a7613b829c932f09dc3ec82f9053b0b74845829d054126162d4870d08261c0a4bec5bd12f313346b0496f935e1c2438685a91ae6353c2be869b25020e3c41e884110861f8c3de896f17b2107c8808e1d26ba05e46b590750272050c5ab909d06c62b124b7c57d07b61b5c0d3840526fe4b4c0ef82e916ae2b144a88c3f012214dc2e58d6b024a13a406387ad1ac2120c6ad4955a09e17024a8c5a71ac1252e9e381b692831c2449dc3f50ddd24d62d4858b0e06241c382492f8d2e0e3c9cb49238afe050c9fa47638fc61d8a48ec6230d1617c201dc09f0076000a48cc1db121b0ef40e149078c521bc4325843e9207019486b48fb8ae616ea01bce25006e035247ac4e90b3a146a473c58909ae1732471c17b030a030a46ed1eb0d8904b632680a30919000e001812c9193000c9c7478980061e22461c003257d22f60018de2916f000c8cb4871800621c2458c003120d062e001818a8557000c155473d80061cf2454c003121920ce0018832902f000c40b472f80061cba40fc003103d03f600180fc9147000c9cd408f8006023a178c00305e1227600190c69137000c9b4414f8006053a449c00325b5224600192b68bff000c2ff474580061d12442c003215d21f6001915090b7000c89e48598006443221fc003087d17c600185f0804b000c012476789d21c062be92e8847b47f41bf823c8bd33514648865b1a5d178e300866c8bb72fd41f28ba68a77309c1c68c28894b4ce46928d288897000c15382a3013e1d9a030c003082a09dc18b906f184206bc9c18e87004a018477b444987960f041a440c3800602e40614363800602fc889429d800618249cd406f800601bc018421d91de366a10cc00321e21cf2085c4d1099a368203ecff90d9240e2001c449000623d2008c15325b9000e442887d1476168410c840500fa0a74001857907b2483c44991071d4a10ac06f816505d20e1c008896f1366428448e401180fa21f451d8579043a282c401904f221e2852001c8bd0bd2176c08593ed0006156c25c90650cde46b400883fb0de5004643e91ad00fa004438884a51f49000e10e887d0022000c78487110a750a7643e8a3b0b4201f43dd87e70b7e16ec2bc8891117a14fc14f829c843b0d8c10c838d04390d8e42c89b2843b16b429a889b0e02224c0b2844b0d6221f451d807d0b4216ec40687bd10061e8410c840510b2144c21583a707520f641ed83d5043a0d8c44e8f0913710876174887d147601f42d6853511361c042d085bb1006413c0018219241e037c2f185db0a7218f4224821d056a0b84481895510b602441d0826c912721f451d807d1126086244dc87d147627c49fe88b091271014928489190fa28ec4f893ed116122361c793d290fb01f4503484f8f7a1b361ec8ea480fb01f43668a3b089208640f188f480fb223443e85e30bb618f4224884f00fa32b243ec01110f9213e29b8003109d2236008854110fb112445b486fa5ea4cf2435c0f526c517b63f187cc821708142ed85ed03824f84085484f8b5214ea424c6b10c211f6613b82f905c51b3e1ed86aa888f16a437f407d888e172c2e4807c8897111c22593d68a771c1437f841923c512b620c8704843300444eb401981be1b3a008c413095a28ec2248019110a0c141f585e90bb6004421a853b20920e8c10c8891018a42ac33582a48f1f16c43394701889223d2320c40d0c811bee1c890e88dcf0fac84d46cf9ec2) (q (ReplayFast.packedGroup 6 0x17740fa81f1054200a4988466f8b1622042f585dd0cdd1be651b81e5117119be38485a90de2239c3374045803201141de885d110217ac2ee841f0e1222d494a80b30cde1be4728891a8df3166437985dd0bde28ba00cc41f119601141ff83bd10ba22040f981f5002e07c400e841d0dfa04144a980190df22404447885492a70ffc1de885d110207cc0fa81f11e263c64788885512360adc447cf09252a0a84447889512b6242e0558774919721744e948c18bca17740f981f1012215044a946f983e63d6c20e84190df21c2446589571ee2258c1ac835f1bf5223e1c38e508eeb160c46c4045877a2204022841f1352217444085dd0bde22d42c586ef05b639441d0853d0d590b6e485888f03be2302022c5eb0bca07cc00b81f11ec63d647b9891b012209a47658049005a01c43ba872b1f4601147c990dd02460b6c33f4a2f9c5a468a42ec70b10b92496830803090bb24941f788810bd617740fa81f71352104c1e8843b0ac2159c72a8305060e4ca433788c1111e239c42e4a1f8bd6179473549a9910217ac2ee93dc93330e2418a915a932710744b5498b91d6443c5064987881e0bdc830497387b22a024a1c1f70802100c4d4912312c524de2d48704926313d492b492b9342101c4ac492583563bda425c84b10f2078c433490581f6274a47ec3d90b0606da467c0fb1479231644c8974911724dc4ac886711160be4428489981f6262c4cc88b911323fe42bc83d91c8e210442187e70f7a4924752898712e62c2c52388ce81f714dc07d4639880a2302086c38f071a25ca07dc8b901f6077c47885e50bde49fc3628f05110103ee52088b90c7204341ec8421145e220407d88f1080a16943dc8e3102ca05c47fc8e21135d18e60868639080a1004478927f135d18e61ec922f1c62287c3488ff902b63d7a086c387071a0e3c0868639050a246c21085e50bba07cc0f8918d061a024453085410c7918e608685e50bba07cc0f888fd231a0ba44828925128624ac498840321ce4a6c93f87b302ca23148278638920b3b144c948fd920a23f4762c3f11ea50436440891b0bca17740f981f105fa463207dc41f0bd6179400b85ef24ce3c149d5873523ca430c42a86c506e23d947bb8f7d021204440868ef91ef203ec7624f5f83ee07c48d94f55a4124c42522c39314893d4e0fb81f1069630741a44e1783ee07c470b4f178afa1a549cb4f058bd6179493393d49c4307cc0fb81f1072a38841de8e178692056c70b4f038aee078c780c3db071e4f8c3df4efd83c615dc7238eada1664922748c59f220d226644c81e51315234e200840311a621444ab4e478aee3802722c2eb084d38c6723842a922b06ac48a4e1f82e238c2585c41703e607dc0c78b0a9b4316842bc842b11b21ecc3dd80ab209e1f9c0e885bd01be132408f48d3880a10044694a478b4228962bb85ba93fb0b0415c8fb690a307cc0fa841b10a12606384845492a718f413449178aee393a48ac41f2119244e2cc93da90ab25ac4a382eb13a500c620980308adb0784755432b8bc6251a025c1e10b3500c60258de3001e007400b81f503ee0fbc1e8803101b6158401386570de641bc2b685e50656416c26a92bc8657012c6f1800f003a005c0fa81f707de0f4401880db20de251c013865708ae06ac6f181f303e221541958269111e230442ec1e1122d0cae0138657002e00c42b681152579012e195819f00952156722828d1c910cae4a3832b0869178e520865b13f90cae025832b07d20fb448d85ef21b23a442f285dd001e07c400e8ff90c7a178c04a80d28bc7178c148828f1f4d178e780828d1e05012e025891a8867289434b89808657009c84683d307d20fb419585e30866291c70f8a4711fa247c2f585dd1b42223a2f1c5e307da0fa41e989930096223c7fc843d0732012c1c3891f1212161418a86e3106e20f43d087991d5a244c42a88c103c227d448b8531122921562f7845290a303d416e432b804e42341f483ed07a6067c007801d12a6034c4238851110e1f0442087270b0a215442e85eb0bba17bc0f890d90cda3a4477e8f5306553bf67d48fcb05163c124a9c9530122387e2f585dd0bde241448f86a90d2e19b480049538bd617744a990d9111e247c47e8da18f822104393866d123e161448285dd0bde07c434b86a906573f8c7d8832b27d1254e2f285dd2465178e1f683e90bba17bc0f88da10bc6223c482891f11fa1aa434b8e1e8bc70fb41f483a30bd607cc00781f50bde07c400e90d91dfa3a442f180d3020e3dac7bd8f551ebe3e7c16e8f17065a0ad44a94e1f9ede387c7ab4da19b42012c47e4da180960fb41f483d3111e241448f85851b421d7442186972271368648f85850bd617740f881b90cda3682025c1f303e2012a77ec5eb0bc617bc0f88efd1ef63d546d08e9112560cb47cf506f801e005c00e81a901a600c2830c1f503ee0fac988920907a13fe64c9869714813d864c5869714793d4e443869710b93c2633483f926213bde20883ef211922d6445937911693a9e32d90409c7317ac2f287031c721bfa2fac3890be93a1e2f585dd0eb60fdc33593109cff07cc0fb912a9cd7504433f80dc9ca3024452345f58bea3a9a725c4010806255a71cc41d0cfd38a675d8f3308d23cd270cc86703be211a6f1c1a907f642326d0cd9b1eaa0a2c7b54d9b8522) (ReplayFast.packedGroup 6 0x7de00b80310c72268420481f711a918e6725892a87ff0ffc00b803110ce0e6c72843ff880a2c3447841f7a8222202010c91b0c72008431c866f002e17d44ec828507fe17942ee85ef03ee0064724878927e6231231cc01707fe2492010c91b050a19bc37c80170bea07cc0f8802124fe0e6c31c8b0b04c90086142866f0df2005c2fa89d907fe17942ee800f03ea00842f781f71342101c204895911aa499c50081ab26ba249c35389cb118a1aa436286b70d2e3f9a37cc017139a219c4458e51080e0e6c4d0466f802e17d421088b901f619bc45a81e5128519be00b85f501f6108414280191c090cae1fa86ac85b70fcc05940179102005c183891a802f22042f585e50bba17bc00b832b119a0b6c95683fb0cdd0b6e4e9888111720f6448a85dd0bde17942f5832b119a0b6c00b8a1113a62204174896b080610b43d9904f221e23c43848a1e86570b6c50889d305d20cac4a3896b08061be24a3c881122b0bf448d46f9917215e41ec8e908657005c6f189931102284416d80171bc60fec48a88f107fe16644e982e9221e413c3d989fb0972251a16dc01713a60b6c51b86f903c6378c20f88f085b70b6c00bc91b002e17ac2f2888105fa19fc4e980dd23ca2064084871101f6065484e401791020bf44b585dd0bd60c0c3368a411422274c17485e5002e17bc00e88f1020a039c2f181e303be0cac46688b9268a1aa47fc8f2e8bc725e4873432b865623c42ee85eb0cda077c2f188b909ae4eba16dc5a9110217942f78709268231844d48e3902321bf429b86c505b60e6c5304c6191022d5e2f585e50bde2064a0893cf030219fc72149a987f626a2585c09105b5178e4a38a370bc623c40f181e113a642ac45c4a8187ca1e1432d927c926f107449b4a2f907a210c3cc87bd25ed00a61f681a9005121561f9885493ef0e3c96949b58aee2672133c5950de500e6136803904cd265e093804d0e251c6602680990e3124369bb91008f272bd41468792906b002486b482d8146128487c44eb8b2606a4275856f267a427c096850f0ee91f662bb8697105a1efa3bac3fb26591d1630186010dd513be0eb81d50ab6243218fc30325890b760d68893270502dea0880b6853b167c2ce8c62816f0be413b81a30e8a2e7420284ef082a0be49b7827705ba08e418f80b727060f441e9829d0fb226d44e381a30eea30d4633838f0b4e1ee40b2837f0dea3e023bacc33080a1a5c1c78e3116351d1620a82f926de09dc16e8239063e02dc9c183d107d6068c62644ef882a0be49b7827705ba08e418f80b727060f441f5829d034613bc93389de89df0be413b81a323ca20d205bc41505f24dbc13b82dd04720c7c44981ad07a20fac06080b7019202ac14e87d9136a271c0d1899709de2e740c591d489df31342778c61186a2c74202838f0ee913be11c8b1b1866438c635814b09de05ec3a24997882a0be49b7827705ba08e418f8893035a0f441f580c1016e0a740d1899713bf2e7462681df1635265e0c591e0863f10541df831d063e224c4cb49c7882a09dc16e823907f2271c44981ad1d6d271e1fc841504ee4e0c8758996936b0fc403049af87b2441a4d1c5bb130f39744024971871e212a4adc2bb254d255e2fa8e86843b102470f410b821608724a9c14327ed209e31d8826923b07dc48e46fb881a1bea49ac3f51a15247e2ca9384894715245ab412d894604b2487c1ab1bd9242e2038e02843f07ac10f49098dae41a2482c41d1cdd24060f1922a91ef078c90748278742209a159c1e3056514b62d8852c919f0fe471548cb874237aa178c5ef05e122662d690f704fe26f244ac5ad137a1c0a447c5ad110f0fbc20986738e16277c3394879867a2c6a39ac735138e479242ec57718f1212e9e985ba908f1c2449a481f87f219a494146a785d23a1c353887910ce079442346a785d23a1c48242af912a25640f280fb12c5006600c894703ea07c417482af11021a9c40f89d28beb0fe47aa85f4903f0ba437c88b901f6077c2fa81ab11e118e64258e1901f623522fac1f503ee01148944019928e0064157c3eb05d204369888657004e00a60fa81f727f10066086894703ea07c4174801926220a9482383d307f20fdc05588c50052207c4ec4029918a02ac17488b901f600a420185f50192223c1c382af1ca2247a157c1a5015607cc0f886d701aa1d4c3ae884320be0c9c1968751055e3d422fac8b9110e16141c788d8805322e431c89708033251c17489d30bea006401445f585d2195c01381f503ee44a4014c88105d207c40fa86a7005222e41f888c50bea290240fc89f0c73161475780d4821b04344a3898713a504364a382e9110204340f881f50d4e22e2086c2e91102214442e810d103e0e1c1cd86391131207e0fa81f3082a0b7c2ee81f71ca239fc48f86f507f2395440f410d821a0e3446983d903e207d435388990122232c78488cf1b4223da465c5eb0bba07d40f888cb01560a9415083f90cd5232e46988c1111d22660fa81f1123e0fe478482a11216243a447c00f002e008400e88d90eea15e44fb410d91a607d40f889b512120fe47848e5107420a844d1810d1215217617481f103ea220435386d900520fc444c85f58bea246c4d7839b0bca17740f981f1231a246a2fac3d90be921561d08e168d4f0fdc35346fd8bca17749de40298bd6)))) (q (q (ReplayFast.packedGroup 6 0x22be09c933a9157111422091fb216a2772453c10d1471229608688ed08df206484f933d00764792086c8df0a6e0434237932711651c3e222844311d511be46f932711be127c33b88a5130a1ac445b88ab021b11bc457810d0afe111438788a6915f237c086853702864cdc4c448a7914e11bc29b88df093e19dc45287d71412110422184c30b4e037c8f288e8914f11bc29b88df254a28cc24f8677034a229408684450882110c4be87d7097e2822237c46f0b4a04342bf81a511be111422092a5130a1ac428c81cb0fda1b5c3f084fd266e050c4cd446f914a237c45388df08de037c0868441114a110c9d8816500ea15fc22289850d62147c3f687e109fa050c99b897e914f127c4c286770d6222dc47048a591be132445285712369229629b8541114e279c26488df254a26148da89eb0d62163436b88a5034a23340e548a78992237c8da858d0b12229c2c588df115e284c2d184cb1406261436b86b1039522be29b89f309962822453c1a5114e132c45a410d821a275429e88ae916f111422084430b4612fc9af85188397111422081ca915f4a944c286b1264e22bc45b8413034a4cdc4c18a270dae14dc50c8445088219d434b88f111ca16940e548f18a8216a4220852d24fe269c6f2838b1fed23ae2bd85ed892e17b427e488b888a222a471c33d13dd237e08689d4916b06944554883888a110445a45018d321402086c883021a27fa46ace370c7914b68f291c70a5922564968205127d220e44a84d7110522569a08894829f03b40a7933a919b168c4f148c98d4a421a42cc1710cc643ec28d47d3888a4a043aec69b2265072e42c9242821b22549a084c9119222ec2c18537146223342228441088623544d8810d067e252435880b1092e1f243e987eb0eba147c28c931b02ca072c40c88f291ab150446488bb0a6e28c4247853d1442137c47988d383be0872466c709112b14f444a48c98a7a16342479345112a220c1fd89810e124ab497848c5a42213f2325c4950bda13ea26fc709268203748c3862909be4eac32580dd0ca2179c20f8819230e16ac0d5858b26e21bac83c852b0a0e13d2461c41d0bc9225644a8a4291831a644914895912a288245cc317072a183a45bc5850afe289a45ac8590fda146a371d1330dc522c63c2865b107e1f3c24e470f8fc213f221cc70f07de10449d881990871003e17c800e914327143c188a08feb1fd424b48a987b64dfa44fc6951c9d22763d78e5a913728840aa88ba913316044ff4895888a224e34a88918afa223e89980e8910b15f4442488b8d2a15f427d488788321792442c44508861b5c34a87f7a4be1fda440c3e92281140628085470a09219e2cf884a83bb0a2c0ee4863a04611ac80848598886111439c4855882a4722396c3db0e5a3802428c065105d211e1b191e901511e260a383628e7b1b6419186970cea3dfa39ac18126c6068407680f103e919ce20983ef0b2a19ca397c41d05f2426237ed2952686345c976400f801e271a16ec00f05b919ce00786728df3003c44346a9801e223a353c00f112919be00788988c73003c39a403b801e00ea2ffc00f12a117d60078d288be3003c47145ef801e26f22f5c00f120d1796007884680c3003c030444b801e112a1b1c00f06c5030e00780c28433003c10c4003801e000a2eec00f1191164e00788c2887f003c45b4433801e22c21ffc00f1bed062e007818a8557003c15542af801e1cf2145c00f115109a6007872e83ef003c48741f5801e22720f9c00f1135053e007814e83e3003c449410d801e224207dc00f0bfd034e0078884808b003c42c4031801e10fa014c00f0be100960078024803b06f40df83bd0033156c88040178aee167c2679400801f246c00780190052005c00e87111182220200cc9a9003207041de85dd0bde2154354853502aa164c00b85e503e607c48c6839b0d8a1c0c2b18510803317742f788550d52005c2f581f10866255c33690411f6a00647f4402189aa049200cc28d0031007600b80451bc5003e00b810d12360084018800f1102005c0f981f1012209a437e8124801f005c07d85f5001e007406d80d309ae4d02018c021123600c444f81f7123607c44ec83e703ea02ac06a875d1086421482f926d118a1a444e183a11bf107d600b828b074207d2145c9d9002e17742f781f112ea1aa434b8f6f1eae3bfc1458018804331840fb891b0042227c46a82af070e0e6c1d089a112ea0c5474a910b139614d44e142af802e07d67288866804331840fb80211236005c2f285dd03e607c48c688b9070e0abc47583d9002e07cc0fa842b0f66413c4c58a0d12c6169c0e880df25750abe1c3888107b210ac3dd87e70af223640558017012204946d084c90b7a167c46f4031802e17d401888c110cd07de0fb83ff055e219a1ffc1f71236005c0f981f116ae0abc46a88b516160ffc1328269074226841c386fd12ea048c18a80df258214dc4e542af802e043601883eb021907de010891b002e108444081f7117203ec0f288b5147a214472883a10b0a0abc7b0838725a60bac00c41f7910210840fb8b0d07ff246c00b81f303e20ffa0fbc0171102108448d81f303e207dc45a8b0b04d21bf49a041f7910216c420f801710a217ac2f285ef0cfe4f443834021804207dc48d43ff96164be20fbc01707fe07dc20088d310c5) (ReplayFast.packedGroup 6 0x443a277c0190b0a1b5c0d28882819b0f5475240bd817a033401244eb8dea17aa25dc0ab2629127634b872c888316842cf88e0803b070498a83bf077a02fc05a801c87674cec0638597229e051c45a410d87121cb203ac3f7251d0066453810d0ae628841d988bb021a006403a84410b5a13aa220c5730aea280c513829f1111043600c88bb00ea043452143b9888a110c0d385a1240104361d988bb0b321aa41d988bb077211040f1810d279e2132086c3fb268611bc46d81c111ca22cc0864441876622ec99e8139213e111422188a1279e051c27e88d70fbe069c2d087af10d20d8c0c388651c690ee64ea83b9267e22ea1dcc3b90756167c2d088e108de22ea1dcc38f13290ece00c8a3080eb01d451842cd8b3e4f0a03ac8a70aee1b5c2228443059a069c2d080750f5a21041d988850f7e0ee44e2820512ed0ee685588e30f0a22548db8a20876701d42d081a710d222141f681c110ed0b369e788f28523107c3618e0883971e141759162821b15d4221810d059a125a086c4450f9a1f8c43740758b4215dc1d940199176043400c887b0c72006403a886d03964cf409c815510ee0b3438740759112226403a89150b3a21b40e584430b6e200440288570f960fdc9998496839713344394075911205540a9889910ee1f4c42f40198c72043400c833d02aa1e0c86481c1262a0efc1de80bf016a007403a8899140615d451f407581560434222844300ea28fc4fc88ed128a1b5c0d385a50cb61ebc3e4849c80eb02ac22284430b3a01d40d381cb0dae0ecc3d787c91155072e2ce89db03c621644db81cb075a0a440d043ad82f606141b14291812224820e5c387075501d614888f8803b30b44a382ab03a9006631c81cb0032007445288b7267a427c09c80ab088a13f43f287cf08de236c3ff88e0803b04344878a1b0af627e200cc10d003215c42a2854d242a41943fb8a3e803300640a8814700ea007447c40758032051c0a88139088a01d427e87df0fd60a440a9810d075a24944c643ad82a6051c0a88139088223d40b28943066f251c277407591ca00764a391e48033043422284410032286c51388e513de167414881bd003a0fdc0b2893f0a3642c43c24019821a01d451f89f911da0eb405f80b5066e00644e743ad821a111494381bd131a0fdc34d894509f644c425d4337821a110c05580bf016a0314155894513e2196c4b2849d0c364d3a03ac33711f2280c03a80bf016a241a03ac441088606fc0de801d0ab60ef40b281db01be285c2668074866f1674222844105224a1c0de83f7066e1fb428d8165003a24944684337888a1f8482984fb0d3625ec3c2892c852302ac05f80b5018a241c22188c71162236a00cc2ab0031072e31c84450882069c2d281cb1116243c2dc8763113624645018291276a02ac19b851b0fda1f2c3ff8a16866f4ed40b28171136e12bc1cc811303410a4622284430272054c27e88c513361f943f483ad07721f3c3cf88cd0d321c3c24a8291066d2466445890f088a427c99e81390f1213f448c87de913718e40e58a2711364cf248cc5a5034e111422084430fd61ebc432851a8ec7072c3b18a27252a24fa3b1c88b121e072c2d281a7088a11043b1909f267a04e43c484fd118a21948a187de8ec711144a780fb060a0314257811b276a26dc06f8139235e1d8c27e45b98c72222c2dc890f8ae615d44f745b98c72222c0e585a5121e1f7c40189191406276c0f188cd0b712466222933d027213f445081e30b75243e44581cb0b4a069c222844108861fac3d7851b121e427c48c490f921e4cf448cc92713b5243e4328788919b133450b486588822192445c1cb0b4a069c08684450882110c51f8a1b13f2427c99e857b0f1204e427e87df0fd61ebc28d88659c9a3a340e480651c25072e2d281a7021a111422186d710ca419494382bb0ae202ac3d781cb11061f2441b86b102ca05c444588ab0766251446689f89157110c49c88cd13750ece36b83b2911719044d287851265219636c86d70b4a069c22284430fee485448787af11061f7c41b81711116260c1f089a7095e0c149d486e08fef043450d87f7131918e6086859710ca0a7c85580c720ca070c84f933b229e0ef40a388b50c7223b451f88ab143626340d387f68c7304e449589430c7122d60e183bd128e075448c817f116a0aaa4a3c0f101da00924a1c44511ca1c0446846398c7223e2495c59d0272069c4878a2713b62314493c1e31c99243e0d386d70aee0ecc493486590ca24542ce892b067a243c44486d70aee0ecc434490f925621348a7890f262924ae44488771076249442f4859888a110442c4927938a1fdc4bb49258afa1f4a455c10d0b46283a3fbc6d7088a110c2be869b0fed219643288aa918b111422185731189219619e933d027224542228441144215cc27e87df0fd647ec35b886512370e6428b4915821a21ea455c8a713aa1e0c48a88ab144124560f1909f26a22134487c0bd120f0aac40c48ab8b3a11142b988fb11560eac40286c9252d23c6078935a8767111422181a703c648021d5c445088616ec1d98803075a0eac3d748eb8aee3ab43df48df888a110c7508e9d24010ece222844310960ecc1da9200919b196c24e414f829e479245bc46f11c91be62c886f8916b1594423414f81e2053a00cc4110032477a459c4cd11c1)) (q (ReplayFast.packedGroup 6 0x126e2ba87e70f62126a507c4cd16ed28362cc86a89413167c4264a0795e61e1454d49fd981a1e145d7494987ce252215ac2b513fa3c7415b8f1a94073da47cc82b71eb921f6183904a84f7136c7ce420f83e221ec15382a504f621f41078028940329741dd8a9a8457167c11542b59fb63f0c15a8f2a83d31c2c0f4497f85d2048205dc87d0175118e0ef846289fb102427e422b8aea28d2029c05304552386266897e8a5314a447049ff87e24b8a008c3a100212206206888093f31ffc57649f7882a29124f9c1e51b41242e20f890a92130e3c48447b9880a1ee2115c61d045527be0f193b280c30fc403043ff87f60ffa4f5c403080a2eda4f3c403080a2efa4d9c4011365278e2bb83db1095276e2bc83d910952766073939e93ab0eec65149d387ea07cc37749cf9b0613346c449cd8aea272e2b98db6938f15e42ba8b36938b167c5dc49b1880626c24e1c7bd133526f62cf8bfa8e9735443c28c94800f1d2c00349bba21e36224dbc59f0b422f7a49cc40b127105ae0b5842a93630bac32d89b493530fc442b49a7870e2696174885693431b3466c499b88060bac4fd499787ae3a924cac389062a45b24b7c3d712dd264e1c681cb87b6072a4c6c0e921662282489c1f120f5086e38f8aca807f086c01f803d1225215e829885693170f9c2d086f89313037c0b281cc930710349fd4857a53a215a452d183114900ce02380329303189c43d497f8b3e4a324bdc32d1e6125de34c8c0092eb2a84320496b879604dc43e49658b5a37fa4b1c44920f5222e100888a92b345dc4ac445988b201b24acc8f312af189413648f384da23cc132495184da121e2438264929f1f04370894987c22d2a17bc2f704ee0fac95490a4928b30343e08b06928717548fc493fa09e200c4124773835a1dca488c201122241ea304c2a70c120a8205dc025017602a23cfc79f101924e6073815e8b5f16bc0c181dc92670fc4838492d8b5a198433388330bde43da495c6cd14b905de2d98c2702ed249e2ca8592924b167c24184cd0981248e47d8ae892431d5440288fa923315cc7558755100a16ec34c854f12452456157866e8e771c4c39d490fa0a241aa486c5790ae62df247cc5770af22d9247ac5790ae62d7a067c0cf095515a62b492bc91e7181431e48e18a4e2382476cf831f0e11ac76347ff8a721ffc2d984e3184e3e1203bc27700ed23a6202906a91cb2b942668ade91c70fdc217415f8b42057a470c741238e475246fc83301f9194632880a7091923762d08bec91b7167c37c48d7a2be348c34a8d1a91a32b6c2668ae0919b29bc53380e914e90e1618b8384918f15dc2b98aea89ff1a5427f48c5a026502c80241dd88360772431c8631dd522de8bb91c72131061e13b82f520f6020470588b681030e8417a820101024d220bec80d0f7a41aa065c18702f902ee05d80ca911b0f5444685bc91770c7489448b781760092433c40110cd22d61e38e1d10f922c62b9857517dd1ffe3ff88b11167078452e48b1a79e29ca453c6950d2e2f2a44dc4d1220505f60be80248fff226c3ff88a702a60e7c2799287017600940c381a101022a1a453c89b2542226c19e8ae915e62adc3ad88a71157281c56e48a7a50221043f393cf14e6168488148a590fa0f42450c59f099a440a44dd3cf15a622660f18a72912b167c26689ec8e3f1334566401187ee00422e9c71f0ba5222e2249299069d2226100907b054a1b9448848178476205a442c5730aea36d2065c0cb0049220e116929a90f7199c330802890ef0c541c5910a90e71d8482787b30d170f6c197937e86e70dcc3458e6c90df05e40a3890c90db0f7c0dc486982621772432cf031a59217e2cf8dc88fcb100c3f2413187ee04c242cd14f0bb90c061d18301282d1f262d087c88e8f0bdc3a348578eaa4132427c83d062a4c723afc75f221d21361f286f8904717842f393d48fff054406593b48fef101460240198032265a38cc0190e3100de00c803684570064115421f8032087a003c019000d1c4e00c87128ba700642e9471580321c523f4c5cb1f211f962008cd48fa71f1446e47cd8af22e123e4c59f17f11ebe116818d01be2a0a3d6d271148d114e20f81ab07de1e3c38584531cc646648c34167862e059a3b1c69713ed00ee99e803b213d1cb670d9287013e0aaa387c40d072e505a27dd04f09f513be2bb84ee8df349b485988fa8d1f424c402462f81be208c2f5c803144913be3c290b31469137e1c6884a88c7101417592df09f511162c28753106e50843e044418c5246c21dcd3410a82135c26f43ab8c5e118a00cc441077216c43478019114e15e4509859f07560e3482e89b0888311044ea43b9877223ca221c84f101911061dc868f0826110427788f90e16110c2d686f911ca17ac99288d0888711041dc84ef11f21c2c45388e90b3a1c3a220c68f0032229c2bc81a5088a110c36b92010b3a167c220844d1411110645380190af2111422186d70d1e069422092008773229c34780190af239341dc470f914e1a3c00c857911bd1a3e00c88a703c223cc453801903ca2754277d3cf146220640b288a70b3a13bc52181990a2d18e62c880450dd5118e86184630c3701948ea45eb8032111446045b98b221bbc37583bf0cca197c13485f522aa0aba27ec3d903be05c42d287b889e313c434744fb83be) (q (ReplayFast.packedGroup 6 0x1ef430a468b8e2208ba30acd0308060c0c6f085810d1635bc3538b8703be346c06680ab0c2a350a353d1b707ee0aec0628dd7132a350a345cd03064b1c441928b870cd7077c3454325897246dc15d91651bae0c946a145e787b6160496543b187ee0aec3358c67018a179c0f381bc84330f341cd822d26e64394479863b04310b7618191e510322c3412280f101da05e416e43258d624a4a0e5c03b1cea19c466481cb282230246f087111f4231d417e8fe5084a400c1cd83a11ade06346a141cb8076332468181cb18122c346b789931bc1072e6648d030076378473a81a704e60bac20185810dae0f5c0e5899d229a2a040ef8837107e2e1c3a88787064a4d3c1d88d428a0701ec0124459862e39e21d8c0ab250d08be2d8841f1ed906d6102831720ca054c1f98aa122c900ee01d9295170e06d4a088c0903be003c6b7841d0d4e1d620dad295170e06d460493cf23ca20645868ddb01e203b40bc82ab1ade07c41178d4312261cac63a422f810a08bc6eb81f518ea080c02041b5a52a2e1c0e381df03690b766928024845f1adc94992eb045d020617c82770101003e20e82f904ee0fe400780f305ba18c4875820f047619f4397436f98a61b040f9422f8286237a01dcdcd0762504460485a7080a107466483d700762e1c2c180b103be0eec1b787530eaa413c3da907f11b23a94174838712c500eea088c090b32427c99e80bf016a41943c180ab02721e246a18dd700f603cc34c8883007635bc4cc87950f361e843e789f5092e376c6d68c75019608ba01dcc75073600ea1d8cd031b9a33241d88b8708c630242d893cf23ca206482e8ddb01da05941558d6f0d6e0e3422c8d4307ea222c20187a106ca31d418988ca88b31ff43d287b712dd0ec66648d0304e6100c1eb859908de4cf48328783181204e46a18dd7034e15ec34c83b11ade266418a87950f3a1d443e885570a050ec62cc90651a861e0c6eb8699071e4cf409c909f0156332468182eb12de0ec43da86570fc21dd482290f326ca19fc4b28dda845f08bc22c4ca381220bf408d42498e2a0922489c14902ae009246fc699133122262cc90650f06220e97692ef08a9216e20e8de105f21a9c780888907e2350a413c405194642546a1468b9b9a37842c1910f209e1ecc3b09053229a178c892868b0cae0ba41c393751a851d6620283d90856378c3da8ddb0eaa237c6a18eab0a6a375a0dacc09080a37342c18d03221e039c3b0904f0eaa1ecc68d88fd015604e40da8c750e56350c1c78eab0eb2375c6b78315258214d46ed475987f20f641c78eab084e375c174859118ea1bc4377809107361984333869d0bea216c8f9826c836b302420283f907b210b446082e9070e0e3c63a81b51a851a9e17c82771a222a4c61080818102244a1b7c3bb0ea6413c8878d03083a169c20281cf02ca074406f87590f9e02c44418d6f0cc60e346ed836f23160ba463a867b0d4e14d46eb8877092e350c4138dac910737b41c3838f1a86220c63a4ded86de0ba463a8deb873642824b1cc750f5e35ba395c30304020e844b146e599ae378c5de42a987f20c0c1d081b482db0d3c37282a8805705b4395802a9bc70e3427e48c1a6fe10ac2018bbc83df13a44604007800e05120f6c1ed03de1d42431c64510c537264a992af24d513fe27484fe913b13a444e4da184160092485c8390f661e2c3d0890a9a3f168c9374c1d85d20492445c7b312dd125e2bd84830996125a291c7050e0646ac31489670d8a148c9b845e587ea17921a1c5a30906132ca03418d880a069c18a8908825f1c2c1a1403ba67a427c17e818d01e600ec1b1812f0681222668f88a88c2b263c30a8657070e1dfa30ac20120f6244460e8448829b0fcc30a814d06c6070a0dac889036a222a694c2f92115068e17e81a29a470e2427e4d1b8b064c6a45dd0d522d648e2318c277082a22ea047c08f0c62111a685c675237100de093803699470fc417c8e9f00c21ed41c388a898cf06a41fb8076948b10044ed42838d6e1f6206bc28323ee2912050c0a101ad318e2bb914c98c315dc6e04c2d8b6e42d4839424d88121adc1264beda0a22d5e1eb84031c890d0e209834306d527564ea8b5c96171e1c14b4ae193362eba56bc109213d290e1fc8a4295071644372851094870c5c6298a428c5b259c33f862d0df529862d8841f15ad294e2668dc88f631e1442087e70f6110de20982fb0f5e10da1b5c3ed082606a438592ed267a427c93d85170dfa464414d852f07a20dac9874a47a1be1d02522c8310e8124e6266893894870c5c20c83930ad607cc360823521d1062e0c58818948309f450f4a3f87960f041a64a3da0a60f6c72386e110961a4432b8387140a4dd45874a3995220eec52941938822031425c8305276a156ca0b8193220128de3c28cc48e1f0c1c3874a35840224440da834e80cf03d403389f0888b1ecc22289fa91bb167c46e4a3387ae0f546444a31900a08aa1cec39d086d289e5d7865b1819288651d8f96943f10548a0466b87ee031417c908b0cd60fdc13b80c50c11286e2668bfa8e571c4c3954a1981de285e0798024925b2f943668bd891bf0fe420e82f904ee308446f8561004e4e0c32b80c1208e1bcc07e820d0d3e0aba46fc41d05f209dc496920d208e030410688de94270f5c57b4a11859a2f223d8c5750b75) (ReplayFast.packedGroup 6 0x14d454c8ac104e6196405682c30ea204a410f46e585d6441a36ec6f9249220144f19053070e0e347238857147a1a449458a588d4f16741ed9389220d1a861668aa48d3b20144d291068d0f20ec97992868ccb15e44d74333866607e432fc26f0c6e1b522b3d14f267602cc0a383bf0ff2197a24bc1ab083e03748c391e5092e20620a7c5850dae0f74058814f0f0a20dc42087510e4e4c1a258c315080e44ec258432f8d2e1b44414882b0fd6414c739428988164aaa044c31507ba1ed4044879721d9090e4fa87a921e908f698a8155041d053e32d80b104861e12044c6d70f661ed43a89053051100ee0448d971a8600ec0718de0807700ec0a783030eb6220c0a782f9047a00ec2b383d505d210a43da90530606157458c87c10cae482a0a7c23d282208f401d82e90612053c1c48b0d1add053e1978d03080641f40a7432f81c60cbc63f8b2d0806332c3b14567961a1f1a197c6d707aa340c5c38403107209cc0d2907d0f661d446eb83150d4e35ba0a7c14f1bad08f601d82e918ea0bf41c7823d14ee41f42b3423d94ee0f5421687b520a64a0411e829f1bad08f61ea8a77085a1ed411e832f170d197e01280ef0db908f61ea823c8acf30246eb81df053e2e1a2b1c57d113900361df87dc8013003400481908ac30b3c711455d8222479224bce631be900ee01d8089860e31d203fc08900fe009211ecd030e5e302211bc3030ce1042611e837a820304248f240299c4e0c0c10083f90de21bb408082370ab6158434f8c530e0a1c0c3148028886715842b387d104950f1e3e58496837706ec09c8279834209b6049854283ab0a94153820b078e09e4155910103aa158c078891312d5038e21980e304da02743858d96886709b40f4803a85bb0c148fa40e381c6199432f826d07f219a40648d2908660e1c16e8a92886709b433480c90d42479440c8179128e02142d8826d083e38749e783f90cd20324694908703561a1c62984331c6e0e4426a81110a5a434c0cc92a318ad10ce33f8a46826f0aac2ae855b2202075c1e280f1128e10cc09b40e38cca197c60486fb03be0f6413683f9019219a4694848f102a0a1434e8cf312c2335c37285a7071a1b3441387b90f661ed4827875503a2038c29a8cf90afe4c6c0db81410032486234ec1df07b209b41fc80c90cd234a434e898f15261cbe3cd8dcc8d3b077c13683f9019219a4694869c8df74d0c5c34665961a1992337c965117214d433746658cca197c3978c0904da003c681826d001e19a4064869d0d43263c63a469d87b237348b0879a8cdf4d9491a867e8ccb2e1c94a826c8cbf108401d463f8342024473b431d81de4db20a5c31d02964aca1c8c0c309550d0e1dd8875068509b663a826d1b2e0c1c997437787220c5c973863f06ee188c37d450f81220e6c28781a08c731bd499a82ae88a7114c8f245f5860e05ca2dcc57f062e47fc1a581390d22252a04ac09509aa047a136c639106636fc1368d6f0b720e349a18b8703be44943d9904f0cc6376c13f85351a8621dc6eb426d8c7209b42dcd411181109b64198dbf0c72373466483d70b4e31d49a1823b04da2e1c6a1816503be0e3c3dc44ed89da16e432f86650d3a0abc2fa4639906636fc6648d030f4a19bc6b7863918120e3420183d7279e415c40c816523ca037c20f81ab1ade340c3d2840319921e2c3d082c50cee1d04358883106ca1ff43a18313237e350a31cc38d26862e1c0ef863916ad13ee27d87b28cdf19bc5868c088cdf332468187a5080620cc6df9343170e077c8a988331b7e4d0c5c381df12da340a31cc1df138108ee2ca8395062e08ec9ab88ff10b627da11dc3f5083a1a8c11d44f192a64b441d84249840e4a22023c047049113b633c85b90c721a8433e85f484ff09fc32f8665122a17bc34f84f084ff16549ab8679124e1a8c33e866e84d30e840d0423b8d3e09a415790e904fe08ec0f9426d873609b2275c91f0b2a19ec33e82af008a13b4288426d86820efc048822d05fa32bc13682650c0a09a62ca84eb04fe09a2445c1652799220e1c78c3090b7197c332826885271994493425984e6266c12c829290671084247803a904f071c67f879b1b8d1f462758702807f0fec2cc9301007d1e961758cc88f3b38ec87d91ae8f3725e44604795878a1d661e5831b11451d4e2418d1e8e6b03b4048891303411a9e048839b0e6919ae5f6910e8c2b019c345459385f209dc2c9895a88b30e5422c41b5872a06d201dc03b1b7d0cde17e8dea80cf0be413b8066817703144a3833702fe02ea0a4c3a10291164e1fb8131018a06f46518147143106fe0a881be841f0eb40d04149810205244ff420d87360c0c1fc8201062e15ac1a4869f0292083a01dc03b1b2d03f61fc82770546422c20e8c21041a03f433e867b106615842c943b187be42fa192c3df22fe1a6474741cb912e0dea01dc03b039618541929411181237842c083b105f209dc10c895b170e077c41343258cae0c943458c08864b0c946b78de10b021a9c5c3866b1a050c9663a8d0307360c0c5868c091bc21604192882b20a638043df8691140a350a033c9f110d6106c07a817902fe019c0f88ca28c2b185463a472f83be302230acde10b021854a088c0904320ec61d88b8703be216a10cc0910606086230ac68b181237842c0914d107a210442187230e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7140dd8083177e168455386410c5a0cf459f8c810aee449c703857720a64dec677869102d9190631685a1082621f4611884d181d18b61829172838b06ec04181c50c5a078c0f28af9040a20ec5dd8bb7131a2ee2316cbb503c22cd454f83f301660aec66f8c7b059a33822fbc3f107b610142d085770b761aac4ed89a71009071604181bb177e16842bb81c512d2339459f840507b60a062f586f9209e17040e88245806e1d544028a24806f013401b81b6838b2a9c5df85a10db216cc38883f302a608140e282bb048a19c41ed8fa10df24ea20ddc28103750d2e53181e114990a067428d06848f0fa438584130866220418b839f27ce190494d86c10466091c8ff834b12260a040f942a9873e0fa40e781d102ca037c0d0863f00f602141e591bb117906ee04181bb0552078c0f08ce7267e2cd2154cbb5178207943164007805e001a106c387109506ee04182a9177e341c2d085b3154e4cfc6728d01167e10142bc8de307b2096c34989db11ee494466c880505d20e1c06f8165126a1d5461281bb253602440558233046a047c1068543190213540588cee8553020c2fb82a91a0d184e2d987ff274e0c3429c84e527463f82154c5350d9e33b445c85a10b7620343de933f19ca33643668b3e80530e8404882a9060628d496c861300521a7c4c046cf917214d42d08ce519f633642028573071a276c4258b3f07ae1d6c64045f78bee2f02316d33f15f117de5da88b9176610041c6933f15f227144ed4245976a168412243938aee1b3a122cce319ce47c437c408381060914316841f10320e4c690822f0e1617dc69a8d4519220b3469743938c5a206420f8245010634841c985f7860a0fac0cc843487270ecc1c98b4a852316c420f8e1d0186479426a829108fe0494300830717250e4e2bc85b10ce6107c70e881902f2030c8f280ed055602140b28b0d279e34d469f83931a26351435b85f71a760564020872f024a132426a85b70dda349a397c55d060e353237dc5e11d451a366488d2f0f0a3512098c1ab02620fdc437905d1c3a399445a88a5037a0f443a091ab03cd18b61228ab686771a341904245810606ac20f85b10c5a4d748f288191c3a03b41558913010a09141f4904910fa04042ae83050ca60f4412492890b66084419d8b9308fe150c8eb810b118a3162124c3ab23ce1d02122c24123ca091440c80ed05560214626918502020922329d1e50b62107c3a18e6308621d02316c41f0ca618b47068a868ca74f3c3168aed083e4124185881902ca47942298b0d073e16c40d58c1518261da405386530b6614fc2718c2702b6167437d85790b6e200c3f5872f158a1adc28e84e70ade163c3388a3b1e1606ce0d98f388e5f142c6fc82571f291bee25186b70b3a2e2c5bb8b670aee0754376d0b51d69194e52e8ac50d6e2ba42fb8af28c5b020c56945f7a386498a2afcb6516ba2c8c5048b5e89bf2df427f8b8a88a318b432988808753200c3f5861115d10b163a58d4885870b1459741d58b3e133c2db416da0a61d541f380d51c4a1b8405581390cae39ea05dc4071c29020e0418ccf010610842d993cf161a1a2c2378b4b080615e40f283d90176167c26f8d1282530e3416140bb83ca34cc686859d071a276a03ac075097204c40a3855f0175020e094816d0dda075409b8241138e2cdc5998401071a4f3c8f28819167a2ce406f81650b3a1adc26685b71006201c40687d50f421fac72987230f7a249404183651d6a1b443698451075217dc40984288ddb0b6c59f81d583ca09049e781d5101a1ef44d04651a356194470741d58af216ec12d859f19e105b6094841f0b624f3c09b8b0d23ca206470e80ed02f2244c0b681d503e21cac58d41d59032059437d416d83aa16c420f8e1d23ca03b44898819055605e411785b308421a2c9e784030af207941ec86ed03e2082c0b6838708561eec3f39249072636ec52985bc83ab20648f281790b66108434593cf03aa19a473e82910a8507569e7813703aa20640b28b0d0df714342018b7709462cbc5c18393071a1adc1eb84290f661fac3088eb516fa0a7629f8b6683ab20640bc85b1083e387406185b308421a2c8f280ed12260fd49e784030af207941ec86ed0cd21cac0ea82e9053a441a376c1e5161a4f3c20183930d26276c175838d1939105e2ce8b828483105c18b9363072a060412088f10e691b760f293608d270794332450d85d62cba1c9c59d10bd0e161758ccc852313540788390831f107c71e896505221b0c0c783850726143209bd065250e02fc05a813682532a9c0948ab685871adc78b412982524cfc16186a70d250b0e99f8421274e0b0c353c1e514b90b0e99f84030586167c57146938ffe2bb42ce933f271206ac2dd880d0f7a2a1c52e86cd083e290c5624659871a29ea161d3890cca441c1eb8a4a8253379c094421f80164562094c40303562bcc1ed812903ca087c52587ff07e22bb420f85b1161a20645308c1314a205941e8838d0d6e0c4c1b287a10f6620dc2148c6305d249d210fc1e508420f6c2d982eb161a29441c68711121504a657983db2712100c09489f907e2167435382e90db904a69d28af307b64e24201842d122e1eec3f3889f0d264924576818323aa22e406f81290a6a2962094c3db080610b43da87550f66245c4da85fb0dae06944b9931b005e) (ReplayFast.packedGroup 6 0x414c36f86110d2205b463542a7883a30841f882f901920a9c9c18076854f0fc413b82f9019202e43ee82a70c121d6401247d1974a1f445f0484982ca21224a5c59f175103ce5a688ff192902e613e80ef091602e4054407f89aa01fc091812501e6030a3acc0f30eb1249e5c2866316b1247e2ce87c885ab0b6416a805d02450a4e2ea85d705252416167890486272e7c1898b8c922f3a5c40249159a8e14420b0c1611cce39ea1e5c41b03560f2c1b9886e9217310c62d80e918a923fe1f18579036d1d36455874c85af106c0d580dd230e0b5c33e87d2917b277412d8b7c90df0f2c18d82af05bd07ce20d81ab231e07cc1a6485b8b66473453f480f85b237bc4074231846241521cec3e907391f7617c827707e24e1a3a7c0690491151e3318171209e200c9248547049914be1f4898286270f94189445188260fa42ca870b08664ca4228885b0a5d1cd62678d888c5b1f74014873b01061cd4576862d180a078420581a707d20e7c7428cc51bbe2e0c36b883b02a64a1c6dd80ab12151cd601487350c5a27e239ac73b010600a43ee8c050816069c1f48735073e3a146628ddf04e61b5c7038b8302a64a1c05588bc8e6b020c39d80290fba30146dd840b0b4221bc7428aed0e9e33145c187350b7521be8558aec8fbb00a439d80830fba21bc47f81e1122a0e7c466841310fa2c6a48ac8ff03c229741cf85170ffe102c0d383e902a64a1c0558af315361b5c485c273117923fe1cf83e914e623fc18292e091ff3a14539839f119a104c82482e90a6a2ebc2ba8273160e02c4606923117fd22f63c283e50cb60a5a437c7dd0052104c742886f117a21f4824830511e32c6c63c8e07183122f63ff8a07212e2802437c0290fba3a14247839f10de233445e48a9882621f45ce4833891e19c42d98a1b11511f7601487dd106607841cf88f115ba23345b748f183c220ec52e841310fa20ec46fc1e11635232e52f88cb14b120ce01487dd0e7620cc1cf88cd07d2104c21a830511be14d428b85a111e2370443a8db691e32c945b8884d16d5237e1cf83e9082610d4182887d0a2e233429a91ed1636102c2d0939f0b76039c6e1880520a61cd49318cbc8e6b20143aa8803209e0f8c98f81b701561cd2466c4f302a64a1c05a80bf06c6032c03d81a0906720cc56e48c1806e073a419c0290fba2304419873a9197213452548338b5a19cc29a8a5d1066262c5744833881620cc44f48c18ffe20ec99f88bd8ce216cc45ac8ab11531384510489fa73e220e2bc8b8a8fbb00a4041888317e60e7c28b853510762c1c6068539195a2ffc5fd86950b3e1f7244bc0850a05220e44b8883082621f45ca488390760e7c209851720920c1444145dba67e0cf45fa85db0df22fba44bcbf30b5a19cc41d87ff110730345fd85350b3e220c57b88751755220e1f2859f06271be45ff4297906e20fc3a887870626274414b4881870e0682122c3e70b424e7c122925090eb0f9c37c486f857627e242fca91109a2b3a42bc6cd11722f4a34ec9db070e1a72419c0e715c9027e04f8024905323e420585a1273e16ec92880e7100a2d746c589bf0eaa4a4401b48278aee15e458448138f6a414c46647dd899e4e723e8c3e5136e1be23e6d1070d26284a3e0c5790ae62c0a3a7c5770f991c565078b6e8c2715dc2b98dd88bef0b6c14042a58aee15cc60042819076491a014c0830c2600a415281e3180a0a940f281e30b660a0458342a58b662f946c981e116c60a0699f87110b660fcc05984f302a64a1c05f80b506c614e4065807b195a06841d0864509b64c62134c0c9054900a6309873b010609a43e085a1081617dc6c98b83145a15e41ec80290502377a014c5790816168433285bb05d620146388029198917de39d87c10106184c13487150bee1d3a3e3d04f221e2dda2fbc40b0b421f1c2bc866511ee0bac0738dd10bee32ea3e3cb8b13c60e3445c84a28e9f1cec6cc85770f8d1c563e080830e76184c13487dd0fa105d60ba874f0e2a22e44d647dd90262ddc3ee80e716de15d447b4813881616842bc866511ee16ec17580e7100a319465d80298eaa00a23eecb77221e039c82788f70f6615cc4cd8b7d11922cba3e8c7c101061cec309826916c615e43e3c40b0f491f060418c0501061cec30982690a6a1f045ff8b070ae60f645fd84030b3e212c1c688b917b11f060418be48f53133c5fd4269857609a43d4933f1b2620ec6ef8cc5136236ea3d4c5a1267e1ea42798153040a4a1c41d9215017e02d41b180cb00f616ec0d0880d070e1ef44548385074d1ea699f85a109e6054c10292871076485405f80b506c6032c03d85bb034220141d09053239d1e969cf879b81ce3622134cc05267e09a415d874a84d30aec2d9871109e6054c94380bf016a0d8c7b980cb00f609a4184474b97ca0bac5d74613810616cc576874b248e4cfc41d86128e971cec57687ff274e1d0c576853515a62ba4205857311ee039c2d087ff220e0f5c54b46138e22184a3a1c08314e51cee0dd8cce8043024c010473582720aa234ec3db07e215dc34e8a248ddb0c5c1f98153250e1b3e1d6863e838b15e420285a11006201482787550389190639d8e58838b17040e890432636050409e87188377020c0dd81c50c822a9c3168c81154e2efc0f08b3f215633bc1668cf48d432a8c3508a8a8c83)) (q (ReplayFast.packedGroup 6 0x6d40c78a8713ca092e3e88be6841b2bfc0d041b58b4201bc0a985b3041a092c20281b507ae0b5483285710a864944425809302ca220216ac24b012a06d4037815307e62a1c27982d4836b092c210820d0b4201bc2d9809504761c442dd8803100a413c82981b504f6198c65f80e9198d09ee64f80e91931092e2d0806f02a609ec04a824b25fa4cec4e78d8310023662279c3a1090b0c5c55089f684f713e4125c06f267e1212106c5a100de22e413d840504960f5c99f82d520ca23342b8820c85ab231c1eb85a10b7620343de8ea50a91092e13d8405084216b445c84f3083a1684037815307e616cc04a823b0e2216ec47b925123161c0c402880701be059433d86b120a61c8c2f786090d22182c5439287267623341b1819f0a72149c03684db04960b52305c3a104124d4a304ce01193e0e34368427b80de054c2d98095090a4bf499d8711139e14e413d44f9a5fa32a2242c5a1150e27941184341872a1bb211dc5770ae6330a04ad33f00df01bc0c78095175d071659581758a8e2c82037c095165e16842bc85bb101a1ef44028755038a0fd40ba840507b223dc821937f220e037c09c838705d208ec18b87f913ae47fc305869f00dd08ee40687bd012a1b3464e4175812a07141a08ca8812b063c04a8b0702ea063c04a87c1038a12145ec88b9047613e42d7d249180913e6402875507762fca242c18f04ff10041c689db06d2247c13f8bf282eb02540e2818f06822f9204ac09502ea2df42b9839d880a0f5c2d085bb0d5623dc4259251101a0ba406f838702ca1ef458d90a11d4a128a0bac1c5068202540ba8b5e86831c2c2d74175812a07142b985a10b7620143aa848525fa2d8a04ac39d012a10141f185790b4216ec35588f71096494440682e901be0e1c0b287bd18d61b348508d66812b0e740e2840507c615e42d085bb0d5623dc42592511006201440682e901be01341c381650fd61d543de931f26b20eec05580af015a04f427c8ea50b6605d404a8dbb1ab60d0462f4095847630fc04a854282eb144c0ba44f9950e42843668ac4873b071427c839c8bf7042c13d439d8cb22b3c1ce8a8689f3168447d81c509f217ec402875507764bf46c18d93047608746a745fb900a1d541dd84f925fa09fc6c144f98b422484242ca87073a182413f823b15da087455d439d8e160e720e2c18f0c6a07145d5818f1762252c0c7887515ed071632185a10c6a07145258b2925fa2c8c92986f8838b190c31a898b1981006620283e70dae16840d385bb11ee4944402875520a628ac0db81b9006e1b7c37081c5028202642fd84f9003225f440d848509061972321c635153a4bf4655840516624a442d091ed113e1aac928884b01be0ba40b28387071a306c8508c9e8c6b063c31a864316062c241f288db1601190e0c786350c8629cc97e86bb0fa10c468f685bb21660c4235dc3e317fe49b437c88430b3a1f242cf87bd10ad190e31a818f181918d631a8b8b0c6a47b457986430b4216ec40687bd1006413c47b85c101be059463c86cd066e35ca321d2fd1b3118d68f685a107ca18d42d085bb100a414c1f286e10eaa5084355864315d2196697e8d8e8c870f942d089a28c6b1be45be4633840e00922d7d2fd073a2a1a294c5a10b7620140d386d707ce1be4515824488932eac57b8bb107ce252c37c4341862e27dc42483408837096c4ee8b28879715dc2bc8b3086e714d4576866315890d36829816d0d220b5a1a4c15307e60c5c1ca8e76868b2f844268ba486232ffc9318b0685af417c9bd8af6859f05c43dc42c7862e1fe4169891280df0abc20e806f102e0b82125c2cf058e241412587c485a706bc52042c99cd2085c8ba401ba50e20ec00d8e81032108c642f8ad4831f50440c78211832e20620f9c3f50b62106c71b891d03e5063e2d882c9083616cc8f28de5031e4cfc1f981c1279e4174343924d183d063e58685b30592063c60f85b1083637948f2821105a6177411086830d8a38dc11842d38a6a16bc1038221217227a48688632842316cc164818f183e479407c80f7122616c420d8de504220d3c224868305a61b141888df085a716cc60f85390a6a1afc293864309c60b4a108c5b30592063c60f82110bb2085c576859d106247942d8841b1bca1c4433682d7116a0d1442e8c4d02c216ec635880520a649a2108c5b30592063c60f85af0d760844157825c85a7216c2df88c5100a414c485418fa3ca03e407b89130b62106c6f282c903560fd40c782d3069a0d241a7844906361a8c157874107960dcc4188311123a09aa1a6c5b1083637941fa82d3069a081c2ee42d3862e0b4a1a6c2c9031e2bb41fa91e501f203dc48985b1083637944078311069a1a4435286a30d3e22f415788070e821c8c3588528869b106c0d58a3f069a21c4108886e8a531b4432c8a7c831f0fd48f280f901ee244c2d8841b1bca063c13f85390b5e0364294804112b6084440783110c8a21bc0f986bf0cfa18d24add2b50b5d22d633885b30fa722ac2708759947640ea2d7c4f30b5d182651c8aca8593106c1cf904902ce4bf4226841b15da0fa41cf89e5209206ac2ee845323ca206416882c902ca1d3c3a086b10fa6176441886230cda18240e090b91cad18262d988b5011a182458d408d8992309c046847e8c1315e42ce85bd1512200c40283e70fd6) (q (ReplayFast.packedGroup 6 0x102c27b862d0b3a144c9cf85bb24a203844018805101a05c482787550f7a08c44cd8b4d01e64c7c0578144846305b41028935048e2c820c7d3e502db0c8c037862d0b3a020c0dd818f068a05b415285bb101a1ef4118827b05ce100c90d899b245a0d04279427b864601bc041862d0b3a0d140b6827b082621f4189427b864601bc041862d0b3a063c1a2816d046220ec41985da84632c0c57b884d161105b61a2834d02da0d24191806f0376102c1a2818f0c5a16742dd9251100a20340b890530f7a08c40a9933b06820b144cd827a846308c44cd855e84632cc459480e9164505b61a288c7064601bc0dd862d069205b41ca8317068a063c2ce85bb101a232c11887bd0ba2266c3488efd15390d261a48323068a0d3403781bb0816063c316859d0b76494440281650fc216cc191862d0a2609e40a98139069a137a1a4c34506920d3662e91ec86930c8c1cf806f0376102c1a2818f0c5a167428985b3273e494407388cb02e2054c1068543012e0d2455f4345831e0c8c037862d0b3a020c0dd83451d0a4cfc3e08afd15ee100c17587cc868b063c191806f03763a1499f83450ae623d4594899b0f66413c8878b72868b0c8c037862d031e4cfc74281bb081616749cf85bb01ce20343de834513362d721a2c32300de063c99f81bb08164e7c0738b2682db05b42b98547158105b6205859d24a216ec0b68171101a270c55d4311881649440b88a5085cf0d145f3418f864601bc3168083031e0b9c0d8859d06223032173c32300de18b4041818f04b620343de81bb05ce266c7428be485cf0c8c037862d04b620343de808303763a145708ba4831f0c8c173857900de18b412d88050eaa4d6409c85b30a26063c0dd840b24a2059413c880d0f7a266c3d24279873e09e2173c32300de06ec20585791da24e7a123c32300de18b40dd840b0af249440b8939f01ce325a0c7c1b1064601bc316859d0106063c12382e707c629bc37c8a7485cf0c8c03780830891091e0c78579064601bc316859d0376102c1238317072a0b9c12d9251100a20340b287550f7a4d644cd813904620fa44ba42e78362106c4028a99268e2a72123c40b0af2096c928880502e2414c56392631581063e0d8832300de18b404181bb031e091c12d8805101a1d543de827f1336299c2288728848f0c8c037862d0b3a06ec2058247274e19945694247831e0c8c03781bb081615e49288165072a4f9c123830a831f0c8c037862d010606ec0c78a7284ff0c8c0378083175d063e2bc840b0a8e4e7c0738abe82db102c9288171151d01be0b6806f031e0814583806f0a6a0b9c13f8579040a05b40c78c0d1c0e2fcc1a688050b5d0b9e13f82e70af201bc102816d031e2ec429a8bad249220143aa834d26363d045d3427f831e05b4173806f126a14d418d827f17b10c6e5d6921d1746167452242e782da063c17392fd17c90b9e0b6818f14e50ace9f28ba4849f2d642a38b84841320dc420904f0e4e08220d1c755038905de1738d9482db01bc1028177126a093c511806f02ee05b410281a3126a0acc1ce824f80de0c8c10281a302da05dc49a82b30b4213dc2bc85bb24a620143aa824f18f10ace59783cb0b420c8c27b85bb0796494c4018805209e1d542e08c1b080a16840e285ea82ef05b41b981a300de08142d081770f661eec3f587e70b7615e425182b3170505de58d86cd187d05b60378177040a4bf42d0831b126a23e42dd806f02ee4bf4102831b126a32a447c880520a636649bd86910f0a2d8c0b68d8286370dcc0378177040a4bf42d0827d0af20c6a13ecb4d0a8e2d820a2c1d1039e013409381450e921c4c4cf81711391093e2bb84050b4211140e289548413073c0e2d04f0dae069c0e881ed006d068e191806f02ee081497e85a1055a0dcc10480ef06a6068c0e28a250b420b8c3d9904f104a249a0e2c405100a20343aa90530f7a27ec1718577229a50841ce41a38b420f2c2dd880d0f7a093c00c81c481df0bf41d08317045a418c3fc9185004a03bc13e81a286a723e42d0831b8b76200c8278d4f0cc6364a104c2fd0742056c3528e7d06ba0d4c6fc8a3f078a0c6c18c8209055e228c18e8a1686e714d403742e397161b346b9424f96621b3464f4177950e093c2d0806f02ee05741718373086e0f5c29a8aed249215dc6b98171071a1ee221bc06f049e2a1c0bb815d05c614d457692490aee151c64f4373867a14d457692490aee0b9e2a38d5082ef0b8c54383a1049e01bc0ad85b302ee1c441f4853515da0b9c8ff82d3062e418c3fc863285cf49242bb85790a8e2d620bbc17700dd0b8e401904f150e0e8412785a100de16cc17382e30e2205de29f817685cf200c827837300dd0b8e1f4843685ab231456c424f80de445435285a102b62a1c1d0835d1bf228fc1e282090496200c16a904f080a17040e881650c72037c0d082e3049e0b9a16ac06f0a6a2bb449a8803209e198c9f28aba849716fc0dac53f184d025645585be80df01bc16a8095049610840da818f0b661c442428b9d06820e847c0921d132e1522242c15326761ed482989fd17e50b5604a806f02a60fcc54383a1090a0b52279cbb11756487491742d5831e06d45ec818f036a02541258421175e204c4cb415d87420fcc18b906305a61fe40ae8024849706d40c7809505aa4bf412542d5812a) (ReplayFast.packedGroup 6 0x2bb413f824f8b3a2b2c13d8acc81c320640b293cf161a053c0ba92cd01c2114c5768715049d03869e78417161a0384576881902ca1adc38a8c2c8437086c2db414f82ea4b34a088b0d279e020c1408283034a0794154801f1aca32fc6c68cf7080e114c139814f1ba9007e04182a9103205945868d8f08a60abc2ce801f03e6357a00fc4cd003d0abe2ce8dc51ad233f42668315080e0e2c35b85b7142a0d92154cb0d1afe36d46ab845303e636e2141cb7d0503504404193cf161a05d4966828103ca0a0c1488d9308a60aa4989889519710aa66638d6d01620c541c5832485232c346c08d5908a60c546de838b1d510a0ea088083028620648f2816501be2c342ce84e90e020a0c13d829108a605a46b1429182d2352a141c083028613a43808b0d0506114c0b48d5c8507020c0b48d48850350449e78175259a2e0c13cc417103205948f280df01062c3413c828104f62d745a8845303e62de2140cb0d16b62d3c22981f316e109e640c816523ca037c13c8b7704f7133424185b710061f543f584c51bd2184213cc08308422c9413c87bb0fce1c542db427987ba2cdc5ad8b4f05d60e2441c417580d205d413c81e5161a4f3c576827b15662b3c560845303e62baa13dc17504f207949e78aed161a01a413d827f88a613a413e81430e0205a46b9427d80d22ada13dcaed155605a455d427982ea2972127c59d00d216dc40187eb0c222d2c4f686b716b1091e1c590f482eb05d4118c81923ca03b41558085089a1d3c0bc85b30522150a0f9c38b0505071620b8b8b250221043f385b7099204941838b1a836f0bac3b1419185d645a20c7c74123563f320bad4110106059c0f28b0d279e05b66c98d8f1a9e05a618a838b09e1059ea0891e501be2d8c0418b3f0a1a0f54201838f08521edc39187b30f162df494986b10e8219dc161408d8a1a2cfa034c0690ae241949c480690ae241942bc857706460234041816702d205b49f28b8a82db01a42b890650af22d8a0b4d1ed1d0a23d20b3c00700d215c4832842101150236034857120ca15e497e8b63000e01a497e94110ae24194045c1e3028901a6034808b064650440414069811a4a1c41d933f00d22ebc5f980ab181a1e1432d88411436126a046c08d000e01a40a24161960207945ef4145960e07945f240e597ce079458440e195760794528408b811a001c19185b30116020c18693a7248e0a0499f86710e2228ec7f2408b811a16cc045933f10761c4433887d28117001c2d9924714922c342ee841d26ba08840458711183e037405dc6832341022e2ee808b0742081c1108157103216c420e869f0d460abc3a0843103e612d4135408d87d20c8c1cf80bb01c21044041909b20924bf4191808302ce4d7436c85b123ca177440c82d102ca1d3c3a084310bb24654336808d15da167454d80e507ca1b642db880520a64dec370869102c24eda072c6b10b3a0ea42db40e180d222a40348a7281770e7c19180bb01064bf428b8af2817701a47428c0c80d3001c0f18069017608146c7800703c602ec03481c70bee16840708ca9139e0f944c385b681c3001c05d806901c2078c56a83411aa2078c0e385f71b0a08146c880e51c761fbc40388a11b1503962fb8d85040a364494380ab1b2a362c29c88a1195a0f1c40240bb800e02ec034c41307d203840e383230b660e7c82480e525fa21f43168513028a08140a993b50dda397c13c80bf0226045c18c8191059201a4738847f0a8505160728007082621f446f40f383c22e2a072c0e51076054c9da80ab01c228ec209904905d203cc54d83e50dc220fc3c38295064609cc0dd89e5150d03ce0708af281cb22cc00340e1a67e001c74280bb83c201be0f18b62800f05b410280e5064601bc04180e1000e209c31681bb249220343de899b17ca0c8c037862d01060384003882724922014829816d02b6144c1f4839f01760c5c20688bf0d220b5c079853f0bea18fc0ba8bea81770c8c0378083000e2c1c07283e3034a0c8c1cf83e900de18b404180e1000e209c9248805037609cc60686d706ce02ec5ec40f3864601bc041800714e50396003827e81c305b410280e10af2001c191806f01062c1a070c16d040a0384191800700de18b42ce8083037616ec40687bd031e266c5f240e1864605b449a800700de18b4289808315ee0c6c159400782da081400385790aee0514079832300de06ec47c83cb13361ecc827910f16f1001e0b68205064601bc316859d0b7620343de88050eaa06ec205925102d2200c9cf80e501c2039c0a280f302da13dc118840b06462c9c94881c5036e06e44a680068463266c414414586460e7c1f4816d067a03cc0ad806f0c5a144c0a285770af2093c18b840d271214fc2fa863f16d205d673b932106ee23b20a2c323073e0fa40b6833d01e601bc0dd840b02b618b42ce939f0b764944073880302ca05c48278145041a18fc04883c5062e10d408988f1055235520a2c32300de18b42ce85bb100a414c0dd840b273e039c1f4816d067a03cc27b814525161a440ba937b15c905d654e8a4b10a609120a2c40b24a205c4563831110c20912079c0f3064605b4102818f1cfa195c49a86a507ea01bc0dd840b034e056c31685130a9615e413e817504e6266c17583d704b21ecc3a881f906a103ce191816d040a063c49a806f0376)))) (q (q (ReplayFast.packedGroup 6 0x410c98d8127005e026405e89290c8102f62d08579080a49440b289db017a1cec619833704630e346894211803e06d60348bcc8367007c0454181880a16841ea86ab24a2212c0b2838902b105fe055897e82b3023458d8337094502960348d20808b01145e281e1168501160f181e515f5007e0d5801f02fe16c402280a5067a114c2268aed23ca107c0ac8769014e16cc27088ab0a1206020acc0a502fe11345768045003e0cf422985b30bba13844558159030319c406c8069046228ec78581b31f2d03de4ea8d7c814b05fc022801f0a7e02942d984dd115619c43888758814b007c29a85b300d205fc022853f09ba2bb423788ab01ee0c349d38181075602920c0c5b1083e37947e4853f23ca1d048e38b0d1fb229c422791d881ef007c0bf80450422479429f85b1083e3794237853501f2092407b801f0a6a479407c8249008a05fc4558069014b14d458685d9014903de45585b309ba1d0416c905912a2191416a40459032007c20f85b102fe06ac2d9853f032a01144f08c130a16138c8eb4045808a20640ca85b1083e379400f853f042211343a7817f15da479458684530b1e01a42d984e301ee10c42ec836d0cda245207bc5b309c6309c034874105b20b444a886451512231461c81f31855011600f817f0b62107c07b8535008903de98a8859182501160bf801f036a03dc12c8069008a0ff40bf8819083e06ac07f8dfc81ef01a40bf8aed008a09649c4859d003e47942db80f701f2200c0fa87eb10321ac42c78165030214742ec84e706da144212cc04504b109e60c08e9a84b344b48c3404582fe007c0da881902fe01141d5801f00d206042ec8181014b029420f85b10b66084429f8de509c63de432388c514e102962d982110a7e2b2427186471189011600f817f00d216cc8c38741083e16c440c8b0d02f201143b491ab06420292022d1870e82163c2ee867d0cf6056402284eb0a7e144437484e30ad108c69c4859d149e500452f41e785d2428454340a5891606ac0ed8c13014a45e488d41c580d22d2a0bfc1c5161a007c29a8d6b003e0714a088083103205948f280df0a6a007418a817f071608c420381e708a62e0c6ef81a507be1b5c99888370faa1e843a8836104e60af465988e11971079e5c18cc51b2607941b48dba82ff5044041801f038a20648f280ed0556021420f85b11c3a07d429a8179003a030c02081f9071608c40bf845317060f7c6ef8697109e4cc20bfcb83198a0694203831503ce154c2cf913b02fe361a0f3c1e71b2508c600f81c50a6a504468041c5803e0074a08823101062c340e2825904f2114c29f8ebd02161674a008d7284f332742ce84a31a9e02f620180bc84b30714a088b0d19b108c62ce881923ca03b41558085083e16c470e801f03ea5044041817900d216cc061804104621b642bb868b0e5e049426494008463007c586841f0b62387440c81790b3a50448f280ed03ea0aac04280c3008207e40e28cd9094608c46a784531ae508c664e81e7880607942bc82eb04b21b7432b84c907210716a08808303e6007c00e94111032059404181c503ce32a42298ccc83cf079c0d29411103205940418231049f101c18a859d07161adc25883650aae42b2118c01f003a504440c81650106071467284531a0d079e00f801d282220640b28083038a2d8c2298b8a838b16742008389038a07944ed41c5965e0e2459f896f25aa1eca0dfd2850f4d06460f283bb1a5d05fe3da80e183ca033205ec2eb0d25007e0c8801f279e0384576859d08de16cc05e921502fe2bac4559400832303840bf80691565038600f881902f247944a38151083e16c470e8363276a03842d9846f0d1505fe2d9801f017a2c349e7817f0ca606fc576881902ca479406f841f08de16c40d58069182606441f693b507a2079c07f8822837f16cc0bf801f08de20640bc91e5128e054420f85b11c3a0d8c9da868a832316740418573049e06fc0e2827b15ca2a5c0c88abe838b2b7c55e924522d106fe3508aa882ff16cc00f80bd08de01a4a0886750b6605fc34c867109c222ac51d9038817b20640bc841f0b6238749e7846f03560ecc2cb885913c202f42b790a90d12307a0bfc069151a2ac455782cd1571053e0a785b682cf04e4380414fa38a43ca070c02313e203d42ad856502fe05e41b18847037e009200fc0e1003e2ba2070c01f01c2059c0e282311232053a118c1c5003e0384118424780d23242118c3d904fa3aac3ab87550f321ed41c7842b075e0ec20e2c01f14b905d634c824682cf038400f8aed13ba20143aa806914ba3aac55b414f80d21134555401fa79e053c0b381751ba610842bc93cf282208c400f4175829e4f3c6e98167029e504404193cf161a03840b6941101062c3467d84030b3a359c1c489da82cf2df40a7d41101064f3c58680e102ce3aac87187550f6a20144ee814f02ea114c1188dcb04560a420bad41101063aac3aa87b5161a4f3c40289dd029e364a0b3c573279e5044070841702ce114c0ba827916562dd45c284ef16d905d60b384530ae647940768819055602140bc841f0b623874a088083279e030c0e2414f819a33544cd8c9a81c3053c0708a9902ea03642d9827f03ca2b6c4688acf0162114c270867114763c2a13fc14f14b2038640c816523ca037c9e78b0d029e05d496680e103ca) (ReplayFast.packedGroup 6 0x30ca0e6c1b3080a078c2d083d7013201a40e6888512e234b20e6c02f013210140f185a107ae073411d842d220e1ecc2b98ced209e443c6d8423b81320bac67741cd8362272c20281e311ee494406f816502e2317c251833715b906ce00f809917e630140d98099003e01a42d986750ce230343888bff0d2a3a9a0d9c099003e22c4017806914364cf409c859d0b6e20140d9859d0b6e20143f090f317fd06ce3f087cb213e02ac99e8139179641d434887750cae18345e4419188024e32052c65b1bbd026604c80a515a5060603481b2820b41ac64540a58322041405280990302092a0c8c105014a02640c085a1124506062028069101a1ef48358ab6820b007c04c8a72814b029404c8ad2814b026400f8898813302940179343053e0264972801f136e01a46c78d991a421c8494040f78d364a048988504814b00bc9a1829f0132007c4db933b028e453c063859700d203dc6cc8d8f014a348408293af0952122c24480250cda01ec032860108fe1cd46564105805e0a7c04c8d8f003e26dc4f640a5899227b405240f78132007c01789b701660f0499d8147229e4d0c063829f01ee13240528d9913da363a04cc02f01660f041e9933b028e453c9a180c7053e165c00f80990302168420281910476073406f8a1903a2057c82784c90f6610b4174812500f64b5c082419181660f041e9933b028e453c9a180c7053e10142d081910aee073406f8a1903a21d8482790530f661b7c4cd8cfb0d361cea0c8c4050b42064430981cd01be074482787b31336341a0e6d1bb01ee0094264807b22120ba408d41918172286401280f700f6132408d82e90c2627ba0c0c01f005e0a7c9a182a5013202cc1e083d32676051c09c914f018e06040c88c0d00d22ffc5e6869b13ce393a0c0c01f143203dc65184c903990266017801f053e4d0c0f182a501660f041e9933b028e04e48a780c700d2060450c819104fe02645ff8bcd0d360e3c517427f83c630320c0c01f03c60a9403480f70992060460641cd854a01a45cf8181813221043f38bff2206153c2cf8701179103de8dd85030239026603488a70dbd013668e85471a1100be0c080990af20694026802f01be007c03489b7057a0abc4e7815f0b7a07341da8803100a1f543aa80f704fe0b3c6508483124a14d439c8515194d0abe1578181013201340348d211b1236648718d8f058a01340c0809900d234841578d99003e26dc2bc868f0b790abe0268ad3057a013400f89b70302026401780df00d234846c482af099e35e448c82e78a7e363a157c57902be16f4205880519ca1d5475582af1b1d0b16267853f1af10af602682c4830302640f08180849f069c0b8824e813301345b1407f81220bf41cd9063045a01fc479867d0579013604c804d0af200bc06f88f68297007c5d7409985ce0134017814b0131071665a84cd197506ce47d8c8c8297037c2bc88f6817b05ec0a54099809a007c04c8191013208440f28579003e071405e89b9223902660f28579003e01a45e680990f6a1eec3aa87e71d5606cc5fb92490a6a2fe204cc01f17f607942bc859f0b760794034801f179a038404c853f17b22e745f4838f0a6a024417e839b12b230142278f76857b1b0442a41b38b3e16f426782bd17fd01360d9804d0b4200bc06f840503a2413c3d9806920d62d2a13dc8ab111900be0178ad3003e00bc9238a5d05ce01a420285a104f62ada173c01f14e50b8649c873a85af362c67382b31af50b562ba8938859b2f1c1158bc885873c0c67541b585d6178a05ec535123d00be01781b50586168405e82cd0af216ec401904f13763392017c2cd0af206d416185a1017a16ec4028755005e32a4167c3bb1b0500be1668579036a0b0c2d085bb100a414c05e802f00d2348415793311b310abe2bc85a10b76200c3d0904f0a6a364c4fa8d4f09da0abc62642cd817a2d8a157c41d05fa0aba0dac2c3017a06d2162c01f17c90b0e00f80bd17c90aa67818b8a853b15e40acc57516dd02f60d98159053a101405e8579011a2cfc59789fb0f8e1eca05ec1b3017a0a760ac81b3003e064458389e7137a19920acc1b3005e01a415480bd0af22cbc5a581590b7e0a742bc84cf16ed02f620285a10b7620343de906b00d22d2c05e8c90855300bc0d982a9003e0af629f8be88553007c3d485bf101a1ef4232801f00d22f340668bd9173a024417e82a88567102c07384cf02bd0abe1cd87ae855308b49b9839b090e0b82148c873221d0a0e2d0897085030e241674159880a200c406904f0f7a170406689fb02ca056212cc22b17e5071600f804d13ce25cc0a18bfe83231d2c5df402f838a064401792cd003e01a45f285a10b7620143aa825904ff09fc6528eab190909fe1dd88ff1afe050c68c425983222d8a0e2c191003e2f940dac1e116c506460d9802f259a06d42d084050b7620343de906b259a16ec402875500d207140c88c90836b06cc01792cd003e06d402680990b7616fc50d88dc805f00bc47a8259003e2f942d085bb100a1d5413f80a50ada363a12cc25903c209fe0178b6284b3007c0178be48303007c0a2402f836600bc12c84050b42060413dc38f13b50606486818084b306cc017801f009a24645ff4099900a1d547558bfe809b007c583402f842210142d0848f00d207142bc88f70b764944402804d0eaa)) (q (ReplayFast.packedGroup 6 0x6e409c80ab007e49b469d403fa3da16cc68a839900da00be17f80210a8500ae000802f007e026448d83dd0af207842d085bb100a1d540dc80ad11fe04ec09f89190002104c28b870b074649ec11f8f63033e06640f58ecb1e7e00ac61d4099807e00bc000891b01322d4c5bd824f25fe2cea04cc5170746128c0c08b16807f00bc000801f160e246c00f8bff0002007c28b83a3173205a45c7402f80020fbc00f8069179a1684017857903c216ec402875511fe04e404c8399007e04ac09e81271a1e093469c40998b664c5c036c73b008f102c136820c807f0f8c2bc81e10b4216ec4028755037202bc05680010826145c38583a324f608fc7b1819f033207ac76580471e7d00be48d8b49168e2d04385879d24f62d14073873a80030004654802f00022b4a017c06d0a6a01a400f8099000200fc017806d0f06033491d8155234a032c2dd880520a61e145f38177017a0d8c03d823d0736313a066d23b17ba34643d68d8480db00fc00080690b6601b433a88d70e223e92036c0cd000200bc99e909f027202ac03685391b1e0a0c6bc406d8296033201fc00115a6000404c80690b6600fc36c80cd0cb601b429a867511ae0c32036c01f000200fc066806d0db2026403486710db216cc388865b1a4214fc34b8675208101b6065923d195900fe000806d019a00fc04c80690b6619c438880050a6a05f2036c0cd007e0004017801f0f064cf484f8539027202ac0368cac819b000404c8d82807f00fc06641818d320e2c121403f80d2007c0178099000200fc2d9814b0ce21c44002853f02fb19d446b90408297000401787831b1e01a400f8001005e4cf409c8099019634844e785750b6e20143f090f31b25033600f80cd1959041634c913e819b007c0008069005e026401f84d10b6603343388711000a4c22066c001005e1e0c99e909f027202ac036c2831b1d00fe2d98bdd1a3236146c0803f0f064cf484f92fb1afe04e43c490f300f61f7c3d089f51a9231141d682e5073608cc56b826b00da11cc2a140cb8b3a16845f140058cb63662000c14b019600140f18001019a041420281e302f9033606580010199052e065800101322a52082c22b152d03360348a8c819700140008099005e01a406581050aea078c2d089b9019a01a48b3840503c6168464986f9191a05548d28535191e151c64189e3017a0e1c1b1807b047904166448f03196d032e0178005000202643c1814b0aea032c1ea823a819702640008005005e1e0c0a58575267a427c0558139080a078c2d08069030232340658805101a14e43e587e10f7a323c83a86910eea195c3068104829701a45198c89196215cc11d40cb80d232341418c86800b052c000c1cd000a15d4000809900d2032c55b40cd880a078c83540cb880a078c2d0827a800b007c5398001839a01a406580010b42001411c83d703c60e3c9bf87bb0fce08ac6e840058b4208e46a24001819607340d985130132007c03482a5057a0b3c3c2884110861f9c3de822b019a0b8429a8675172e02445fb8695058a3cf476480010e620012170c18917a50b3e1eb838f173e14d460086750d323dfc1cd853917b62fac752910505890a960d9801f054a0b8429a8311059e005c5fb4311819601a40d985350cea0734170865b013216cc34a830d8ce21c4482042e1803e032c60642a5819600bc0e681b3003e01a45e787850cb620fc42087cf054a0b3e29c8cac854b1f9c26882a5179612ec24d42c589a216fa15ecbcf0f0a21043f382cc855f1d743c242a589a215d444d85510929032e01781cd03660f5c034803f0f064cf49a8909f027202ac05a878901960a9429c82af0aea08ea157c40503c616842ba83d7055e23dc355884b01be0ba41758387071a30bc39d90a11a1d0abe20281e30b4215d41eb82830d56212c1748a7105ca30aa152c02f267a427c0d980ab02721e0c0e6801f0a722ffc5f482838aea134414188050b6e15442a785ec85071f2c3f08554849734c437c8d2a839b06cc29a81cd01322734034824b1a5d073604c81b7803e2fca0d9c3d7013200bc00f8069036605540db8575050607348d280ab054a16840f18405047225c46a042a5980e4a7c3c2883f0f9e18345fc41cd850606dc03481cd0aea0f5c20281e30b3a08e46a282818b3a25c211cc1e30f610736034801f036e0a0c0e6859d0aea303450d9400839b28445e741b78132007c0348283036e07345f841b7850606cc1eb8099005e007c034859d047227ac0db81e3054a0a0415782bd017a05541eb91a506c601ec11e83870736217442542a58b3a0f5c698873b0aee1b920dbc9eb24822f1c5fa81b7176d08e6141802f0366026400f8069054a08e455782bd9e062b7a157cf031ab908e601781b302aa469405f81c100d2007c04c8283054a078c2ce83d70b6619c43888fa10bd20a046ad80bd075a0d8c50c807b04720034036853f08f10a960aa9241178e2fd40f9892f14d62f4435881c1234a02f41d6836304720032141c02f0f0606ca13fc57505c234da0f3cd410df234e20e6c8651b7906ce0d9840503c616841eb8069039a15d40f389711a7d079e0e6857507ae06cc0f3823b07ae1cec17586aa83cf07342ba81b303ce15d4125c3d7047710140f1828283cf10140f185a107ae01a447b86ab24a2212c06f816502e20e1c68981e7066e) (q (ReplayFast.packedGroup 6 0x3ad20c4c57d09fd023e2f0808e830315f4967409981322bba0bec3d5032105de0ef912482c703043ee414f90d609020a5c3c3086504ee1f582dc826b06b4318403f850a00fa097c3230c5904ae09a833a81e70c8c0dd40cb883a1eba037c3d913e5007e00f81e51b0607840f280010b66011430a8be6808b07840f28145000219a406491e5103203b415584ab0aba434c626401f803e2dbc5c5806f000201140a28041800219a406483f91a52421c06593cf161a479440c80ed01e21d3c15581f50a7e12ac04280410406487c0cc8b0f16260e2c95140cba46a107c9b293cf161a16c433f90df0e0d01160158044803f0004191802b115a007c5b281e301c900ae0338082803f03241f883230cd234a4041806f0289000606585a10056007c01f8001067a03640798069025632443df88410fce07142de412b825600fc666412b80021c2c00f802b01b216cc29f85fa81e715e42ba8b2481b3032c2d080d90af2007c01f806901e633342dd880520a61efc64840f381e60004015858f007e1aa466240f38196000406c801f007e01a412d8803209e198c0798ccd11d63242079c91b1939007e01f801f01b207845d740d9807e0004015833d165d03364758aec807f00ac29f80cb019a078401f85a100d203642bc8ab70e42421206cc03f15e6000419c803f150d0336000803f00560cf452e403f8002032c2d0803f060e0e8c04880cd0af2078406c84c9024a02ac2cd40d983c215e42d085bd100a1d5447f931f027202ac0d0898902350336000802b067a2d9c00080cd00560cf40348b8b1696005c5bb403f819a032c015806901b2078401f8daf1a4e23ac29a8da8807f0364066803f18f2005c632403f819607842bc80010b4200ac19e84f700d216cc6a28991048a16ec20588050e761d5482982ff007e4c7c6cd894e81b3000443c802a819b0004065802b067a01a41f78591265e1c2c2ac925b0d520c1c066857903c2316461282b318c903365a584a31706093c59f40cb803e29cc015853f003e00040348bcd17d22e7492e870b015b303400b8bfa807f0bfc10a86af2406084c92c8e7b024a14fc26d402b80563304015803f1535011e1f086f8807f011c01580012156032c01f8ccd196a225465d403f808e00fc0004047808e00ac05680cb8056091a056c04b165d011e00f8baf005700ac57480cd00d200040658047005614e457680ad156d0336066802b15e502b62b984e90ece04e415780ac819b0004065933d033a145a065c02b003e09f404c891914b902be2b9859d029d011e03480470056007c5398ab70b42032c57940478002011c2d98a0d0a85011e023802b003e01a405780d907c603cc2d080cd03c21be455c40f394ca29d400b8a6c81b301a45278a5f002e295a057c57314aa29a455683e3015d03362b980af828602ba023c0010ae600ac00f80690b66033438586a90b2a13949d180d91e1a493c2d085b7100a1d54023856d14b9011e0238a4e819b16cc2a140cb984e27b2056d1ef15b9011e5328047155d02664598a72805f29940f08a4e805702642bb802f000200ac209801f015a42ac36d80cb266221043f38b9d0b4216dc62f84d10a723162065c3e50aee01a400f85e90dc221043f38bcd0b4216dc69784d10a72349a056c09907ca15dc00084130056007c06583070746024421a83bf0c1e033434b9331107a21043cc87230fce02b407985a10b76078425140f3882610d41df860f17b10336015800101960e8c2098307086a0efc307809907ca15dc03482110b422d2c0f085290df2102468740cb813215dc00f806901964cc442087e7019a168446f85ba819b007c5ce40cb979a34ec2d083e50df207845a54099800200bc20980990db631e204cc02b000201a4065839903122594361860f07020efc8fa85f5108a474c04c40cb803e000401780691a8a30348f680cb060e0e8c04880cd23da0f7440288070f2e03cc3918409015a1a645bf81e1015e04e410640cb803e00bc0348d4501963032093c6991bb1032e8f680cd100a032c6ec40f38eaa128c2b68d68819b168407985ba81971d542b68b1c815f16840f089170b7502b61c58315066502660b181a08097078448c402f800200ac017812f0b5a145c33983a318be011c58d402f800201a41b5802b0002007c03485ad0826145c38586730e060e1c3588bcd17e62ffc34c86d110561d549358b06805700ac01785750002012c04c84130db631e463582af09d231c204cc02b005e15d424780691a8a1a3469f883d0fc634ec34a913e809700ac017801f00d2012c04c804716fa15d45c582af09d22e0a04ccb07181a4c4c5ff404b80962f32015c00100d20dac015404b9696011e2d085750162012a017c001005e42ac02380991b7600048558069015a36dc00090ab0302152425783991b821d9c09c93b50226083a056d0ab1a5d0266000802f215606da023c001005e00fe034836a805f01a401591ed0002007c2d9803f07ba02642d080ad03c216ec48c88050eaa414c47f81b9210a04e40558db91baa3a546b48399005e011c67e40ad96fa2e0c00f8001005601a401f80990b4247b40c084a307322c6c183809117162dbca008767099204e4036812481332ffc5838c0502861d9c606406d8be2068201fd1ed179a16845a583e303c2079c2dd824b0a8e20143aa905311fe) (ReplayFast.packedGroup 6 0x2fa2014c017003e07946bc40178052107400082f9003e15e400b81e10b4216ec402875501020fac09d932f0e8e1b9c74f8645008202ac4368d4480830fac13b82f9214a0a840208eb1116e23b2040c01700521074056810d028a007c0f085790b4216ec40687bd00020be401f80e5027e30840404145821a00a400b80ad003e000417c803f043204fe0f085790b4216ec40282ad027e366463e8d20827f07842bc801918f1043600b80ad003e07842bc85a10b7620343de880520a642144748d98815b00a400b801f03c215e42d085bb101a1ef4000800f02c602b4072cd210d9a344a056c00107f209dc17c8163001e007c0f085790b4216ec40687bd100a1e5c3aa841d07be012c4368e61015604e49c18d29054244a40fc812b11d201166a78d8f2606164454191a8802f0004014806705f2005c9978747015a2f3200bc0010052019c00f8017008a03940d88bcd028a2f645fd8be5181a10042cf869c81cb019c10c8b9c802f00040148067003e15e40d88045027e039400b869702c22f7c0868bd281cb0f7c2bc81b101ca2f9c5fe8bdb071e219a09fc5b30e2203ce0008067003e06c48888075828a30344758c04808b00040148067001e007c0d88145037100a6000802908260c14824932f003e15e402281e100ea1cec20581ba80eb007c0148001082601140f085790b4216ec40290530eaa0c141f58435265e21b484280ab1a0e102c9cf80df033e046a022c00108260c14824804500562f32022c001060a4cbc09d804501e6007c1ef8001060a0fac2098435070e4cbc09d81a5007e01d418a840703661b5c34b90850fb23a2c41b883d0d661ad409f81ed0ea21e64391827526061b5440485f90ba506ce60693cf1bbd03ce000830508264304997813b00ea07cc63c40759ae6005c6b04045808a2efc9e78d00808b341c0f98cd88053007c2bc804500ea0c8c01480f304b620143aa81bf0366102c29482d703ab007c2bc8323081614a4000931b208602ac09c872b18f106fe00f825b101a1ef440287550af206fc2a382b3039b36240e2c01f0af2102c928816500020fc41ec937f0d564c6c821838705d202ac09c93830e5630fc20c831713ae0dbc91341bf803e096c402875503670004191802b17ca033e00083230056007c2bc931b208602ac09c872b173901d6022801f0002033c0d98075037e348400f85790b4216ec4029053210a36620dfc5790b4216ec40687bd07b24dfc202838f037714a46a2407597ca30344f38075179906ce00f8045036606fc0dd85790b4216ec40687bd07b24dfc366838f1a2506fe0d98001008a033c00f81b9837220343de892c8373007c2bc81d517f506ce02281b3037206ee00f857919ca0acc6c441b9803e15e42d085bb101a1ef41ec937f071e1cec1598d348367000402280cf17ca2f341c7801f07b215e400081b3210e19bc48f89e7109506ce47785bf101a1ef44f3906a819f16cc29680cf11de136c7c240cfa3ca03b440c82ab010a1a2c33480cf0aba23b4869921e808b0114078c159003d011600f81e5036200042d9868b23ca2064296804501e203b40bc82ab139e136c0f88085024a0c0c32288c482d71674a004159836207840a240fb9d3e28c2070d10501c1022e0a1850080eb41ac833933080c30e3c02ec1e32445011e1ca80608083017408d401f8002007c18283eb008e000400f813b094601041f5830517161b5c20990491696252418a81f30d2e4cc45c18837107a20fc22687990f9e2c1c98181a7081207e43a8827105420a8c05580c90cae2dbc3068b76808f03140de8413033a505a020c00103d2007e000801f008201d415d92952192022c5f285a11b1e34840238d988117010400080c5097215c43ad90c9252a164c15d80fb003e022c0b58405036606e416a8dd11b86056434d84c9183a393a0dcccf51a0e33ec9e0822a836733bc6e08db71b661d7c940416b8e7634bc07bc2d51a69022e0208001018a0fdc0de8139097215c494a82bb00ea007c5e68717181901065b1808b00822c1c07b82a882b315dc36b84050b42069c1ea890113de16f41588805101a1cdc82987bd1c020c9c9bf40f780822c1c045801f00020fe407b857516de03243348d2902b103de00080f702b32cfc2028b77121e443a020c08b036601040ac816a836706cc000416b8002019c59f840301160f5400f93cf05022e0a07bc4050b420f5417c8277103e0e3c38a816a80830c8c020408b803e03dc0458b6f03762d2c000841d1842020458d408b803e03dc202808b17162d2c2d0800101920a9c0978efd13c60e4c348838705d2244458d408b969600040dc8b6f011606ee39d82d516ed06e61f880c90cd2232469480f3121a27645bb40f7800200ac583408b82c6000200fc001003e022c94a80c505760fdc0de90c9027203dc69081b90b42363c6cc8d8325021d9c4208d930fce226c29c8d78837306e45f280f78116000406283f7037a04e486482bb252a06e40f181bb181a03dc5ff41bb83c62f32045cb630372022a0b1c2f9083a058c61080fd1432195c3338795004e41b20dcc00100ea2d8c00f800100ea1c540158819279e2c340b2841716de2e0c2518575036f1adc0df87fc803f00043ad8b63003e00043ad808a803f123c000875b003e1b640d9c5b30c2903de2be80f6835b0e5416341918b46))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c209814b07de012c742932f005e173c22a92ed267a427c185829b226e01ca025c00b0e1616cc025874c809b003c005800125422974191800b0e16104c0a583ef009a1e3c8c3800f0c52145c997881923ca125c1b880ff0ffe437c89482992741013600781b10b6602640258aa715ba29cc16a8ae28097002c385809d01b101062bb816a80170104041832300020fac209800f161a002a022caf303e62b12005c81902f216c470e91e50356298400583d1114a208c13c4041800201042098301001e2a1a020c00f00020104022834b0e76003c3ff80cc808b003c2d980990089011e2bb8528808b00040078a5d001e1ffc576859d001e2b8c539893f221d01060078af2807f189c1c0402b95d221dc5624029a6864a544444021832a39c200fd1d121ae005e032811a801f007c01f80010056005c007813b0e8e008429c81e11a26151c69f402180520004015800f002e00841f5803f003e078417c804b021637646db80fb1b8500a6000802b001e0be4997400f801e00a401f85a1003e078400b8d9907ce1be41734029807e007c000802b05f2005c049840500de0e340148041029230fa020c01f002e024c01f800100560be40204029803e005c049803f000200ac17c840500de0e1c014800f0b42078410c8047016e18bc61a400f803e00fc0f080010056005c0b1800f00b6011429c804c808b007c01f81e10af21684015800105f209dc40f805b139e16f440287970eaa003c0b183f907be012c4368e61015604e49c182a11a5201dc0fc812b0089016e000802b001e005c17c8163007e007c0498041880a00a4118806e807f000401580410e8e019c5e6800100560be4020932f002e024c033803f21220e1c09d801f021604fc5ec859f062a02045ff4041800200ac0338017003e010402e8bc500b62f9c15389b7139e287429f8be080bb0104000802b00ce0be400f81e507b2042c03a805d07e20a9c02380ad0d9a1ed474f8c0c815b2f545ed8bd3131a2f4203ac01f03ca0104000802b00ce09dc17c881f001e058c16684431785011e17c804680b70104000802b00ce058c5e6404180820004015806717c90106000802b00ce007c2bc85b303ca0e3c48c80410e2203cc02d8c01093a2f5202dc02b008200040338017003e06c429980748083007c000802b00ce09dc17c881f001e07945fd8bd901c20962015c0410e7600ac205801f03c2005c049800100b60c142098021265e412406480ad0b4207842bc81d102be1d842648755127a0492064c27f1a61016e020873b0056102c2d0801f03c215e402d82e9273e19943cd40ad81ce34d202dc0410e7600ac02d812f0816168400f81e1002e024c00080ad1a5e032426a811f01be033c0e8904f0bd63512067c01709aa0004334920a815b007c0f080f680b7102c00f81e10af24924294939f100a039c3aa8d3500b607546c5405b803e07842058579273e039c69a9249101a1ef440287550a8e0732015c041000200ac02d8305082641245e6405d97922f3c46d8bca80b7010402d800100562f94000802b00ba04bc5e6405d800200ac00f8579249220143aa80cf1799016e000802b01e1010600f805b0096005c000805d00820c14010932f015a14fc6e140ad83c2443c16a876121263702020c05b00ba007c02583df0216363c02080e71b85017602d801f0096042c67d4029880a00a202dc001002e016c182932f003e024c2bc805d007e02b40864021860a0324010413f97a62ff44108bf6821b14e460240ad8b3a5004606405d860a0fac20984350332206202dc01f00b60174056891917fe042e29f8016815b016c02e80f08103440c3cf83b080bb005c00f93cf0a7e017448c8dd280bb007c0f28d9280b7007c2bc805b05d201740ac9249101a1ef488e8be480bb0004181801f07be005c2bc8b0d0a7e01740f289b30501017661b8169188d016e00f83df0af2016c0788bbf00c22f9202dc59d003e0f7c00b80930af200048f28819161a03b40b282ab0182049426485b7100a1f844a9805b0a7e01746c7806188060a0202ec01f03ca363a02dc01f0b3a15e42db88050fc2254c00b853f19c606dc669403f8992286c09280c917e500a61c7806e80330aac02d4017802e0004014806100321d1c693800100321b9c3a382f907d601742d08067195a007c2bc8daf210a3a7c42088050e4e16f443684c90156049404282f6803301740408d790002019c65682ad003e15e401f80191b5d020602e8d79003e012c1ef800100ce32b42bc84050101018600b802900ba16840008067195a09dc17c801f0af2003c0b1881f021616f440687bd265e29c40bb8d7880bb00040338be8808316842028060805300a400f801700ba0104000841321823162020c0410e76102c0f085790a5202b202ec00103d200a400b805d1af21cec086812f1a4d043600f81e10af2378c9248805101a1d543de81c51a4d017600b8ce91af200a4205801f00960f7c2d081e1002e15e41c7828100ba039c6cf85351b3903960d187b4815b27646d1404183c215e41ef804b0082102c0408d7b1aea23ac29a8d7681033c0c1408da70a6a36aa020c2c319b900a600b800100520c1409d932f17d2000401593cf1aa636a40f98dae8053005c000802900562fa2014c029002e01046bc801f07be15e4668828117d24f3c6d44041961a) (ReplayFast.packedGroup 6 0xba003c04b0022001c1cf90650ab6103c824874700d24cfc19e85130036076c34382d1246e291a00dc00100964d14003833d00220fcc84d883b267e0e7c3a380690ce239d40a993b50a26006c0d080350592176404e400780964d14050805b000e0044030806982ba1162003c0a100964d141f9801104ee001c02d806180022b44034806081434cfc025c04b156d027681386b70a9102662418094812f15f4157404b80964c9c0174083862a0e2c19a89f4809700bc29e802f001e012c579809701322b0435b8082813304a42a44097805e012c0078af3159e0f84936883d0e4605d455d40958b4a069c36b8562809700bc93f8a73012a00bc569804b067e14f43588083871e3c5c574404b805e2b4c04a85a507aa00441c7804b01062a1a025c58d038210bc0258ae881070f041df840507364c1404182e9209e415a04ac02f001e2bca041c415045a0e6c1bd837d02ca1bd484481d28103000463a40778002332203ac0011bc101ce8d790a306c101be1f0842925a61534044403980023022008c011268a00e455b4067a262062202dc00115e1004600891e51032016c41d92870e5a087a02dc00100722ad2008c0110072016c030c001040a2b9a008c0390a2613dc008806f00b6054c033806900360184209839f2092150c0d08097061501be00880390352016c1f98153062e47ac1ca91ff107639e4943820701410046000803900ce0044034806108260c045424069800204a4561401180021b6427b84191a860fdc0a98317072a275c0088aa106fa48dc5cd922680cf000401c805b267e2bc2030c00115a1016e0008ab4808f00046a140398a2600e4017881902f2107c8f2858d0b5606a46098769262a029c2b78689104613d201cc02f0a7a0184017858d008e00e45ff89e700b50186017853d005e1634023840500722ba402dc38f08421d9c83e813911c64e9a025c1390ecd011e017932715a501160008d6e807300e457940418002340a01cc02f0646003e384800e805f0004577400fa13e1e0c22a92ed0c0e16640d485a926824d9491a86ad07fe445c4168446801700046cb40078352287a000c007000201a4007841f005e020c6109411001647941458e1b0d4e2b4a007c00f000e000403483f1001616cc3ff8a5b03822bb43ad933f11322b545678acb11564e4a000c00f005e002c0208039000200bc4348082807300bc00580388083293c0f28aaa80732aac0f18a64800f002c2d98007083a00e40348c2107e209dc00787ff0082011c025800b000e00e4034841d1842003c4fc804700822b1402d802f00e60254200875b008a29ca02dc3f110062014037904f20a608040c38e2f0cc6195c4a24047800e00e4034841d18420104005800f13f209dc1f8805b035621a403387c500ea011c40687bd158a2b4c3668b1a80b700e40348007083a3084020800f13f2016c562806f012a1d6c0304075853a4922039c54717c901be401904f0cc62e72025c1ab0f8a012a033c27707e210740d587c5008e16c461085950cd20a4c33c893301fa07dc2b081dc80c3232445e405b84ee0fc420e820105ea41ec0238e2f1d060bc43e2404b8e22307c8d080dc808f0fc410083cd10f638ba020c3f1072a0b4c0d6831723fe1fe46d04039801e00bc55b4007801e00bc3a1802f0e7600e42018001000e01043ad804595e6011c52e4041800227e402092490aea3182020c73b000227e455b84031006413c3318af3158a011c77e8395062e30f452e40078002011401780410af2001c3ad8b4a800f001c9c44045805e00044fc80410af215d469789cd14ba24d42a38548808300bc39d800113f24924401904f221e2b8a01cc00f0081001e3ad8006805f003c01780390d4e0102017c02f0072003c23783fb0b3210bc0aa8899005e0fec2cc842f0272427c0058acf00021ffc0688aed15961c7c0574039801e0004017805b00722bb4020838f07aa012c0229389249201841408805101a10043aa87bd074e0ba455385912712233c1fc81ab064601dc03384a302563984436813901562a0c845406784ee37c41fc841f0356479409a90eb01f221ec379844b1d11016e007804b00b501765be8b770ea62dba02dca5d12322ba2025c04508de00ba022c00f008a012c0208a7311d21eec3f38094808b00e4576804107aa4e24140840514e501060058ad280731ffc000402f8016003c00087ff00722bb4017804507ee070419183e100b6078c3ad804103e6282c5868ac1157a225455f405b8eb60fdc0e0800f0ffe2bb42ce857711ae1b7c42087e704350116005800f0b66296c586804503ca07cc528404583e62aea017c00f005d00e600080390016003c56a800f0ffe2bb42ce81e303ca29d452f8819161a1d6c0b28ac711ca2e440db403980b60174434888300b60174022838f0016003c3ff8aed249220343de83a705d216cc60f86b1100e1c8c3698637252621a4171825d1bb231e48f280bd0cf60b6421f839b0071017602d841f0b62003c1918131001e4e2400787ff15da01141ea80611a0d016e022800f00b615d4441875b15bd016e3ff8aed07aa0a042028c0c808b002c0078ad48017003c000800b0e8e2adc00580450e16495400040458016000416580010ffe0114576404d85f60e5c982817280971d6c000402f800227e44758af28017003c02680830016)) (q (ReplayFast.packedGroup 6 0xba40b087610f6a3a940bb8ac5070e0c5c543860f15da169406593a702ba38fc0ad8ae882c3057c174802f0b0a1c345698f0100760f9c3aa905301aa1b84931828f15d22a6c29889a915da0e1c2d280c882bf00bc2c2870d15a63c0420283e710fe20442168ae90f661ed4298904f0eaa2bb436585a511810576871803b005e1c345698e11080a48bc09c8387071a2a1c71f8ac482b35044117414b8186479407693cf24ce16ac117853d0295030e8f280ed103205e444b926700324f3c2ff84d70caa0ecc061853d00de0494255815904164a220acc30922f608820a5c5c9029320640bc91e5083e06ac0a486510e8105260d584310d12495a0a2c5cb1f2504fe2028a78827704e40c040f584aa018a06bca2717e502fe597926116dd000e2268003000e2bb2001c3ed000604fc0e1855b20b9000e8f28003032603d405f80b5128e035c09d400388220fb40de81c30ab6390488080ed02a2000a09fc0bf016a062a09dc41107da06a40ec841107da156c3b991de826b0c5c943815305760fcc36741318072026c0ef800a825f225c0d040e187b64b2a06ec45b00d6255a06cc041221e03e2068c57b0c95011e241857b0996192a01dc04700762f3405b8d4501a210e469040d1816e351406c8b4b006a034401440d980762f3406c81b10842144c0378ab6816f00ec5e680b701b34f3c69f40b7808e00ec5e680d9016e348206cc0dd008e00ec5e6927f0b560364690844d0822379421e8985093e433422040d9808e0384023803b016e2f3201dc0d9169600ec0ef8d21156e037492e8c3280772adc01d8d2101b20334023403b81ba00ec55b8047093216a495291b511ce35142c386710bd2342c69d403b808e49dc55b4001800200ea071c00101c504ae0008e74823f000485e410d800242ea085c0011bb503fe0008c6e81fb000463440fb80022c6207cc0011b9903de0008dbe81e700046eb40f1800236b206cc0011a864c9c06c40e18a6e34fa068c00101a2350a06ec0010e1a350a068c70d0002350c06880d9801e000455b8d4301a2348429e80011a8a350c2c684b9192234ec38e86950afa20f43f18c330122036469f812920ea344c09c839b041e427206cc0010a6e350a068cab7000234846a180cd8a6e01ba05cd23720b502be20e924a8133168c274844f0a35022e68f87de80ff504400080e30d1501ce0b8904f0f4201ca037c001013201bc03f80e31a7a2e046ee838f210a210c3de817712de300ca088cfe80ff01bc04c828500fe02bc9a084d70a7a2e0c69f8dbb1ba649ac957808a815f2e0c69f8ddf0fee42540ef8c0480df000404c808d01c6039400080e3008e02bc03780b9000220542c2909503be0332037c001102a0e3c8b783d717122c145aa86d70d2e27d418a806f228e1e8a057c00101c6011c057838f01360384605800103be169420280e307ae05dc3dc87b302ca413c36580df066e31da05ccc0b1a4635c2057c001071e038c04d80af181634140ef866b1b9d02be0008a770b0a42543b181df05d62ef204dc001170d023604c828500ba01fe93f92671032194c0bc807f07720ff203fd1e5083e06ac1e89183031d017604c809b00ba01fc0468c0d2682135c29e8bf31b922ffa046c5a903be07bc74a853d1bb2359c9a087090832135c26c87051b8636dc6d28677068501fe1c780d880bb026c03f8b071716069c2d293410992135c26c853d16ee2dbc5b38b7d089e120c2bd810509d21f7c3ea87eb00ba130428d81c91c9901fe04d838f050a2c1c202853d01a22df4274907d012e02345b78b1b017201fa04dc09b169606946a293410992135c29e8bcd1a6a34bc69d85a503be120c2c180b109d239343fa409b96962f3400086d907ae10142d281df088a381c82786c7039e05bc69784d70a7a19d469d8695012a20447cd809b05d612cc269409d83be0a4204cc0af013a02646ef80011bb61b5c1c783d517060694842883710861e843de8177180a49fc93388191ad61f946808165062a1f6c8a2817c8133000404e809901ba3782074c5a5221e120c22784cb01ce1d9206ec099015e02745c580dd24fe35cc40c81690d6e37440b28dd90ffa1e9c29f87f3032236ba06ecc0d03be07bc29e8dd8813302bc04e809901ba0384072d4110d150386000838f210a210c3de81771811033600080cd17ad037604c9085107a1f8c4a988370f42037493f853d1ace206435b915681bb0e3c04c80d9a10a210c3de8177107a1f8c4a9853d17fd02660008b87013249fc29e80d196fa04a425140cd8d6e24ba04cc3d50a7a033426b8b6f160e2ddc04c8b7c819b2cbc58383d5034e1b5c5be857d01d2025441b8481019a0172067c6950b963e92066c58908f502be04e8d451a7e00040578d428193077c202858507b205dc3dc80e50f6502be0578b4a816f49fc68981290a7a34ea057c58507b214f469d86952699027604e800101c614f4018c00107f2038c46183f90b161c2437886ef0cc24d940189191088d02b6048831e813b0004071809d163e4d040508ba103be1fa204ec09d014300041dc80e2813b2ebc00080e30a7a000407180a1013a2caa050cb2f03be07bc660409d83be1c247c8406980d22f2c34a8bce80d31a5c4bb406185d242849d3405b80b631b434b8c2e80b71a5434c8c34809714dc5764035800e006e57680118a6e) (q (ReplayFast.packedGroup 6 0x105498b83bf06fa08b404040f7882a4ac207ac619238103a613180f51f71035623a91d08197032c25388c48133101404c40d1801e374a04cc3db03be312a04bc099012e0c0c1828c4d0a6e033e0078c70819723147708469200d031e0078da8818711e48e58446816747940768906812f0be418282e90a7a038c00082bb01ca025a056c06f11ad02661818080812f00e40038131001601042f180f8811b001c36b80e3006e4a1c0a982bb015604ac03b82730f0a0f9414b408b8a6e020e5b1801b1705017629e8d8e808f2df434a8b8a806f03dc02380031b0600dc007805c808f03dc02393370075018603781b10035011e19180471b06047c9328002808f03dc00180470036017629b8dba808f10840d8806f0a6e03da01bc53d01ed006e007801b006e026c00e8038806f14f4007401b801e14f400d400f806e011c20281c7001e108404d80e301e604c403a88d303de48bc4088e11008a00ec1c38139010203bc71f804105d601da01bc047001e144c21085a900ba023401b81df00c2234c04187090bca239c20c841d1ab635840748cd88107022c023800f006e01842bf88d307b2077c2108513011a017423285a5080a069c04b86d724da384441b88410106050409e904f03da1c9c06786c7039e035491b871908b6113c0a240979a0e35cc0778c788117011c01b81df1f22011c2d2800f0842144c046803700c2234c274808b0afe0f640ef809724da172c041409787b235cc08683950b9a33341f885b9040231e2045c57f07b2077c20284d70106498c6e884fb085a31e4056838481070f640ef8405106e2104421904f0e4e1ef4363931b085a037c0bf4061808e003c01b83d903be1084289808d064601742d2840500c237642c280c90412378c1c3905f1ace31ac348831701de15ac67d8cc108c6370a030c5a90e121794473841d19f636dc0748dc280bb011c2d28405001e144c210808d006e077c1ec85411b4a234c6a98419072a17946d7926d1c2220dc09c904f18b2222c0e74047808e017428985ab24ce108411791e501da17240618148808f003c02e8bff09d21084289808d0b5201845ec8129181a162c384816107ea150447386910de22fa45fd8bf30cae011a030cb0707b21084289808d08321794606926d106e20f43f587e3031204e403081650a822fa404c8bfa80c30e540d0809117390176210805c801f1084030805d00c21084007814b17fd003e9a2800f09d24d1401d92ad0842020c0a58baf181a025c5f9408387664cec0b38c0c80c306c401b405d81c6012e0728038806f006c015858b038e144c21080370992172c26b802916fa01745b78b7709d20fd40ae84830de21a4432b80d0806f00ac9a0801a8057006c2d281a7038e00ac5c593450b1a4ab401d838f0a7a376433a8699006e090c25184190096370405980c726760efc254819b033a0654245811d0ace072a025c69909d2123c2bd8671020a3a64812901909221f7a01bcdd90d32135c6e08dd10af6120c0828e99011500ae00d802b006e14f45be403789d2224a017c695111d00ae00d93450a7a4ab41ed803b071e00ac338858d0cea00bc3b38129012a3c5c09c84a30d62427421783ad077e0ef41bf839b18be120c632402f8d2e0e3c6db8cc12752063480084a3073631aa015c03b0d2e135c059829f26760efc1de86750272066c2a0819d032a1d9c0418edb1b4a3ff4251846906fe11e47fb401b8b4a069c04d80e300ea1b5c1ed801b20ca20ec102857101ee03cc44e848301f1006e071807508421c4401d8697002203cc27488908023038c03a83db080a069c14f91b702aa4c5407b812b0ce201dc79d80ab0f0a242441f83b706522c2a003c0e300e9000e0018af3000e29cc017870906ea297420f85e50076006c0ad8ae902d249fc562400380062b4c0088ac5071a001c539881902ca00ac01d8697006e2bb435b832f0a8a4e5a01bc00714e600bc40c8011158a01840018ad3000e29cc094818315d900ae0018ad300222b141c6840102b62ba4094922f01962bb2008c007161a29ca001c003027e00ea001c02f000e29cc93f8ac5089a2bb40018a5d02d2057a003c02f000e012c0088aed0b4a00bc0038037130a1ac429e854115d22b6427489530fbe1fac28c844f15c5001e0038aed15a6101401b81c7005e00d452e912f212a2bcc38491110a6a00aa003c02f006e071c0038a5d225e07bc0afc53d15d1012e9938a5c806f00ec0e3802f02be00dc065804b15a61c344c2852f0d064602025c02f0842058a01bc03b005e4cdc9a28ad314ba00dc017803b02be0fd4352888715d22b1410e804a806f00dc579415f8076057c09f8ad282bf00bc01d816115e6071c210815f02c74d1489741618b1625020afc03b005e00dc9a28a5c82bb162c49d413fa66e00ba065c02f01964cdc56940cb805e10849a293cf225d01862988ae8806f10141f380cb00c210b43da87550f66413c2c2887f02ba2bb42d2813f039e204401b415d805e14c44088ae88197101484a40618b0a0f9c01d80610eaa414c06a8e2520be1b84055828f02721a4432b8a9b0f862a1a030c03b080a108406581b10ec21ed40ad817715d20e1c0ae81cf03a2059406f815f23b6384454381391c7e01820afd11112562b120aec5a715c5056e29e802e819716141f3802f0e1a2b4c780803b02be) (ReplayFast.packedGroup 6 0x3b606b81df017d00669e7855d02020044a0880a7020a00042d5905d012217fc29e811d021203b41d08913256a00640d04109836201bc0b6803a820b000400e93cf0022020a07fc011012e00166548005006d03f61ec83d7165d03ee7c28f8701923e0a07cc395062e068431f8091077a042207ac74f0c360922079c68926e103961de919e8147028c07240e781ce3b1a078c5d90c8d03be34c803a817702bc05d893681630e0c05840e79f0e012c7c140e589421232047c08f14d903662e58000816301ac1c040ab8a820002023d1d11206048a008c01100020c1c072401180ea00dc008830700020ba436c80e704e6196c1f28785107e1e1c06c829501563b0498580b10b0e011a073c097060e3062072d2a518f102c62c0865b04e637cc05580b11d822c6a06ece330239004617f809701ba00040088c81264e4cdc29e8cfb006e00ec9898b3e81bb000417f80dd08ae341a06ec001254a000404b80110ce103661f1932280cf019c93640d187ce0f9459740cf81924062066c083189a077c5ce404b88d6012a065c46900950326233804a818f11b4025406f884201ba027c04f01e9031604b8268811302244e940bd82ba000205bc4c70aa2130a053c309012e0c3a04ec03b140a32a204dc6f106561baa047cacd03be295a003c0e3000e07a404885370a7a033c6264031988e2c440a18c28800f038c08f83f92586038c04d84d7023e025c1fc85cb0b861bc432b8661004e00c4003856e806304b424680a70235001e071809b0b96047c1fc86f1012e136402585070d0a00c443d808f0a6e2c54003409ba682038a03fc07f009502360688d8e8073012c01c882f1c5102262c580008103113c025407f9fda3b5c2348fea80ef11fc065804a809b14842a7851e8097012c0268d7880eb0044000404d809a01ce29b8000809b0004026927f195a01849958073064614f433a84a51f49013603980011aa614f44c286b1254a0c8c252838b009a2d9c6d48169261a369a039c001266e349a030c70d000101360258d79264e0002025c003000214dc000853d018d01169a080008083108406640238a7a000200ed1e501da16ac01193cf0b1a00741d9814880733aec79a846d1e6d006e86b8013002a24c2008c58909ae46d2005c0b70075001e06188628003000c0008073001600ec02680450082006c8be80390812001c2108011013604c484a401181c61084388800b0076010400d917d0072001c0008387009a01142c9801100ee03cc0c68181115e00da005c041003610742d6800701c600041c3839f00161c4438186b11e2e00041cf800b0646010400d917d007203e42d38007070e03cc06482050135006e0718001009a01140858061073e002c00d804a80c30004085806100e701d4005406188420182020c041000201cc0268045000e038c00083870d2e02041d1800b01ca00e40d3807f00ee03e404e80c5013501fe203808912dd01d61d1808080e700ec1d08080800301cc001800100820bf40404001809a011403a800b0802000c039800100fe00e40d380bd01360fcc16d808c817b000c0398075012e01dc026804500160e340ef866b01f1006e1c684fd003501d60398003060e0202039c0750006038c039800b009a01143888c5080e701cc01d804d017a107ca0885b1103247943bc808101da461400c40bd800e02f404d858500e600ec03a800b07b60134022840102620364752877f11b21ed414789a900ed036603a800b009a0e3402240bd80e600ec0718075001606c44668137021600ac01c407380ea002c00383db0dae01340228401062a0e2406c809b018a01dc05e8837107a210c3cc87bd02fa25bc020841d282200e40d3875104e20a1c039869b021614d407940c5800e013402280c5236e0fdc0de813b01e503660058323000e06c42c2806f279e00e40988f0080eb0134022841327ce505c03a809b07ce000c824803b210a1a5c1c5883d0f321c8c981808103f2024432f40bd800e1e149408037053e03ca026c00301fe001c06c809b020a02f4206804d008203bc01d80010d2e10f421a83bf0786183c842810b106e20f482787e312a603cc29f80f10102024406e80f901ce0a242278165233a0dfc28781a104661bdc79481f5014e1422077c0bd081a21f404040d9817a1c3c04040bd81c602f4005871101b200e40ef802b01f9036600593670216006c0d8814f017a002c0379367026102f600180ef013603645868039017a00ec082800701c6002c388838f00221cf2077c007161a00e406c800b080a02f484a803a81b302f401d8003000e04142068001282e026c5868039009a036484240bd8006001c08281350136161458680391172042c2d280bd001610141ed83170646003c27b820920be020434880ef0ad6010403b81b501f102f618b8007020a02f41f48b0d026a00e407d809a820b0e6c04040ff961a00e207ed1110215036641b904f01b103ee1b3876101b1021e043878081ef09bc3d58264817b0bfc89a804c816f1a5c093404d87320bfc2078105009a001c35889ab282e02dc04d86972619013617f8387087a013400389ab016e0bfc2078387086a0f0407b843d282e001c08280fb210a20f43f186c30dea03fc18e82df12a60de407e80bd03ea04ba08fc58b01c504161cc82ff087a1c34082410d806e306432d8c78820b)))) (q (q (ReplayFast.packedGroup 6 0x940658fcf1f560a34016879315ea0ab43b7895f103a466c80540258012000476a8ecd1dba0a3465d80810a6e3312010c6010c76175426480091176024400c401ba6aa21f200cd00901963b8a008c5cb01f500362c6814c8013006c00080090b12135c9a0853d0a6e00640088097001e2f946c78ca91b320f9404a871d00ce120441b81390fd64cec71d80831a9e050c254800d0075006e000800909ae4d0429e8537003200441748d93180a374c6ef8405102215f40ef876301164d1401d400d82260e5403640098042000404b8009022e172c006909f0ce20434814400d8042009400880010a6e14f404b801a801300940108009001a000429b804100de06540c2802b0a7a15040088031007100360048021005600042a0800d0c8a01da017d01101963baa009c1012031003600080130b1a150429b806b005e06742179279001900be00085410a6e01ac93c8380802700042a08537002600ae00081130336427429b80110a82006432280d5005d00960108009000200640088097268a0c5c1ca802b0232024c03d8537032e066c07c80250c8a00be06680fa805700241ca8001268a00842a08537062e00640088645014e009406680e6804b1054035932122b90086004800101220e6c017934500d2009403b82510a8216a494d841900422352012c0010a7a150404b81170222172c2e3802500f200ac03e40258002171c2e585c3022e14f40488537030a06540bd805b256a06bc012405b812e000403e90b7017a016c044864d026501e61cd80010122068403c82350466244c03e90b70112193432780a880f3025c1358347017a01f2034c0010a82024429b839b00d6004c22e84790701004e04b8012805f002400085a9005e12b419f853d012214dc1cd82fd00d201bc0d4858d008206844b3814701e501a60008009005e0cfc35e85a9095a14f417e80690b8e46f44af809b01fe40a2034c0010a7a4d04076402f800214dc384802f0a7a03b2017c0010a820004004806f0a7a16340d484190b520e6c048802f04a2235487885d7008206841bd8147077e13d438d856f016a1232020c195075a4272017c00100de14f42c685a90122025c2e5811b00ed00ae02d80988013000429e85370056002417e8001012e4d043848078801300240158011074a0fd400080111186029a015c02b0012000429b853d012e010407f806f074200dc034865b165e305c00c8097005e2ffc6f18c98805f1604274802e80d303fc6368c73012e006406b8097017e234c6204041800214dc29e8011008201a45b18097002201a46cc80d1014a0e8408440a5802236642c280a5188e13a434a86e2814b00446244069870e025c174806f01fa10141d0806903be109c3d9904f0efe077c620866318e501a658e840505d201a42f38b6a80d31014174857d01c1010602083a100322e72020c019000214f45ff8011012e01046cc8afd17ba2e949898bc4805700240ce819f000214f42a0801900224d1484e933d074a045c33a825f046e02940158069207240fc0638ef48057000429b8009033a4cf49a2853d01da163421783d303620e1c04b82e9080a10a43da9053006e00ac51b8dde814b000429b8009033a4cf49a2853d01da06c400c809701ae00dc01580a51989004e86b890301b90026000854100e6002405d801281db19d404b8671002203fc46b9024817702ec061c0c3000102ee00080910a7a025c2e5811e802701cc004809105fa000404b853d0026162c02a805b00f201dc04cc7450c7901e62c585c300f20ef41e1852280f3162c02d86f1258e4644977869f0d8a111a02ac7090001004e02a8019000201cc00480910a7a025c17480bb00ee095c078807d0b8a02e408280ff01ae02fc03780fd01da004c202834f085a3dd409c87b500f202643aa835b11fa3572082c09100ee02e40088257012e19c408e870726aa02b4082411d812201dc17e810b92be4462082c101207102ee02a80010b9601f604b8671003240a407f80ed1f210156000800905fa06a42c68055022e170c2e5871b077a148a02ac001268a01cc00480910a7a025c03b825704a203c49399341017201f40ca80bb1f5a01c480c810500aa0cb47f6407d800201dc9a080b9012e49cc05d8fad203601f42a480ff0bd225ec1c48ffc8177002c08040798032025c17480ff01ae02fc07e80ed080a10b43d987b5209e1d5487e81ce802719c47c780ed204d002603980090126046408986450336004c06a80fa8027000484e801900220332004c0730002006400880970a7a004c00481a102a2055c00dc06f162231246228c47182237246144013812e01cc00085410026191400c80770b96171c00d867101ce004405380af0176176410b810d13be400c7d99041268a0cb429d401b800200440538097021624dc00d8078821702ec375405b8bc2175468b809a8037176405740138002150429e8073012e004c2e185cb0b8e116c2f085d50bbe345c04d801b021a3a4a009c0010a8201cc41a800100e6150429e810b0002025c86b890308b6004c08e80db268a1bf437d805b2059042e03980010a8214f404b85c50b92042a08fc5c50b92046e41a810ba1ae240c22d8013023a17842ef80db0352006a082c5fd202901c69c08ede80ab01540ff876b0ee2040c39980711d863b4c776880b1db1040680680cb1dcd) (ReplayFast.packedGroup 6 0x1cc046819f000a00ec32285e10baa0e8435680ef0025003e00280091fa10006004800502420164011800f0002427c005400f804601cc0488c71019a003c00e400b8cea002c041400d8c4e00ea002c009002e03640028f91001a3f5a002c01500620364002819f0082012a00bc039006e01a46c48483003a2f942d381a7002a19dc01884c9000a01cc6c98081097e1f5c01180371b1e15ec2748e8d0e710016002803100bd005600f801500d20014018801701b2012c0878f9100e6066c042819700f6024403380d30199005e0028031002d007e002803100120094039801e804b00e400380d900620014034804f002a0094025810f00e6066c0cb809100ce075c0664025800a00c400480e71f12043c7c180251e2a3d9c77d8f8b057201440758460804b012478a4015812e188c06c806e800b013c02680050146177c012800501b2028c2ef81150062025c0254005800a00c406c8052800b001408a803101b200542f0802500950056039802301b2045401884f5002a435c025d0112046012c7754097806200ea013c08120210016004856f004e195c004856f004e0f0c0d483c9035600e406c843b0de2025c06080bf01ae07f40024097804600242b783c3079e06bc0d4803901b60a8c06c86f1078600241e480d9087601cc04b8201078600241e4843b035206ac0668f90812f06a405686751d710196004812300ee019403990d68107020c80680c9204102567e88fd301923f3a045c04700ed022604880730199020e81b80cf206101f69dd8fea80f3002423b885102450186030843c80e3189401d400d884a3fca000c00d00010046008800080df111c000406da68a0002035d337000101a624c800080cf4274000405d893e0002027c5c3000101362e38000800f345c0038942808700042d4841d009d0076586841f014236649ae80430e821ac40008d93103205946c4801d16c60f9c2a08081009a1fb4829926d00b9010e6a780010166021407a8d931b12107c2d5854102b2013c04086b70dea40d4777853d018e010a02fc62b002f4354004805f002d016e00480468087168c2d581ab083e479440c80df02ca05e402687f10e4a02dc260867709021c1438385c9008500fe322839b0036015c01f863c80af191400d8646805f00bc80e4053809e191400d841d0c8e042c37f404f91aa006c3224049897a3e2a021c6892795006600c90148083188401dc645003618f201cc4d7000100ce06c90288063136400040218012049200dc605003600c47d686030c7600cc8bb8255002600847f6832d0c0240541288fd1051a00e4000870d013a10947c24033803600c43009015007200c4010801b0c0a180c31d803b0082257c37a82ad00863fb47de8049009e0984019901b0ed60d6430e8224809f1b247ef40499fba098400940438082257c15680390dea181400d80311f5a0084301863b0baa17cc22f916b2716435486d80710a26010c02d80490eee1dec3be90e10ff61ccc0ff80571ffa3d147ff861d0d020d7c35c40498446089c30e8fff06ae3d3a020c03b0c0a006c0188fad0042180c31d85d50be6012422f916b21b601c40298041009e3c7c7958a291e1d01067dc8fc508f20102027c04f1de23fec8c984792079014e3bb90e103fe1df439980571ffa3ee47fd8f1f1e8a1924160805308f23ffa02bc32d1de60afc79640498c0a006c01086030c7601243bb90e1006609847e840498042006c03482611f7a3fb402b8eed205e01248c986190452406c909835500ce3d3202bc057101646248a58355203617642958f4880d33f247db8fd900ae202c8c4914b1e860d547ef80678a56176202dcfb91f8a01063648fc6807717cc301801b004200c43028fad05d20a34020876f0f221dac08185d50c76099422f803900b60bbc15682b51406485c01d80e880b7257c37a82ad05da016c7dc84251eb9016e21190331fea1b24818404183f64eb47f6403b856e3fea01cc03100364072019cfad00e2004c9148fec8063000c04880010b961754010863b0c0a180c018916b205a3bac7f98faf202200b4914803b0ee100c601086050c0640b47758ff31f5e3c9c01692290eda0afa010c04104c63bac02d8033007200c412986050c02180c31d8fc11f5e0a343c6902b0042257a02dc601205100e601c804181b200ca01cc2631dd640443008039205100ee399873e807318147d78031006600e40168af50ed6040c2119395055a257c815403984a603647e040338036098c12980310c0a3eb401980710c02405457a876b02063b7c7de9005272a108c01c901680670674302801b1f5a098c30191711dbe406479a80331e9100e6156895e8063097c00d80391fa100869c5852508f211c4129825f00420394018841d0e060e8c388403984be00042e58fd68063038c13384e48043172c23c80ae803718ec01080370006002430286010c0600c401c80910056006401d804101963eac7e7801b1fd500ee1d0803b00b63b34198819d1d75016e0658fab06620674799404180123b3476a8ed700371094146832d013a006c01d4039801213248128fd500264034249826304aa3c1c7c68ff11f7e041c212861f00ae420c79240318c7617540018009099222ea015cec701963e0a010c021000500964ae8000804318ec302848f0c02132400480c50042175445d85f30122)) (q (ReplayFast.packedGroup 4 0x6400b86c90026011491b400b815601cc0118007001a02440028009008e0014004809501f6006c022800b00d63132010cfef01923faa00dc07d084a03247f74015800e02ac0028009002a191401f801b012206140bd80f70042048c01e809e802b001c00a80298012018200acb0d000e01cc0558005001200340cd8197012202c404a80fb002a041c03380cc802b00540648b9d1e8e072479040159fde3d2c791842503922f92006c0ab000a0192003c009015600140cf8073000e19140454007801202ac002819f00e60e8404580ab002a067c01d80070019009600480ab000a048c3228077238e017200ac075033e02ac0028009004601cc023801500ed006676b80cb1fd5003605580050012048c91280ab0012010400c80250052032c7728649096e01047728617001a3b3a014c00500120094091802100820064805802b1dba00a47d58eb3010e11f49a58fbb050a1e32014c009005a0a3457a87930f1a1dbc1568fbb0f22018c179825300f9009676a80cb1f9d007e00280448033007c00c80050005007e00f8071203d007e77180c700664052000c005001201cc02380010c8a0244017401da036005e77480cb201d0006002800900e6011c01180fb00ee00040cb810723aa001403b80170052022200bc00500ee002c0368088802b) (q (ReplayFast.packedGroup 3 0x1e00480070002005a004c0ab0035001e00280ab0b69001600280ab0076189c0388057008200fc00080230036010c02a80d9246e000c00480071fa2005400e8fbd0026405c1af82b719a61a5466d4005801e03647c8800f000a02ac40c800a801f000403b80ab00e6016c001400b81b2006401a807315da023c06180268003000c0cf8093012219140398007000a00240008047001e0044005842500323132000c0030032024c000401b80ae01040374019800600a41d1819f0049005e055804a802b3d2475f80cb1e8d00360cb85b500ed002e0108fec800f02ac0028073001601e40118015000e1914078803b0122) (ReplayFast.packedGroup 1 0x2007c0014001800a02ac00380d900020664011800900ae01c405c801d00fe1b240094009800a02ac00380d90019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34309 : (runProg 6 (evenMask 217) (s34309,get4 s34309 0) p34309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h34 h56 h60 h64 h76 h80 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7724,(R u1 Z3 1)⟩,⟨Z920,(R (R Z4608 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1554 29),Z5296,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z6094,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z4034 u8 8) u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1088 93),(R (R Z4790 u8 8) u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R (R Z5427 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2895 49),Z6478,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4258 u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1238,(R Z5065 u103 103),Z1238,Z1238⟩,⟨(R (R Z2160 u34 34) u44 44),(R (R Z5573 u56 56) u120 120),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6956,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z544 76),Z4442,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z5719,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3527,(R (R Z7443 u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R (R Z7756 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z954,(R (R Z4659 u56 56) u120 120),Z954,Z954⟩,⟨Z1606,(R (R Z5332 u20 20) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6178,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z4816 u8 8),Z1142,Z1142⟩,⟨Z1954,Z5455,Z1954,Z1954⟩,⟨Z2989,(R (R (R Z6567 u34 34) u64 64) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z403 u80 80),(R Z4307 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨(R Z2214 u44 44),(R (R Z5604 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3331,(R (R Z7128 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4470,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u76 Z1453 76),Z5209,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2386 45),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,(R (R Z7482 u64 64) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3878,(R Z7847 u64 64),(R Z87 u98 98)⟩,⟨Z985,(R (R Z4714 u56 56) u120 120),Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2677 u120 120),Z6286,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z285,(R Z4190 u20 20),Z285,Z285⟩,⟨Z1167,(R Z4842 u8 8),Z1167,Z1167⟩,⟨Z1999,(R (R Z5490 u56 56) u120 120),Z1999,Z1999⟩,⟨(R u127 Z3043 127),Z6770,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z477,Z4344,Z477,Z477⟩,⟨Z1348,Z5115,Z1348,Z1348⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5641,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3378,Z7323,Z3378,Z3378⟩⟩,⟨⟨(R Z720 u80 80),(R Z4524 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5233,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z5812 u56 56) u120 120),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3642,(R (R (R Z7596 u34 34) u64 64) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4001 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,(R Z4769 u8 8),Z1034,Z1034⟩,⟨Z1815,(R Z5388 u20 20),Z1815,Z1815⟩,⟨Z2769,Z6382,Z2769,Z2769⟩⟩,⟨⟨Z314,(R Z4223 u103 103),Z314,Z314⟩,⟨Z1197,(R (R Z4876 u8 8) u103 103),Z1197,Z1197⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5534 u103 103),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3182 u64 64),(R (R Z6842 u34 34) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z505,Z4401,Z505,Z505⟩,⟨Z1381,Z5142,Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7419 u80 80),Z3462,Z3462⟩⟩,⟨⟨Z781,(R Z4558 u103 103),Z781,Z781⟩,⟨(R u29 Z1507 29),Z5261,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R Z7666 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R (R Z7736 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z924,(R Z4627 u103 103),Z924,Z924⟩,⟨(R u29 Z1565 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6114,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z180,(R Z4043 u8 8),Z180,Z180⟩,⟨Z1102,(R (R Z4797 u8 8) u20 20),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),Z6518,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z382,(R Z4266 u20 20),Z382,Z382⟩,⟨(R Z1249 u120 120),Z5071,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2166 108),Z5587,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3293 127),(R (R (R Z7000 u34 34) u64 64) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z548 76),Z4447,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1414,Z5185,Z1414,Z1414⟩,⟨(R u109 Z2357 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3533,(R (R (R Z7448 u34 34) u80 80) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R (R Z7762 u34 34) u64 64) u98 98),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z4668,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5341 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),(R Z6234 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z4156,Z244,Z244⟩,⟨Z1146,(R Z4824 u8 8),Z1146,Z1146⟩,⟨(R Z1972 u98 98),(R (R Z5460 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2994 u124 124),Z6594,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4317,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,Z5095,Z1315,Z1315⟩,⟨(R u108 Z2224 108),Z5615,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,Z7142,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4494,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5214 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z5775 u56 56) u120 120),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3579,Z7517,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3980 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,(R (R Z4752 u8 8) u20 20),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5367 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6302 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z4196,Z289,Z289⟩,⟨Z1177,(R Z4849 u8 8),Z1177,Z1177⟩,⟨Z2030,(R (R Z5499 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u60 Z3056 60),(R Z6790 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4355 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z5654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3412,(R (R Z7354 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z729,Z4529,Z729,Z729⟩,⟨(R u93 Z1491 93),(R Z5239 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2473 108),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3671,Z7635,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,(R Z4774 u8 8),Z1038,Z1038⟩,⟨Z1825,(R Z5398 u20 20),Z1825,Z1825⟩,⟨Z2780,(R (R Z6410 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z321 u8 8),Z4231,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1201,Z1201⟩,⟨(R u45 Z2084 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3199,(R (R Z6846 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z525,(R (R Z4405 u56 56) u120 120),Z525,Z525⟩,⟨Z1385,Z5155,Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z5691,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3471,(R Z7426 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4576 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z5982,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3715,(R Z7686 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R (R Z7740 u34 34) u64 64) u98 98),(R u65 Z23 65)⟩,⟨Z929,(R (R (R Z4634 u56 56) u103 103) u120 120),Z929,Z929⟩,⟨(R u93 Z1582 93),(R Z5316 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R (R Z6130 u34 34) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4128 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1114,(R Z4802 u8 8),Z1114,Z1114⟩,⟨Z1927,(R (R Z5439 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2946,(R (R Z6546 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z389,(R Z4280 u20 20),Z389,Z389⟩,⟨(R Z1253 u120 120),(R Z5077 u20 20),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2187 u98 98),Z5593,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7069 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z564,(R (R Z4453 u56 56) u120 120),Z564,Z564⟩,⟨Z1440,(R Z5197 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2361 109),Z5736,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3547,(R (R (R (R Z7452 u34 34) u64 64) u80 80) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7773,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4679 u56 56) u120 120),Z969,Z969⟩,⟨(R Z1632 u64 64),(R Z5347 u20 20),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2616 113),Z6250,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z4164,Z267,Z267⟩,⟨Z1151,(R (R Z4830 u8 8) u103 103),Z1151,Z1151⟩,⟨(R Z1976 u98 98),Z5474,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2999,Z6666,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5100,Z1327,Z1327⟩,⟨(R u108 Z2269 108),Z5623,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩,⟨⟨Z671,(R (R Z4499 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1474 29),Z5220,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z5789 u103 103),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3613,Z7558,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3986 u8 8) u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1022,(R Z4756 u8 8),Z1022,Z1022⟩,⟨Z1783,(R Z5373 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2719 113),(R Z6318 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z4203,Z293,Z293⟩,⟨Z1184,(R Z4854 u8 8),Z1184,Z1184⟩,⟨Z2041,Z5522,Z2041,Z2041⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6809,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z496 76),Z4364,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1358,(R Z5130 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z5661,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3427,(R Z7398 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z748,Z4536,Z748,Z748⟩,⟨(R (R u93 Z1499 93) u125 125),Z5249,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2497 49),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3677,(R (R Z7644 u34 34) u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4018 u8 8) u103 103),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1042,(R Z4779 u8 8),Z1042,Z1042⟩,⟨Z1850,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z6434,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z331,(R (R Z4238 u56 56) u120 120),Z331,Z331⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4896 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2121 109),(R Z5560 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3208 u125 125),Z6859,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z531,Z4414,Z531,Z531⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨Z2329,Z5700,Z2329,Z2329⟩,⟨Z3495,(R Z7432 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5279,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6038,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3721,(R (R Z7694 u34 34) u98 98),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R (R Z7745 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z933,Z4651,Z933,Z933⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2588 49),Z6146,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z4806 u8 8),Z1125,Z1125⟩,⟨(R Z1947 u34 34),Z5447,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u60 Z2962 60),(R (R Z6559 u34 34) u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z398,(R Z4296 u20 20),Z398,Z398⟩,⟨(R u93 Z1286 93),(R Z5083 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z5599,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,(R Z7078 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4462,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1445 76),(R Z5202 u20 20),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2365 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3566,(R Z7464 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7809,(R u65 Z64 65)⟩,⟨Z979,(R (R Z4695 u56 56) u120 120),Z979,Z979⟩,⟨(R Z1655 u80 80),(R Z5353 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6262,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z277,(R (R Z4174 u56 56) u120 120),Z277,Z277⟩,⟨Z1158,(R Z4836 u8 8),Z1158,Z1158⟩,⟨Z1984,(R Z5482 u103 103),Z1984,Z1984⟩,⟨(R Z3025 u63 63),(R Z6706 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z459,Z4327,Z459,Z459⟩,⟨Z1337,(R Z5107 u103 103),Z1337,Z1337⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5632,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3370,Z7267,Z3370,Z3370⟩⟩,⟨⟨Z695,Z4508,Z695,Z695⟩,⟨(R u29 Z1479 29),(R Z5227 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2457 u44 44),Z5800,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3617,Z7580,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R Z4761 u8 8),Z1029,Z1029⟩,⟨Z1800,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1800,Z1800⟩,⟨Z2743,Z6358,Z2743,Z2743⟩⟩,⟨⟨Z297,Z4212,Z297,Z297⟩,⟨Z1193,(R (R (R Z4864 u8 8) u56 56) u120 120),Z1193,Z1193⟩,⟨Z2074,(R (R Z5528 u56 56) u120 120),Z2074,Z2074⟩,⟨Z3158,Z6831,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z500 76),Z4378,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z5674,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,(R (R Z7410 u64 64) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z773 u80 80),Z4546,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,Z7652,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4030 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4785 u8 8) u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1861 108),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2810 u56 56),(R (R Z6454 u34 34) u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z343,Z4247,Z343,Z343⟩,⟨Z1230,Z5059,Z1230,Z1230⟩,⟨Z2146,Z5567,Z2146,Z2146⟩,⟨(R u127 Z3244 127),(R Z6935 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z539 76),Z4428,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1406,(R Z5170 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2333 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,(R Z7436 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z883,Z4603,Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z5286 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6066,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3737,Z7707,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨Z921,Z4615,Z921,Z921⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z6098 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,(R (R (R Z4035 u8 8) u56 56) u120 120),Z177,Z177⟩,⟨Z1091,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1091,Z1091⟩,⟨(R u45 Z1873 45),Z5431,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),Z6486,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4260 u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1239,Z5066,Z1239,Z1239⟩,⟨(R Z2161 u34 34),(R (R Z5577 u56 56) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6979,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z545 76),Z4443,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1411,(R (R Z5179 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2338 45),(R (R Z5721 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3528,(R (R (R Z7444 u34 34) u80 80) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R (R Z7758 u34 34) u64 64) u98 98),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R (R Z4660 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1620,(R Z5333 u20 20),Z1620,Z1620⟩,⟨(R u113 Z2603 113),Z6182,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,(R Z4817 u8 8),Z1143,Z1143⟩,⟨Z1960,(R Z5456 u103 103),Z1960,Z1960⟩,⟨Z2990,Z6570,Z2990,Z2990⟩⟩,⟨⟨(R Z404 u80 80),(R Z4308 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨(R u108 Z2218 108),Z5606,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3333,(R (R Z7131 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z618,Z4478,Z618,Z618⟩,⟨(R u76 Z1456 76),Z5210,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2393 45),(R Z5766 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3574,(R (R Z7485 u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z986,(R (R Z4715 u56 56) u120 120),Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5363 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2678 u124 124),(R Z6290 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z286,(R Z4192 u20 20),Z286,Z286⟩,⟨Z1169,(R Z4844 u8 8),Z1169,Z1169⟩,⟨Z2000,Z5492,Z2000,Z2000⟩,⟨(R u127 Z3044 127),Z6771,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z478,Z4346,Z478,Z478⟩,⟨Z1349,Z5116,Z1349,Z1349⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z5643 u56 56) u120 120),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3382,Z7335,Z3382,Z3382⟩⟩,⟨⟨(R Z721 u80 80),Z4526,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5235,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2466 108),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3645,Z7608,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R Z4770 u8 8),Z1035,Z1035⟩,⟨(R Z1817 u103 103),(R (R Z5391 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2770,Z6386,Z2770,Z2770⟩⟩,⟨⟨Z315,(R Z4224 u103 103),Z315,Z315⟩,⟨Z1198,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1198,Z1198⟩,⟨(R (R Z2081 u103 103) u120 120),Z5535,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3183,(R (R Z6843 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z510,Z4402,Z510,Z510⟩,⟨Z1382,(R (R Z5144 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z5685 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R (R Z7422 u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z787,(R Z4559 u103 103),Z787,Z787⟩,⟨(R u29 Z1508 29),Z5262,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R Z5915 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,Z7679,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R Z7737 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z926,(R Z4628 u103 103),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5305,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4122,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1107,(R Z4799 u8 8),Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R Z5435 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2934 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z383,(R Z4270 u20 20),Z383,Z383⟩,⟨(R Z1250 u120 120),(R Z5073 u20 20),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2174 108),Z5588,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3294 127),Z7011,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z550,Z4450,Z550,Z550⟩,⟨(R u60 Z1417 60),(R (R Z5188 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),(R Z5730 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3536,(R (R (R Z7449 u34 34) u80 80) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R (R (R Z7765 u34 34) u64 64) u98 98),(R u1 Z37 1)⟩,⟨Z962,Z4676,Z962,Z962⟩,⟨(R Z1629 u64 64),(R Z5342 u20 20),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2613 113),Z6238,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,(R Z4159 u103 103),Z247,Z247⟩,⟨Z1147,(R Z4827 u8 8),Z1147,Z1147⟩,⟨(R Z1973 u98 98),Z5462,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2995 u124 124),Z6606,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨(R u108 Z2225 108),Z5618,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,Z7148,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4496,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),Z5215,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),Z5777,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3589,(R (R Z7522 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3982 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,(R Z4753 u8 8),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5368 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R (R (R Z6310 u34 34) u80 80) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z4198,Z290,Z290⟩,⟨Z1178,(R Z4850 u8 8),Z1178,Z1178⟩,⟨Z2031,Z5501,Z2031,Z2031⟩,⟨(R u60 Z3061 60),(R (R Z6792 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4356 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1355,(R (R Z5123 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R Z5655 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3417,(R (R Z7356 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z731,Z4530,Z731,Z731⟩,⟨(R u93 Z1493 93),Z5240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2478 108),(R Z5826 u103 103),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3672,Z7638,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,(R Z4775 u8 8),Z1039,Z1039⟩,⟨Z1828,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2781 u120 120),Z6414,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4234,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R Z4887 u8 8),Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z5549,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3205 u125 125),(R (R (R Z6847 u34 34) u64 64) u98 98),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z528,(R (R Z4406 u56 56) u120 120),Z528,Z528⟩,⟨Z1390,Z5158,Z1390,Z1390⟩,⟨(R u109 Z2324 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7429 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4583,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5275,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R Z5990 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3716,(R (R Z7688 u34 34) u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R Z7742 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z930,(R (R (R Z4635 u56 56) u103 103) u120 120),Z930,Z930⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5318 u20 20),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2578 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z185 76),Z4132,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1117,(R Z4803 u8 8),Z1117,Z1117⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨(R u60 Z2947 60),(R (R Z6550 u34 34) u98 98),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z391,(R Z4286 u20 20),Z391,Z391⟩,⟨Z1254,(R Z5078 u20 20),Z1254,Z1254⟩,⟨Z2189,(R (R Z5594 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3317,(R Z7070 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4454 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1441,(R Z5198 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2362 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3550,(R (R Z7460 u64 64) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7774,(R u1 Z43 1)⟩,⟨Z970,Z4687,Z970,Z970⟩,⟨Z1645,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2617 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4167,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1153,(R Z4831 u8 8),Z1153,Z1153⟩,⟨Z1981,Z5475,Z1981,Z1981⟩,⟨(R u60 Z3003 60),(R Z6670 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4323,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨(R u108 Z2270 108),(R Z5626 u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3357,(R (R Z7248 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z682,(R (R Z4500 u56 56) u120 120),Z682,Z682⟩,⟨(R u29 Z1475 29),Z5223,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2435,Z2435⟩,⟨Z3614,(R Z7560 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3989 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1024,(R Z4757 u8 8),Z1024,Z1024⟩,⟨Z1787,(R (R Z5374 u20 20) u103 103),Z1787,Z1787⟩,⟨(R u113 Z2720 113),(R Z6334 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨Z1186,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1186,Z1186⟩,⟨(R (R Z2054 u8 8) u56 56),Z5525,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6810,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z497 76),Z4370,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1359,Z5131,Z1359,Z1359⟩,⟨(R u45 Z2304 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3451,(R Z7399 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z750,(R (R Z4538 u56 56) u120 120),Z750,Z750⟩,⟨Z1500,(R Z5250 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,(R (R Z7646 u34 34) u98 98),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4019 u8 8) u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1852 108),(R Z5406 u20 20),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2785,Z6442,Z2785,Z2785⟩⟩,⟨⟨Z332,(R (R Z4239 u56 56) u120 120),Z332,Z332⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z4899 u8 8) u56 56) u120 120),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R Z5561 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3209 u125 125),Z6860,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z535 u12 12),Z4422,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1401,(R Z5165 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2330 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,(R (R Z7433 u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z6046,Z2522,Z2522⟩,⟨Z3722,(R (R (R Z7696 u34 34) u64 64) u98 98),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R (R Z7746 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5325 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6154,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4140,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1131,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1131,Z1131⟩,⟨Z1948,Z5448,Z1948,Z1948⟩,⟨Z2965,(R (R Z6562 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),Z5601,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4463,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1447 76),(R Z5203 u20 20),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2382,(R (R Z5757 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3568,(R Z7465 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7811 u64 64),(R u65 Z66 65)⟩,⟨Z980,(R (R Z4696 u56 56) u120 120),Z980,Z980⟩,⟨(R Z1656 u80 80),(R Z5356 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2670,Z6270,Z2670,Z2670⟩⟩,⟨⟨Z281,(R (R Z4175 u56 56) u120 120),Z281,Z281⟩,⟨Z1160,(R Z4838 u8 8),Z1160,Z1160⟩,⟨Z1987,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1987,Z1987⟩,⟨(R u127 Z3037 127),(R (R Z6754 u34 34) u98 98),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z465,Z4328,Z465,Z465⟩,⟨Z1342,Z5108,Z1342,Z1342⟩,⟨(R u108 Z2279 108),(R (R Z5634 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z696,Z4519,Z696,Z696⟩,⟨(R u29 Z1483 29),Z5228,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z5803 u56 56) u120 120),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3618,(R (R Z7588 u34 34) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3996 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R Z4763 u8 8),Z1030,Z1030⟩,⟨(R Z1812 u103 103),(R Z5380 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2754,(R (R Z6362 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z298,Z4219,Z298,Z298⟩,⟨Z1194,(R Z4869 u8 8),Z1194,Z1194⟩,⟨(R (R Z2077 u103 103) u120 120),Z5530,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3179 u64 64),Z6836,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4386,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1370,Z5139,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7411 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z774 u80 80),Z4547,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),Z5256,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,Z7663,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4031 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1077 93),(R (R Z4787 u8 8) u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1862 108),Z5420,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2828 127),Z6458,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z347,Z4248,Z347,Z347⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5568 u56 56) u120 120),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3245 127),(R (R (R Z6936 u34 34) u80 80) u98 98),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z541 76),Z4435,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1407,Z5172,Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z5715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3503,(R Z7439 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z905 u20 20),Z4604,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1536 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),Z6078,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3738,Z7708,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R (R Z7733 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z922,Z4616,Z922,Z922⟩,⟨(R u29 Z1556 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z6106,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1095,(R (R Z4794 u8 8) u20 20),Z1095,Z1095⟩,⟨(R u45 Z1885 45),Z5432,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2927 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4262 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1241,Z5068,Z1241,Z1241⟩,⟨(R (R Z2162 u34 34) u44 44),Z5579,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6987,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z546 76),Z4444,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1412,Z5181,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z5723,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3530,(R (R (R Z7445 u34 34) u80 80) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7760 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),Z4666,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1623,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1623,Z1623⟩,⟨(R u113 Z2604 113),(R (R Z6194 u34 34) u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R (R Z4818 u8 8) u103 103),Z1144,Z1144⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨Z2991,Z6578,Z2991,Z2991⟩⟩,⟨⟨(R Z405 u80 80),Z4314,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,Z5093,Z1309,Z1309⟩,⟨(R u108 Z2220 108),Z5610,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3335,(R (R Z7134 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4479,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1461 u124 124),Z5211,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,(R (R Z7487 u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,(R (R Z4716 u56 56) u120 120),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5364 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6294 u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z287,Z4194,Z287,Z287⟩,⟨Z1172,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1172,Z1172⟩,⟨Z2001,(R (R Z5495 u56 56) u120 120),Z2001,Z2001⟩,⟨(R Z3049 u124 124),(R Z6782 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4351,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1351,(R Z5119 u103 103),Z1351,Z1351⟩,⟨(R u45 Z2297 45),(R (R Z5648 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,Z7345,Z3385,Z3385⟩⟩,⟨⟨Z722,Z4527,Z722,Z722⟩,⟨(R u93 Z1489 93),Z5236,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2467 108),(R Z5821 u103 103),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3649,Z7609,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4003 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,(R Z4771 u8 8),Z1036,Z1036⟩,⟨Z1818,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z1818,Z1818⟩,⟨Z2777,Z6402,Z2777,Z2777⟩⟩,⟨⟨Z317,Z4227,Z317,Z317⟩,⟨Z1199,(R (R Z4881 u8 8) u103 103),Z1199,Z1199⟩,⟨(R Z2082 u120 120),(R (R Z5538 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3195,(R (R Z6844 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z512,Z4403,Z512,Z512⟩,⟨Z1383,Z5146,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z5687,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7423 u80 80),Z3464,Z3464⟩⟩,⟨⟨Z793,(R Z4560 u103 103),Z793,Z793⟩,⟨(R u29 Z1509 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z5939,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3712,(R Z7681 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7738 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z927,(R Z4630 u103 103),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z6122,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z182 76),Z4124,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1108,(R Z4800 u8 8),Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z5436,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2939 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z385,(R Z4272 u20 20),Z385,Z385⟩,⟨(R Z1251 u120 120),(R Z5074 u20 20),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2175 108),(R Z5590 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3300 127),(R Z7015 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z555,Z4451,Z555,Z555⟩,⟨(R u60 Z1420 60),(R Z5193 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2359 109),Z5732,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3545,(R (R (R Z7450 u34 34) u80 80) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R (R Z7767 u34 34) u64 64) u98 98),(R u1 Z38 1)⟩,⟨Z967,(R (R Z4677 u56 56) u120 120),Z967,Z967⟩,⟨(R Z1630 u64 64),(R Z5343 u20 20),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2614 113),Z6242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,(R Z4160 u103 103),Z255,Z255⟩,⟨Z1148,(R Z4828 u8 8),Z1148,Z1148⟩,⟨Z1974,(R (R Z5469 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2996 u124 124),Z6614,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4319,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5097,Z1322,Z1322⟩,⟨Z2235,Z5619,Z2235,Z2235⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4497 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5216,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z5779 u56 56) u120 120),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3591,(R (R Z7523 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3983 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,(R Z4754 u8 8),Z1019,Z1019⟩,⟨Z1765,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R (R (R Z6311 u34 34) u80 80) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z4200,Z291,Z291⟩,⟨Z1180,(R (R Z4851 u8 8) u103 103),Z1180,Z1180⟩,⟨Z2032,(R (R Z5504 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u60 Z3067 60),(R (R Z6796 u34 34) u98 98),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z491,Z4361,Z491,Z491⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z5658,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3422,Z7362,Z3422,Z3422⟩⟩,⟨⟨Z746,Z4534,Z746,Z746⟩,⟨(R u93 Z1494 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3674,(R Z7642 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z139,(R Z4015 u8 8),Z139,Z139⟩,⟨Z1040,(R (R Z4776 u8 8) u103 103),Z1040,Z1040⟩,⟨Z1837,(R Z5401 u20 20),Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z6418,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z328,Z4235,Z328,Z328⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4890 u8 8) u56 56) u120 120),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3206 u125 125),Z6848,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z529,(R (R Z4407 u56 56) u120 120),Z529,Z529⟩,⟨Z1393,Z5159,Z1393,Z1393⟩,⟨(R u109 Z2326 109),Z5696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,(R Z7430 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5277 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6030,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3718,(R (R Z7689 u34 34) u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7743 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z931,(R (R (R Z4636 u56 56) u103 103) u120 120),Z931,Z931⟩,⟨(R u93 Z1590 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z6134,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z4134,Z186,Z186⟩,⟨Z1119,(R Z4804 u8 8),Z1119,Z1119⟩,⟨(R Z1945 u34 34),Z5443,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u60 Z2958 60),(R (R Z6554 u34 34) u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z392,(R Z4290 u20 20),Z392,Z392⟩,⟨(R u29 Z1255 29),(R Z5079 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2204,Z5596,Z2204,Z2204⟩,⟨Z3319,(R (R (R Z7072 u34 34) u80 80) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4455 u56 56) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1442 76),(R Z5199 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2363 109),Z5741,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3563,(R Z7462 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7785,(R u65 Z62 65)⟩,⟨Z971,Z4688,Z971,Z971⟩,⟨(R Z1653 u80 80),(R Z5350 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,(R (R Z6255 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z275,Z4170,Z275,Z275⟩,⟨Z1154,(R Z4833 u8 8),Z1154,Z1154⟩,⟨Z1982,(R (R Z5477 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u60 Z3008 60),Z6678,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4324,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3359,(R (R Z7249 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4506,Z693,Z693⟩,⟨(R u29 Z1476 29),Z5224,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2450,Z5796,Z2450,Z2450⟩,⟨Z3615,(R Z7565 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3990 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R Z4758 u8 8),Z1025,Z1025⟩,⟨Z1788,(R Z5375 u20 20),Z1788,Z1788⟩,⟨(R Z2731 u125 125),(R (R Z6346 u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z295,Z4210,Z295,Z295⟩,⟨Z1187,(R Z4857 u8 8),Z1187,Z1187⟩,⟨Z2069,Z5526,Z2069,Z2069⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6819 u34 34) u98 98),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4372,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R Z5672 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3452,(R Z7406 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4539 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5251,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R (R Z7649 u34 34) u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4020 u8 8) u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1057 29),(R Z4782 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1853 108),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2786 u120 120),(R Z6446 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4240 u56 56) u120 120),Z334,Z334⟩,⟨Z1228,(R Z5057 u20 20),Z1228,Z1228⟩,⟨Z2133,(R (R (R Z5562 u56 56) u103 103) u120 120),Z2133,Z2133⟩,⟨(R u127 Z3242 127),Z6875,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4426,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1402,(R Z5166 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2331 45),Z5710,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R (R (R Z7434 u34 34) u80 80) u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5283,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6050,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3733,Z7697,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R (R (R Z7747 u34 34) u64 64) u98 98),(R u65 Z29 65)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5330 u20 20),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2590 49),Z6162,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,Z4144,Z218,Z218⟩,⟨Z1137,(R Z4811 u8 8),Z1137,Z1137⟩,⟨(R Z1949 u34 34),(R (R Z5450 u56 56) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2978,(R (R (R Z6565 u34 34) u64 64) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4300 u20 20) u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1292 93),(R Z5086 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z5602,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z7110,Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4464,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1450,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1450,Z1450⟩,⟨(R u45 Z2383 45),(R Z5761 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3569,(R (R Z7467 u64 64) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,Z7813,(R u65 Z67 65)⟩,⟨Z983,Z4702,Z983,Z983⟩,⟨(R Z1657 u80 80),(R Z5358 u20 20),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6278,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z282,(R (R Z4176 u56 56) u120 120),Z282,Z282⟩,⟨Z1161,(R Z4840 u8 8),Z1161,Z1161⟩,⟨Z1996,(R Z5486 u103 103),Z1996,Z1996⟩,⟨(R u127 Z3038 127),Z6766,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z466,Z4330,Z466,Z466⟩,⟨Z1343,Z5109,Z1343,Z1343⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5638,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3373,(R Z7304 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z718 u80 80),Z4520,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u64 64),Z5805,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3619,(R (R Z7589 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3998 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1813 u103 103),(R Z5383 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2757 u56 56),Z6366,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z299,Z4220,Z299,Z299⟩,⟨Z1195,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1195,Z1195⟩,⟨(R Z2078 u103 103),Z5532,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z3180 u64 64),(R (R Z6839 u34 34) u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z502,(R Z4390 u103 103),Z502,Z502⟩,⟨Z1374,(R Z5140 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2314 109),Z5678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R Z7415 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z5855,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3696,Z7664,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z173,(R Z4032 u8 8),Z173,Z173⟩,⟨(R u93 Z1082 93),(R (R Z4788 u8 8) u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1864 108),(R Z5423 u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2831 127),Z6462,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4254 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1233,Z5062,Z1233,Z1233⟩,⟨(R (R Z2158 u34 34) u44 44),Z5570,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3246 127),(R Z6941 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z542 76),Z4436,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1408,(R (R Z5174 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R Z5717 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3505,(R Z7440 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4606 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1552,(R Z5290 u103 103),Z1552,Z1552⟩,⟨(R u49 Z2529 49),Z6082,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3739,Z7709,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R (R Z7735 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z923,(R Z4624 u103 103),Z923,Z923⟩,⟨(R u29 Z1564 29),Z5301,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z6110 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,(R Z4042 u8 8),Z179,Z179⟩,⟨Z1096,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),Z1096,Z1096⟩,⟨(R u45 Z1886 45),Z5433,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2928 113),Z6498,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4265 u20 20),Z380,Z380⟩,⟨Z1244,(R (R Z5069 u56 56) u120 120),Z1244,Z1244⟩,⟨(R u108 Z2165 108),(R (R Z5582 u56 56) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z6998 u34 34) u98 98),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4446,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1413,(R (R Z5183 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R Z5726 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,(R (R (R Z7447 u34 34) u80 80) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3855,(R (R Z7761 u34 34) u98 98),Z35⟩,⟨(R Z959 u20 20),Z4667,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,(R Z5340 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2605 113),Z6198,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1145,Z1145⟩,⟨(R Z1971 u98 98),Z5458,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2993 u124 124),Z6586,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R Z5094 u103 103),Z1311,Z1311⟩,⟨(R u108 Z2223 108),(R (R Z5613 u56 56) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,(R (R (R Z7136 u34 34) u64 64) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4487,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5213,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),Z5772,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3578,Z7509,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,(R Z4751 u8 8),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5366 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6298 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z288,Z4195,Z288,Z288⟩,⟨Z1175,(R Z4847 u8 8),Z1175,Z1175⟩,⟨Z2002,Z5497,Z2002,Z2002⟩,⟨(R u60 Z3054 60),(R (R (R Z6783 u34 34) u80 80) u98 98),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4354 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1353,Z5120,Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3390,(R (R Z7353 u34 34) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨(R u93 Z1490 93),Z5238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2472 108),(R Z5823 u103 103),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3651,Z7610,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,(R Z4773 u8 8),Z1037,Z1037⟩,⟨Z1824,(R (R Z5395 u20 20) u103 103),Z1824,Z1824⟩,⟨Z2778,Z6406,Z2778,Z2778⟩⟩,⟨⟨Z320,Z4228,Z320,Z320⟩,⟨Z1200,(R Z4884 u8 8),Z1200,Z1200⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨Z3198,(R (R Z6845 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z524,Z4404,Z524,Z524⟩,⟨Z1384,(R (R Z5153 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u109 Z2321 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R (R (R Z7424 u34 34) u80 80) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4567,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u29 Z1510 29),Z5266,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3713,Z7685,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7739 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z928,(R Z4631 u103 103),Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z5313 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z6126,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,(R Z4126 u20 20),Z183,Z183⟩,⟨Z1111,(R Z4801 u8 8),Z1111,Z1111⟩,⟨Z1924,Z5437,Z1924,Z1924⟩,⟨(R Z2942 u125 125),(R (R Z6538 u34 34) u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z386,(R Z4278 u20 20),Z386,Z386⟩,⟨(R Z1252 u120 120),(R Z5076 u20 20),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2178 108),Z5591,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3306,Z7060,Z3306,Z3306⟩⟩,⟨⟨Z557,Z4452,Z557,Z557⟩,⟨(R u60 Z1426 60),(R Z5196 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2360 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3546,(R (R (R Z7451 u34 34) u80 80) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7772,(R u1 Z40 1)⟩,⟨Z968,(R (R Z4678 u56 56) u120 120),Z968,Z968⟩,⟨(R Z1631 u64 64),(R Z5345 u20 20),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2615 113),Z6246,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z264,Z4163,Z264,Z264⟩,⟨Z1149,(R Z4829 u8 8),Z1149,Z1149⟩,⟨(R Z1975 u98 98),Z5471,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2998 u124 124),Z6658,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R (R Z5098 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2241,(R (R Z5621 u56 56) u120 120),Z2241,Z2241⟩,⟨Z3353,Z7164,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4498 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,(R (R (R Z7530 u34 34) u64 64) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3984 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,(R Z4755 u8 8),Z1021,Z1021⟩,⟨Z1770,(R Z5371 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2714 113),(R Z6314 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z4202,Z292,Z292⟩,⟨Z1181,(R Z4852 u8 8),Z1181,Z1181⟩,⟨Z2035,(R (R Z5517 u56 56) u120 120),Z2035,Z2035⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6808 u34 34) u98 98),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z492,Z4363,Z492,Z492⟩,⟨Z1357,Z5129,Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R (R Z5659 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3424,Z7375,Z3424,Z3424⟩⟩,⟨⟨Z747,Z4535,Z747,Z747⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R Z5830 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3675,(R (R Z7643 u34 34) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u8 8),Z141,Z141⟩,⟨Z1041,(R Z4777 u8 8),Z1041,Z1041⟩,⟨(R u108 Z1849 108),(R Z5403 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2783 u120 120),Z6426,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z329,Z4236,Z329,Z329⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4894 u8 8) u56 56) u120 120),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3207 u125 125),Z6854,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z530,(R (R Z4408 u56 56) u120 120),Z530,Z530⟩,⟨Z1394,(R (R Z5161 u56 56) u120 120),Z1394,Z1394⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5698 u56 56) u120 120),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3491,(R Z7431 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4595,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z5278,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6034,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R (R Z7691 u34 34) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R (R Z7744 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z932,(R Z4643 u103 103),Z932,Z932⟩,⟨(R u93 Z1591 93),(R Z5321 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z6138,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4136,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1120,(R (R Z4805 u8 8) u103 103),Z1120,Z1120⟩,⟨(R Z1946 u34 34),(R Z5446 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u60 Z2959 60),(R (R Z6558 u34 34) u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z395,(R Z4294 u20 20),Z395,Z395⟩,⟨(R u93 Z1281 93),(R Z5082 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5598,Z2209,Z2209⟩,⟨Z3320,(R Z7077 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4456 u56 56) u120 120),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1444,(R (R Z5200 u20 20) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2364 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3564,(R Z7463 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7805,(R u65 Z63 65)⟩,⟨Z972,(R (R Z4694 u56 56) u120 120),Z972,Z972⟩,⟨Z1654,(R Z5352 u20 20),Z1654,Z1654⟩,⟨Z2628,Z6258,Z2628,Z2628⟩⟩,⟨⟨Z276,Z4172,Z276,Z276⟩,⟨Z1155,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1155,Z1155⟩,⟨Z1983,Z5479,Z1983,Z1983⟩,⟨(R u60 Z3009 60),Z6694,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨Z1332,Z5106,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5630 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3368,(R (R Z7251 u34 34) u98 98),Z3368,Z3368⟩⟩,⟨⟨Z694,Z4507,Z694,Z694⟩,⟨(R u29 Z1477 29),Z5226,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5798 u56 56) u120 120),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3616,Z7570,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3991 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1028,(R (R Z4760 u8 8) u103 103),Z1028,Z1028⟩,⟨Z1789,(R Z5377 u20 20),Z1789,Z1789⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨Z296,Z4211,Z296,Z296⟩,⟨Z1190,(R (R Z4860 u8 8) u103 103),Z1190,Z1190⟩,⟨Z2071,Z5527,Z2071,Z2071⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6829 u34 34) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4374,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1368,(R (R Z5134 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2307 45),Z5673,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3454,(R Z7408 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4540 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z5253,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,(R (R (R Z7651 u34 34) u64 64) u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4023 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5410 u20 20),Z1854,Z1854⟩,⟨Z2787,Z6450,Z2787,Z2787⟩⟩,⟨⟨Z340,Z4246,Z340,Z340⟩,⟨Z1229,Z5058,Z1229,Z1229⟩,⟨Z2136,Z5566,Z2136,Z2136⟩,⟨(R u127 Z3243 127),(R Z6900 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z537 u12 12),Z4427,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1404,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1404,Z1404⟩,⟨(R u45 Z2332 45),Z5711,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3500,(R Z7435 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5285 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R (R Z6062 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3735,Z7702,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7754 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z953,(R (R Z4658 u56 56) u120 120),Z953,Z953⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5331 u20 20),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2591 49),(R Z6166 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z4815 u8 8),Z1140,Z1140⟩,⟨(R Z1950 u34 34),Z5452,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2979,(R (R (R Z6566 u34 34) u64 64) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z402,(R Z4306 u20 20),Z402,Z402⟩,⟨(R u93 Z1293 93),Z5089,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2213 u44 44),Z5603,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4469,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1451 76),(R Z5206 u20 20),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2384 45),(R Z5762 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3570,(R Z7480 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,Z7834,(R u65 Z69 65)⟩,⟨Z984,Z4703,Z984,Z984⟩,⟨(R Z1658 u80 80),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6282,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z284,Z4184,Z284,Z284⟩,⟨Z1165,(R (R Z4841 u8 8) u103 103),Z1165,Z1165⟩,⟨Z1998,Z5488,Z1998,Z1998⟩,⟨(R u127 Z3042 127),(R (R Z6769 u34 34) u98 98),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z476,Z4343,Z476,Z476⟩,⟨Z1347,(R (R Z5111 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5639 u56 56) u120 120),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3375,(R (R Z7306 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u80 80),(R Z4521 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z5807 u56 56) u120 120),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3620,(R (R Z7594 u34 34) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3999 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,(R Z4766 u8 8),Z1033,Z1033⟩,⟨(R Z1814 u103 103),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨Z300,(R Z4222 u103 103),Z300,Z300⟩,⟨Z1196,(R Z4874 u8 8),Z1196,Z1196⟩,⟨(R (R Z2079 u103 103) u120 120),Z5533,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3181 u64 64),(R (R Z6840 u34 34) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z503,(R Z4392 u103 103),Z503,Z503⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z5680 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7418 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z780,Z4556,Z780,Z780⟩,⟨(R u29 Z1506 29),(R Z5260 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,Z7665,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z4033 u8 8) u56 56) u120 120),Z174,Z174⟩,⟨(R u93 Z1083 93),(R (R Z4789 u8 8) u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u98 98),Z5426,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6470,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4256 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1235,Z5064,Z1235,Z1235⟩,⟨(R Z2159 u44 44),Z5572,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6943 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4439 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z5718,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,(R Z7441 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4607 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,(R (R Z5294 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3741,Z7710,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34309 ok34309)
