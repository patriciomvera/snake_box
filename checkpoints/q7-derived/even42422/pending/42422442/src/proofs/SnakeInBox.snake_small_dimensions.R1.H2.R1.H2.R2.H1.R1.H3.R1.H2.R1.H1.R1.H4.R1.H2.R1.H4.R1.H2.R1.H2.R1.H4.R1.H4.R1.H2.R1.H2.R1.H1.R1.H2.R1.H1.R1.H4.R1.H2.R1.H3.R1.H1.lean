import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s23434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 1062934734143586324) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852041) (lf 9076689888258703278118) (lf 48933703852041) (lf 48933703852041)) (lf 15906726091)) (node (node (lf 900803497552822404) (lf 112161863598126) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433773) (lf 1062963871671484496) (lf 1433773) (lf 1433773)) (node (lf 131956429430984) (lf 1062958370959065158) (lf 131956429430984) (lf 131956429430984)) (lf 8389566517)) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 1153029265873731592) (lf 3825655861) (lf 3825655861)) (lf 5973385241) (lf 210014640521278)) (node (node (lf 101715094462601) (lf 7822284277342989189172) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 9076861011850404134926) (lf 4228309039) (lf 4228309039)) (lf 140752589668572) (lf 3391803))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 1130531060825522212) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747592) (lf 8707800052675719594040) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104127590573)) (node (node (lf 95118293049477) (lf 112162400469046) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 1071986464089030764) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 8781695128555888640080) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023543)) (node (node (lf 30238650327059) (lf 94568603549726) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 1062924286098604040) (lf 499763) (lf 499763)) (lf 1827027) (lf 3449251)) (node (node (lf 1946329101) (lf 7822338327135587500096) (lf 1946329101) (lf 1946329101)) (node (lf 17248559293) (lf 7674584207470803320854) (lf 17248559293) (lf 17248559293)) (lf 7047258181) (lf 3293511))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (node (lf 11068316684945203691532) (lf 138001058037816) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 891820484265033796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 131957436235950)) (node (node (lf 95667109314694) (lf 116561923440716) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859460757) (lf 6789068426640514777096) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 1108019656671527000) (lf 65426915254343) (lf 65426915254343)) (lf 7986913337)) (node (node (lf 118209782145171) (lf 8855355976573503766558) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 882782498684698636) (lf 1466523) (lf 1466523)) (lf 8389369941) (lf 3522835)) (node (node (lf 855771350710796430) (lf 131955623329876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878649892996) (lf 1107967979624792086) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547813) (lf 3359067))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1130534361507938372) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1107993268392230980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248952557)) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 747672310840082440) (lf 135802102669463) (lf 135802102669463)) (lf 1108007568553951382) (lf 2072701)) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 8389107741) (lf 7674584203072756809742) (lf 8389107741) (lf 8389107741)) (lf 6510338135) (lf 3309863)) (node (node (lf 1297089471254331416) (lf 1062934733338279944) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 48933166964805) (lf 8707800041680603316260) (lf 48933166964805) (lf 48933166964805)) (lf 16040911047) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1368229) (lf 1130531059885998102) (lf 1368229) (lf 1368229)) (node (lf 128106595147973) (lf 1107976775717814310) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610)) (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 138004547862616) (lf 1974447) (lf 1974447)) (node (lf 14295916691) (lf 8707908146763358076998) (lf 14295916691) (lf 14295916691)) (lf 139104664576213)) (node (node (lf 6641530511650192507012) (lf 6641602571436743295004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 8707754990291166740488) (lf 3825639449) (lf 3825639449)) (lf 761939) (lf 141304224686273)) (node (node (lf 101165338640532) (lf 8265042163909842763828) (lf 101165338640532) (lf 101165338640532)) (node (lf 516143) (lf 828743701202665492) (lf 516143) (lf 516143)) (lf 843877) (lf 3375425))) (node (node (node (lf 4630683653) (lf 1245208) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 140754334023716) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 1098979471933505592) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356)) (node (node (lf 918820095354028164) (lf 131953610063926) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 1108015261108060268) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 1153051260938453072) (lf 134704470319253) (lf 134704470319253)) (lf 7986667575)) (node (node (lf 84023517546408279848181766) (lf 9297933719155262193694) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516139) (lf 140746615881736) (lf 516139) (lf 516139)) (lf 1728715) (lf 3383707)) (node (node (lf 103914386137229) (lf 138551351017536) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 8781478923887937257494) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605) (lf 3440973))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 1130534360702631992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 9002902928456405270596) (lf 114912724082829) (lf 114912724082829)) (lf 1657386792662171752)) (node (node (lf 1204243) (lf 1736788) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 7305586267904576503816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 9003074085033454960744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852597337)) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 8560226075896518934540) (lf 2056347) (lf 2056347)) (lf 8389369885) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 9298167936022699835476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1468229558448218118) (lf 1153051257046138902) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7047274567) (lf 3318163))) (node (node (node (lf 40133852209159) (lf 100067101294636) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594852390) (lf 138001997561926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 9076843027138708570180) (lf 53331750395977) (lf 53331750395977)) (lf 16175145169)) (node (node (lf 86321931657363) (lf 7084324427007554584600) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 7305739390291907379208) (lf 105015642742935) (lf 105015642742935)) (lf 53332287348821) (lf 1711436585126035516)) (node (node (lf 48932092846103) (lf 9297978763947629002798) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980123837) (lf 882783598196326414) (lf 16980123837) (lf 16980123837)) (lf 6376054815) (lf 3457325)) (node (node (lf 1315106069726666756) (lf 140754333794312) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729796874311) (lf 1153035864822644772) (lf 57729796874311) (lf 57729796874311)) (lf 15503777959) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 1130494776941264932) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147913) (lf 7674728341350577111096) (lf 128106595147913) (lf 128106595147913)) (lf 62129722466349)) (node (node (lf 7453250302387237781643) (lf 112162266251316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817453) (lf 17180590107) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 9076861042636729712710) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 936823495189987336) (lf 12953526455) (lf 12953526455)) (lf 778267) (lf 141304157569216)) (node (node (lf 1269787) (lf 8265096207105371308084) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 8560172037099036901396) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3547567))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 137999850078246) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9076843020541638803512) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638464533) (lf 140753863868443) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1099005860212703320) (lf 134704470204565) (lf 134704470204565)) (lf 135805928259798)) (node (node (lf 87421443301511) (lf 7084369466302363254814) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 8781713103371979554824) (lf 1548467) (lf 1548467)) (lf 1663131) (lf 3260681)) (node (node (lf 990895282651873428) (lf 9298113881832055013440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940565911115702276) (lf 8560181045397803286550) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15906709733) (lf 3375445))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (node (lf 12684992677) (lf 1130512371275055172) (lf 12684992677) (lf 12684992677)) (node (lf 121510062301381) (lf 8707800059272789360708) (lf 121510062301381) (lf 121510062301381)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 9076473698983914684424) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116164807) (lf 1153055660595642472) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862825560)) (node (node (lf 7896026202252887867526) (lf 8855446048566051340318) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 1044912086343942156) (lf 4362575917) (lf 4362575917)) (lf 15101304989) (lf 3178789)) (node (node (lf 4362330137) (lf 882790748243132424) (lf 4362330137) (lf 4362330137)) (node (lf 127008023044231) (lf 7305793448880598712356) (lf 127008023044231) (lf 127008023044231)) (lf 7986798663) (lf 3490145))) (node (node (node (lf 9740205143286557491204) (lf 1409068) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 1130534361642156102) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884082760) (lf 1153051260133146692) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16443662547)) (node (node (lf 117108525670547) (lf 7527136356769936703512) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 7305793433487435923464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510288983) (lf 141304224719037)) (node (node (lf 31337759285257) (lf 8265042160611307880494) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 8560181040999756775438) (lf 12684992669) (lf 12684992669)) (lf 14967038111) (lf 3457327)) (node (node (lf 15369412773) (lf 1062934733606715404) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 8781713118765142343716) (lf 57729259986953) (lf 57729259986953)) (lf 13282160193960349040712) (lf 3424633)))) (node (node (node (node (lf 872488965) (lf 86871619387416) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 1130512369127571492) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035209) (lf 891813887195267128) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639725)) (node (node (lf 9887797112474035109892) (lf 131953475846196) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 1130534363923857512) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1071971067906162768) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 30238247673875) (lf 131951865233436) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288703129) (lf 9002947931467330224136) (lf 106115288703129) (lf 106115288703129)) (lf 1810643) (lf 3162371)) (node (node (lf 1302683) (lf 7822284278442500816950) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 1098959680724205588) (lf 864796144030826654) (lf 864796144030826654)) (lf 133056612319460) (lf 3342661))) (node (node (node (lf 13221601413) (lf 95667980976156) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1130538757541249062) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9076897063737167347768) (lf 59928820162629) (lf 59928820162629)) (lf 131957436268774)) (node (node (lf 96217938911371) (lf 112163608428616) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 9002641686692668473352) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 1099008059235991640) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135805122822326)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 9076870015751124008968) (lf 1564851) (lf 1564851)) (lf 6510321741) (lf 3260685)) (node (node (lf 2080563215) (lf 131954818023496) (lf 2080563215) (lf 2080563215)) (node (lf 125908377247941) (lf 1044917583902081046) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413) (lf 3359063))) (node (node (node (lf 13355786375) (lf 112160789856286) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 1044942876092203076) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 1044942872669519940) (lf 130306960629957) (lf 130306960629957)) (lf 16175194321)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9076536749378697986056) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 9076897092324469669996) (lf 122609976533143) (lf 122609976533143)) (lf 1693417238545760312)) (node (node (lf 1677910037) (lf 105564659515436) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 9003056020057410568204) (lf 4094074909) (lf 4094074909)) (lf 16980353229) (lf 3162407)) (node (node (lf 6509797401) (lf 85221278679048) (lf 6509797401) (lf 6509797401)) (node (lf 1035945575462789254) (lf 891802892078989348) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577798375) (lf 3178857))) (node (node (node (lf 110511187370119) (lf 138550008840236) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 114359611883600) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 8781587036667273412678) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056519836713138)) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 8707745983091911983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287332425) (lf 9445872513899808129212)) (node (node (lf 5973155865) (lf 9298113871936450363438) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 9002947934765865107470) (lf 4362592311) (lf 4362592311)) (lf 141302345490641) (lf 3408183)) (node (node (lf 1324114368627269638) (lf 1062934733740933134) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745221) (lf 7305793449980110340134) (lf 57730333745221) (lf 57730333745221)) (lf 16175145161) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1130494776001740822) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 936839987864404006) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 1006739467) (lf 1425454) (lf 1006739467) (lf 1006739467)) (node (lf 12953444525) (lf 127553751547992) (lf 12953444525) (lf 12953444525)) (node (lf 5839167571) (lf 1071965570348023878) (lf 5839167571) (lf 5839167571)) (lf 7852564533)) (node (node (lf 117108525670533) (lf 138548666662936) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 7674737322161552801800) (lf 4362543159) (lf 4362543159)) (lf 6510288921) (lf 210014103650366)) (node (node (lf 101715094446217) (lf 8265006135112823734324) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 1153051256509267982) (lf 4228309023) (lf 4228309023)) (lf 1153045214564942032) (lf 3506491))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1062939682415673380) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249731208) (lf 1044936275599753272) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 1490998) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1130534364192292972) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 9003056057440805912656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974963)) (node (node (lf 47832447049751) (lf 7822194193255813709854) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 1071931485487562760) (lf 499755) (lf 499755)) (lf 1827019) (lf 3482023)) (node (node (lf 4093878285) (lf 116561118134336) (lf 4093878285) (lf 4093878285)) (node (lf 17248559289) (lf 7305658333195195957270) (lf 17248559289) (lf 17248559289)) (lf 7047258149) (lf 3342663))) (node (node (node (lf 1006706695) (lf 112160655638556) (lf 1006706695) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 1130531062167699512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 8560181070686570725444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385)) (node (node (lf 95668115988618) (lf 123158993305676) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 666607517547266056) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 140753863868504) (lf 48934106488855) (lf 48934106488855)) (lf 7986815065)) (node (node (lf 100615985488007) (lf 9298077834343338311710) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 8560172032700990390284) (lf 2056371) (lf 2056371)) (lf 6241820701) (lf 3195157)) (node (node (lf 999886538786652302) (lf 131956428636256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026937276696404100) (lf 8707908120375079010326) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15369543845) (lf 3391835))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 1130537660042870852) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 140750642413636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177937)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 8707610875103090622472) (lf 100617327796375) (lf 100617327796375)) (lf 1108003719927611542) (lf 1711436585663037532)) (node (node (lf 5972893719) (lf 8855446056262632734764) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 7674674275065304383502) (lf 12953559221) (lf 12953559221)) (lf 794719) (lf 3326247)) (node (node (lf 1297089473536049176) (lf 1130533257969762312) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 57729259987013) (lf 8781587017975575740452) (lf 57729259987013) (lf 57729259987013)) (lf 16040911015) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 1062934734277804054) (lf 1515687) (lf 1515687)) (node (lf 110514274869385) (lf 8707908129171172032550) (lf 110514274869385) (lf 110514274869385)) (lf 1941613)) (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (node (lf 16174817455) (lf 138004682096728) (lf 16174817455) (lf 16174817455)) (node (lf 16309215443) (lf 8781695123058330501190) (lf 16309215443) (lf 16309215443)) (lf 139104664576181)) (node (node (lf 7822122132367603810436) (lf 9297933718055750565916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 8781541966586139164680) (lf 4362543129) (lf 4362543129)) (lf 761883) (lf 141304224555201)) (node (node (lf 828746454143238280) (lf 116560312827956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516127) (lf 8707691946493453205524) (lf 516127) (lf 516127)) (lf 1594336947366314084) (lf 3408193))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1130504672680280102) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1107986671322464312) (lf 13758980235) (lf 13758980235)) (lf 9298240007368015970476)) (node (node (lf 918828891447050372) (lf 138550679928886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 1130538762238869612) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1153056758496673872) (lf 134705007206597) (lf 134705007206597)) (lf 7986667575)) (node (node (lf 87421443301523) (lf 8264925058224903012382) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 8707908112678497615880) (lf 417835) (lf 417835)) (lf 2056403) (lf 3178761)) (node (node (lf 121506572181645) (lf 7896161332227578953792) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868503918762827780) (lf 9076626829067826954262) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7852564549) (lf 3457357))) (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 1130537659237564472) (lf 11611234469) (lf 11611234469)) (node (lf 130305886871749) (lf 9076689904751377694788) (lf 130305886871749) (lf 130305886871749)) (lf 1657386792662171728)) (node (node (lf 1543675923) (lf 1753174) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 675614716802023432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 9076861061328427384936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7852597305)) (node (node (lf 6715326495144419672198) (lf 7896161313535881281566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 8707800028486463782924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101305045) (lf 3490077)) (node (node (lf 2080612377) (lf 9298240000213807661152) (lf 2080612377) (lf 2080612377)) (node (lf 12027736550504451858438) (lf 9076870023447705403414) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047274535) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (node (lf 11142328842320922066958) (lf 1130531063107223622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418185) (lf 1153049061109858372) (lf 62127843418185) (lf 62127843418185)) (lf 17248952529)) (node (node (lf 99516071190675) (lf 95667712540696) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 7674674271766769500168) (lf 135802505322663) (lf 135802505322663)) (lf 48934106603593) (lf 14020088509751603462204)) (node (node (lf 1677893641) (lf 105564793733166) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 8560172033800502018062) (lf 12685058221) (lf 12685058221)) (lf 778271) (lf 3506477)) (node (node (lf 1315106070263537668) (lf 85221547114508) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 44535120453641) (lf 1107975676206186532) (lf 44535120453641) (lf 44535120453641)) (lf 9076870068535266164902) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 1130504672546062372) (lf 1515685) (lf 1515685)) (node (lf 128107132035269) (lf 882806687940509752) (lf 128107132035269) (lf 128107132035269)) (lf 68726792233005)) (node (node (lf 1155085) (lf 1474612) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 17181925464) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 1153051260267364422) (lf 48933972369477) (lf 48933972369477)) (lf 139104664330421)) (node (node (lf 7822230220957885309060) (lf 9298023790048298139676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 8560226073697495678984) (lf 106115288719513) (lf 106115288719513)) (lf 680011) (lf 141304157438144)) (node (node (lf 237595) (lf 9298167918430513791028) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 8560181044298291658772) (lf 12819292335) (lf 12819292335)) (lf 1925351) (lf 3178821))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 1130531060959739942) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 8781713129760258621496) (lf 44535388921925) (lf 44535388921925)) (lf 62129856929839)) (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 140754334679156) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 1108013059601662040) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135805928259766)) (node (node (lf 100615985504407) (lf 8264961087021922041886) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 9003074032256896827400) (lf 1548459) (lf 1548459)) (lf 9224371956932425629850) (lf 3293449)) (node (node (lf 990895282651873420) (lf 8265105220901695832128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 936831191771381782) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645) (lf 3391829))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 1130517868833275972) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323589) (lf 8781587035567761784900) (lf 130306155323589) (lf 130306155323589)) (lf 16175194345)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7305649318299359805448) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1153056760107286632) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338862825528)) (node (node (lf 7896026205551489900678) (lf 9298239963929923944478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 1062926485121859596) (lf 4362575901) (lf 4362575901)) (lf 14832804045) (lf 3195173)) (node (node (lf 6509813785) (lf 1130511267736879112) (lf 6509813785) (lf 6509813785)) (node (lf 126458200129735) (lf 7674728330355460833316) (lf 126458200129735) (lf 126458200129735)) (lf 7986798631) (lf 3514795))) (node (node (node (lf 1188989885655097350) (lf 116559775957036) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745452175) (lf 1130537660177088582) (lf 11745452175) (lf 11745452175)) (node (lf 123709085556937) (lf 936857580050448454) (lf 123709085556937) (lf 123709085556937)) (lf 16443662515)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 7674728314962298044424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332287348761) (lf 141304224653501)) (node (node (lf 48929945329673) (lf 123156980039726) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091053) (lf 936826793724870670) (lf 16980091053) (lf 16980091053)) (lf 1843297) (lf 3391797)) (node (node (lf 1026919682631049348) (lf 1130511268139532302) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852101) (lf 9076861023945032040484) (lf 48933703852101) (lf 48933703852101)) (lf 15638257865) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (node (lf 1515657) (lf 936838892849070116) (lf 1515657) (lf 1515657)) (node (lf 1044949476249747652) (lf 9076689898154307928120) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104396091597)) (node (node (lf 95118293049483) (lf 138550545711156) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557187603) (lf 1130537662458789992) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 1098992666073038928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513849524)) (node (node (lf 30238650343447) (lf 7896161312436369653788) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 9076734907762302648328) (lf 12416622745) (lf 12416622745)) (lf 1810635) (lf 3195139)) (node (node (lf 1269907) (lf 8265006136212335362102) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 8707908119275567382548) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3162439))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 140754334040102) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1153055657374416952) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317913796782)) (node (node (lf 96217938911367) (lf 1638472) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 9076428662987640897544) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1108015258624950360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1112522164304265398)) (node (node (lf 118209782161559) (lf 7822284265248361283614) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 7674584201973245181964) (lf 1564843) (lf 1564843)) (lf 8389402717) (lf 3162383)) (node (node (lf 6375596047) (lf 131955086458956) (lf 6375596047) (lf 6375596047)) (node (lf 117111747289221) (lf 1062931982679998486) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933) (lf 3408215))) (node (node (node (lf 10134610055) (lf 1294366) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 1130531062973005892) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 1062957271447437380) (lf 121509793800333) (lf 121509793800333)) (lf 141303419347177)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7231871349203642138632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1153056760375722092) (lf 135804116066455) (lf 135804116066455)) (lf 2072827)) (node (node (lf 13745439023113) (lf 8265006130714777223212) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 9076861010750892507148) (lf 8389107765) (lf 8389107765)) (lf 14832738461) (lf 3211559)) (node (node (lf 6510092317) (lf 137997836812296) (lf 6510092317) (lf 6510092317)) (node (lf 126458200121478) (lf 9076689887159191650340) (lf 126458200121478) (lf 126458200121478)) (lf 15638257863) (lf 3309929))) (node (node (node (lf 10268778629) (lf 98967723868206) (lf 10268778629) (lf 10268778629)) (node (lf 16040452239) (lf 138002668650576) (lf 16040452239) (lf 16040452239)) (node (lf 123159329734856) (lf 9002947965552190685254) (lf 123159329734856) (lf 123159329734856)) (lf 2007157)) (node (node (lf 99516071190661) (lf 9298023787849274884120) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 8781532959386884407304) (lf 1515577) (lf 1515577)) (lf 6510288981) (lf 9335178535360133824700)) (node (node (lf 48932092846089) (lf 8855446057362144362542) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 1044913185855569934) (lf 4362592303) (lf 4362592303)) (lf 141302345474257) (lf 3424567)) (node (node (lf 1324114369164140550) (lf 1130504671472320532) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933166948361) (lf 7674728331454972461094) (lf 48933166948361) (lf 48933166948361)) (lf 1080992019110461640) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 1130504671606538262) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 1044926379995103270) (lf 57730333745161) (lf 57730333745161)) (lf 16040943819)) (node (node (lf 9597722763) (lf 116559910174766) (lf 9597722763) (lf 9597722763)) (node (lf 16174669997) (lf 138004279394392) (lf 16174669997) (lf 16174669997)) (node (lf 14430150867) (lf 1098987168514900038) (lf 14430150867) (lf 14430150867)) (lf 7852433461)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655833) (lf 891787498916200456) (lf 3825655833) (lf 3825655833)) (lf 5973286937) (lf 1720439936224313406)) (node (node (lf 828746454143238280) (lf 9298023803242437673012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 9076473705580984451092) (lf 516151) (lf 516151)) (lf 140752589668560) (lf 3522875))) (node (node (node (lf 4630618117) (lf 109961363914776) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 1130537657895387172) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1062950674377670712) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116)) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 1099008061853302892) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1153049061915164752) (lf 134704470319301) (lf 134704470319301)) (lf 974935)) (node (node (lf 84023517438318590189256710) (lf 8264916051025648255006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499739) (lf 1098953083654438920) (lf 499739) (lf 499739)) (lf 2056415) (lf 3514795)) (node (node (lf 6241361933) (lf 117660629778496) (lf 6241361933) (lf 6241361933)) (node (lf 1153027620231151800) (lf 7305739397988488773654) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852630117) (lf 3244363))) (node (node (node (lf 1543577607) (lf 1277980) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 1062950677531951160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082885) (lf 8707755023276515573828) (lf 114912724082885) (lf 114912724082885)) (lf 62129856946281)) (node (node (lf 95668115988614) (lf 131955086458956) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 8707529810309797806088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 140753998102616) (lf 65426915254295) (lf 65426915254295)) (lf 7986815033)) (node (node (lf 118208171532423) (lf 116558836432926) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 9076689873965052117004) (lf 1400987) (lf 1400987)) (lf 8389369933) (lf 3162391)) (node (node (lf 999903581552459926) (lf 138553498501216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964839556) (lf 9076843001849941131286) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1892455) (lf 3490139))) (node (node (node (lf 13356032135) (lf 95669054717996) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 1130538759554515012) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 8707908145663846449220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419314385)) (node (node (lf 46732801187861) (lf 6715326495137909162008) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 9076545756577952743432) (lf 135801968418983) (lf 135801968418983)) (lf 1108007568553853078) (lf 1711436585663037500)) (node (node (lf 31337759301641) (lf 9298167914032467279916) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 7305793436785970806798) (lf 12953559213) (lf 12953559213)) (lf 6510338079) (lf 3375405)) (node (node (lf 1297089473536032792) (lf 1130537656016338952) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 40136939708425) (lf 9002947946860493013028) (lf 40136939708425) (lf 40136939708425)) (lf 16577781959) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 1130538756467507222) (lf 1368201) (lf 1368201)) (node (lf 128107132035271) (lf 9076861025044543668262) (lf 128107132035271) (lf 128107132035271)) (lf 68727060930637)) (node (node (lf 13624270987) (lf 100067638165556) (lf 13624270987) (lf 13624270987)) (node (lf 1581229) (lf 138005084799064) (lf 1581229) (lf 1581229)) (node (lf 14430134419) (lf 9076843028238220197958) (lf 14430134419) (lf 14430134419)) (lf 134706483601589)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 9002902895471056437256) (lf 106115288719541) (lf 106115288719541)) (lf 778323) (lf 141303419248833)) (node (node (lf 101165338640520) (lf 123157382692916) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575607) (lf 9002839851673342902292) (lf 12953575607) (lf 12953575607)) (lf 1892581) (lf 3440961))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 1130511269750145062) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 140749837107256) (lf 15772246155) (lf 15772246155)) (lf 9298226494919463764140)) (node (node (lf 918828892453707914) (lf 112163071557696) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638579221) (lf 1130538762373087342) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1062977062656868440) (lf 121510330671253) (lf 121510330671253)) (lf 135805995245751)) (node (node (lf 100615582834835) (lf 9297942726354516951070) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 9076842994153359736840) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1728667) (lf 3211529)) (node (node (lf 846763051944411276) (lf 8265096213702441074752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940561512800755716) (lf 7674737329858134196246) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852564517) (lf 3490125))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (node (lf 15906218155) (lf 1130538758749208632) (lf 15906218155) (lf 15906218155)) (node (lf 112713566560397) (lf 936856480538820676) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662138960)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 8707538817509052563464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9003083092232709718120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852466233)) (node (node (lf 7895918115861830975622) (lf 8265096195010743402526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 8781587004781436207116) (lf 1548349) (lf 1548349)) (lf 15101305037) (lf 3244321)) (node (node (lf 4362330141) (lf 1130494775062216712) (lf 4362330141) (lf 4362330141)) (node (lf 127008023060679) (lf 7674593222366639472676) (lf 127008023060679) (lf 127008023060679)) (lf 7449927751) (lf 3408225))) (node (node (node (lf 1188963496369373188) (lf 109962706092076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11142328850567594852366) (lf 1062958374113345606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 9003074065242245660740) (lf 62128917192781) (lf 62128917192781)) (lf 1990771)) (node (node (lf 117108257235091) (lf 6715425574329711493144) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 828737104132898824) (lf 135801968320663) (lf 135801968320663)) (lf 5973401685) (lf 141304224719085)) (node (node (lf 3825410069) (lf 8265006131814288850990) (lf 3825410069) (lf 3825410069)) (node (lf 12685058205) (lf 7674737325460087685134) (lf 12685058205) (lf 12685058205)) (lf 15101321431) (lf 3522861)) (node (node (lf 12148121765) (lf 137998105247756) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 140748494929956) (lf 57730333745223) (lf 57730333745223)) (lf 1908841) (lf 3375481)))) (node (node (node (node (lf 80273610948740) (lf 3539327) (lf 80273610948740) (lf 80273610948740)) (node (lf 1351817) (lf 1130511269615927332) (lf 1351817) (lf 1351817)) (node (lf 114912455598217) (lf 8560172056890246201400) (lf 114912455598217) (lf 114912455598217)) (lf 110016382146554406048989228)) (node (node (lf 42334217674763) (lf 116560312827956) (lf 42334217674763) (lf 42334217674763)) (node (lf 131954281660588) (lf 1062977065811017832) (lf 131954281660588) (lf 131954281660588)) (node (lf 64327403610181) (lf 1044949469739286608) (lf 64327403610181) (lf 64327403610181)) (lf 134705544077493)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 8707800026287440527368) (lf 12416639129) (lf 12416639129)) (lf 12765570287955020955674) (lf 1157563658807279808)) (node (node (lf 253979) (lf 7379562420672666271798) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1044916484390453268) (lf 12819292319) (lf 12819292319)) (lf 1990887) (lf 3195205))) (node (node (node (lf 10000375941) (lf 86871887822876) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 1062940781927301158) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 9003074058645175894072) (lf 59928551710789) (lf 59928551710789)) (lf 7584210991)) (node (node (lf 9961448981879698046982) (lf 131954281152576) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 140754334695542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 140753058463832) (lf 990909030104334484) (lf 990909030104334484)) (lf 135805928128694)) (node (node (lf 118208171548823) (lf 8855256897381701435422) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 9076861008551869251592) (lf 1548443) (lf 1548443)) (lf 1810525) (lf 3326217)) (node (node (lf 8117414155484147122316) (lf 9298167925027583557696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 8560226081394077073430) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3424597))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 107762542116932) (lf 15906218149) (lf 15906218149)) (node (lf 114912724033677) (lf 9002947964452679057476) (lf 114912724033677) (lf 114912724033677)) (lf 141303419363537)) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7674584199774221926408) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 9003083094431732973676) (lf 135804116164759) (lf 135804116164759)) (lf 1693418338862694456)) (node (node (lf 7896026205551422750854) (lf 7084360466799689891884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1098955282677694476) (lf 8389140541) (lf 8389140541)) (lf 16980353237) (lf 3227941)) (node (node (lf 6510092319) (lf 1130512367248523272) (lf 6510092319) (lf 6510092319)) (node (lf 117661167575174) (lf 882795692824231972) (lf 117661167575174) (lf 117661167575174)) (lf 6912794663) (lf 3195235))) (node (node (node (lf 1188989885655097348) (lf 123156845821996) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11745419407) (lf 1130538759688732742) (lf 11745419407) (lf 11745419407)) (node (lf 132505178579145) (lf 8560226107782356140102) (lf 132505178579145) (lf 132505178579145)) (lf 16577880275)) (node (node (lf 86321931657349) (lf 7822284261949826400280) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 882780299661443080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5973401673) (lf 139104664527037)) (node (node (lf 3825410057) (lf 138550143057966) (lf 3825410057) (lf 3825410057)) (node (lf 16980091037) (lf 8560226076996030562318) (lf 16980091037) (lf 16980091037)) (lf 6510288977) (lf 3522869)) (node (node (lf 1324087980348203014) (lf 137998239465486) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729796874309) (lf 1153056755543883812) (lf 57729796874309) (lf 57729796874309)) (lf 16175145189) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 95667712540696) (lf 2483101701) (lf 2483101701)) (node (lf 1908921) (lf 1130517866685792292) (lf 1908921) (lf 1908921)) (node (lf 936859236700815496) (lf 936849883469054008) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104396091565)) (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 1130538761970434152) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1107999865461997648) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1103514964915290292)) (node (node (lf 47830836387863) (lf 7084324430306089467934) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 1153035862943596552) (lf 12953526425) (lf 12953526425)) (lf 2056413) (lf 3219847)) (node (node (lf 1269899) (lf 7896107283534492270646) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 9076861015148939018260) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315726437) (lf 3211591))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 1130511270958104632) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 1153056756886061112) (lf 59928820162573) (lf 59928820162573)) (lf 1080995317913796782)) (node (node (lf 783713206178758790) (lf 123158724870216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 639585919782993928) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 140753326932056) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986913385)) (node (node (lf 100615985488019) (lf 8265006123018195828766) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 828739303156154380) (lf 2056383) (lf 2056383)) (lf 6510321693) (lf 3211535)) (node (node (lf 34636696838159) (lf 8855446073854818779212) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026937276964864197) (lf 1071939182068957206) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906676901) (lf 3424599))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 1062957274601717828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1071964470836396100) (lf 130305886822541) (lf 130305886822541)) (lf 16175177961)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7305658325498614562824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1153056760509939822) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056435)) (node (node (lf 48929945346069) (lf 8265060173910305767468) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 1153056753933271052) (lf 4094009373) (lf 4094009373)) (lf 16980353181) (lf 3227943)) (node (node (lf 6510092313) (lf 1044920334828765192) (lf 6510092313) (lf 6510092313)) (node (lf 1646665) (lf 936838888352776228) (lf 1646665) (lf 1646665)) (lf 15638257831) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 100067235512366) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 1044949473161969744) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 9076734941847163109446) (lf 131955422757064) (lf 131955422757064)) (lf 7852679221)) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 9002893888271801679880) (lf 35737953558581) (lf 35737953558581)) (lf 53332287332377) (lf 210014640652382)) (node (node (lf 84122774184073) (lf 7896026217641687826484) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 1062927584633487374) (lf 4362592287) (lf 4362592287)) (lf 1153045214564942032) (lf 3522871)) (node (node (lf 10847144912193109417990) (lf 137998642118676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259970569) (lf 891803991590617126) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 3391869))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3539325) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981531652230) (lf 137998776336406) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 1062940778773020710) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187)) (node (node (lf 11476770955) (lf 123156980039726) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 129752774836312) (lf 1581231) (lf 1581231)) (node (lf 16309199059) (lf 1107994367903858758) (lf 16309199059) (lf 16309199059)) (lf 68727329169461)) (node (node (lf 117110136283269) (lf 8855148809891132719132) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 8560181037701221892104) (lf 4362543157) (lf 4362543157)) (lf 778333) (lf 141304224686305)) (node (node (lf 84122707067016) (lf 7822320306140008218676) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 7674584206371291693076) (lf 4228243487) (lf 4228243487)) (lf 140752589652176) (lf 3350935))) (node (node (node (lf 2483200005) (lf 112160387203096) (lf 2483200005) (lf 2483200005)) (node (lf 3154468875) (lf 1130538757407031332) (lf 3154468875) (lf 3154468875)) (node (lf 1486246156249423882) (lf 1071957873766629432) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 9298240007368016167084)) (node (node (lf 774704907278172292) (lf 123157516910646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089971177462849682) (lf 1108015258624950299) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 117112149942421) (lf 9076861048134287851600) (lf 117112149942421) (lf 117112149942421)) (lf 974903)) (node (node (lf 84023517546404981246148614) (lf 8855211861385427648542) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 1107960283043397640) (lf 516147) (lf 516147)) (lf 1826971) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 123158187999296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 828744800714293270) (lf 1613893) (lf 1613893)) (lf 7315693637) (lf 3391821))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 1130533261190987832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323595) (lf 8781541999571487998020) (lf 130306155323595) (lf 130306155323595)) (lf 62129856913489)) (node (node (lf 783713206178758790) (lf 138552156323916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 6124994647185017716744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 8781713156148537688168) (lf 65426780905495) (lf 65426780905495)) (lf 7986683961)) (node (node (lf 118209782210711) (lf 123155906297886) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 936825694213242892) (lf 2056363) (lf 2056363)) (lf 6241755165) (lf 3277079)) (node (node (lf 999903581552459918) (lf 138554572243056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 9076861016248450646038) (lf 1630279) (lf 1630279)) (lf 7449944167) (lf 3539291))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 140754334285892) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9003056050843736145988) (lf 1712209) (lf 1712209)) (lf 17248952553)) (node (node (lf 83418980840614172431630340) (lf 86871619387416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 7231952413996934955016) (lf 135801968418967) (lf 135801968418967)) (lf 9076798001593970114710) (lf 1711436585662906428)) (node (node (lf 48929945346057) (lf 8264961095818015064110) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559197) (lf 7674728318260832927758) (lf 12953559197) (lf 12953559197)) (lf 778327) (lf 3391789)) (node (node (lf 1351717) (lf 1130538755527983112) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 9076734923155465437220) (lf 48933703852103) (lf 48933703852103)) (lf 16577781927) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 140754333909014) (lf 1908903) (lf 1908903)) (node (lf 114912455614601) (lf 7305793459875714990136) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930605)) (node (node (lf 13624500363) (lf 105565196386356) (lf 13624500363) (lf 13624500363)) (node (lf 1974445) (lf 138005219033176) (lf 1974445) (lf 1974445)) (node (lf 1089988771796639890) (lf 8781713137456840015942) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664461525)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 9076689871766028861448) (lf 101717107974297) (lf 101717107974297)) (lf 778315) (lf 141304157569248)) (node (node (lf 101165338624136) (lf 138550545711156) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575599) (lf 7305793440084505690132) (lf 12953575599) (lf 12953575599)) (lf 1925349) (lf 3522881))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1130512369261789222) (lf 15772000427) (lf 15772000427)) (node (lf 128656552321162) (lf 9003056044246666379320) (lf 128656552321162) (lf 128656552321162)) (lf 9298240007367613317292)) (node (node (lf 7527046286980775231620) (lf 1572928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 1130538762775740532) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 1071984262045827160) (lf 134705007206549) (lf 134705007206549)) (lf 135805189939383)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 1153049057083326472) (lf 1564861) (lf 1564861)) (lf 2056395) (lf 3227913)) (node (node (lf 990878240020267148) (lf 8855392024062220468288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266820) (lf 891795195497594902) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 6778560549) (lf 3244369))) (node (node (node (lf 4764917767) (lf 94568603549726) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 140754334187576) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 8560226106682844512324) (lf 130305886871693) (lf 130305886871693)) (lf 141303419363561)) (node (node (lf 82814444134824463330082835) (lf 1966192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8781325793804024987656) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 9076897090125446414440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7047159865)) (node (node (lf 7896026205551489900690) (lf 9298113863140357341214) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 1153035863212032012) (lf 4362575925) (lf 4362575925)) (lf 16980386013) (lf 3277089)) (node (node (lf 6509813789) (lf 1130504670667014152) (lf 6509813789) (lf 6509813789)) (node (lf 118210990497927) (lf 7674674287159932289060) (lf 118210990497927) (lf 118210990497927)) (lf 7449927719) (lf 3440993))) (node (node (node (lf 1188989884648439812) (lf 112161729380396) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142328850567594819598) (lf 1130533262130511942) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192777) (lf 9076861041537218084932) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691)) (node (node (lf 99516339626131) (lf 7379508360984463310872) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8707691939896383438856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 48934106603545) (lf 141304224719069)) (node (node (lf 5972893717) (lf 109962840309806) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 891790797451083790) (lf 16980091061) (lf 16980091061)) (lf 15101321375) (lf 3408175)) (node (node (lf 12148056197) (lf 1130531059214909452) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 8707908128071660404772) (lf 48933166964745) (lf 48933166964745)) (lf 7584161865) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (node (lf 1908901) (lf 891802896575283236) (lf 1908901) (lf 1908901)) (node (lf 128106595131529) (lf 7674737348549831868472) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757)) (node (node (lf 42334217805837) (lf 123157382692916) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1130533264412213352) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1062963868517204048) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980628)) (node (node (lf 17044108140563) (lf 9298077833243826683932) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526453) (lf 8781587002582412951560) (lf 12953526453) (lf 12953526453)) (lf 1827037) (lf 141303352131776)) (node (node (lf 1286299) (lf 7527136373262611120182) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 1062930883168370708) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 3293509))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 1130537658029604902) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 42336231399437) (lf 9076861034940148318264) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666995246)) (node (node (lf 1215997189164187654) (lf 138551351017536) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973740181) (lf 8707493781512778776584) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 1071986461069115480) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1112522164304265398)) (node (node (lf 100615582834823) (lf 9297978755151535980574) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 1153051256106614792) (lf 2056381) (lf 2056381)) (lf 6510321749) (lf 3244301)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9076734915458884042774) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445) (lf 3539285))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 138001863344196) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323533) (lf 1153035866970128452) (lf 130306155323533) (lf 130306155323533)) (lf 17248952559)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 738665111585325064) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 9076870070726705397868) (lf 135804653068487) (lf 135804653068487)) (lf 1693418338057388088)) (node (node (lf 1253401) (lf 9297969755648862617644) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1107962482066653196) (lf 4094074925) (lf 4094074925)) (lf 14832803997) (lf 3309861)) (node (node (lf 4362313753) (lf 936833943771676680) (lf 4362313753) (lf 4362313753)) (node (lf 126457260597382) (lf 7674737337554715590692) (lf 126457260597382) (lf 126457260597382)) (lf 16040927463) (lf 3342691))) (node (node (node (lf 10268778631) (lf 131952938975276) (lf 10268778631) (lf 10268778631)) (node (lf 16040452263) (lf 140754334302278) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 8707800060372300988486) (lf 132506252353741) (lf 132506252353741)) (lf 16577880243)) (node (node (lf 99516339658901) (lf 7896071238244798824472) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 8560172030501967134728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973401625) (lf 9445872513900345000124)) (node (node (lf 5972893705) (lf 8265096203806836424750) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 8781587005880947834894) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3359031)) (node (node (lf 1324114369164197927) (lf 1130531059349127182) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535120437257) (lf 828753596807315494) (lf 44535120437257) (lf 44535120437257)) (lf 15638241481) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 1908873) (lf 137999715860516) (lf 1908873) (lf 1908873)) (node (lf 1044945627757707400) (lf 8560226100085774745656) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590605)) (node (node (lf 112711552835723) (lf 109963377180726) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 140754334580840) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 8707908152260916215888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041811574325428)) (node (node (lf 47832447000599) (lf 7527046288075924013086) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1044909887320686600) (lf 864792845495992472) (lf 864792845495992472)) (lf 1810587) (lf 3293443)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 1153055654958497812) (lf 17248559295) (lf 17248559295)) (lf 7852597349) (lf 3227975))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1130512370469748792) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7674737355146901635140) (lf 59928551661581) (lf 59928551661581)) (lf 131957436268718)) (node (node (lf 86871016292486) (lf 1671244) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025301) (lf 8707502788712033533960) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1108016358136594520) (lf 1761367) (lf 1761367)) (lf 7986913369)) (node (node (lf 118208171532435) (lf 8855301933377975222302) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 7674728317161321299980) (lf 1466539) (lf 1466539)) (lf 6241820749) (lf 3244303)) (node (node (lf 52228882882575) (lf 9298167931624653324364) (lf 52228882882575) (lf 52228882882575)) (node (lf 954875284611965060) (lf 1098960780235833366) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443547845) (lf 3490135))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1130533261996294212) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1098986069003272260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 7674593206973476683784) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1153056760912593012) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056427)) (node (node (lf 1677910025) (lf 123156845821996) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 7674521152677973508110) (lf 8389107757) (lf 8389107757)) (lf 1826911) (lf 3260711)) (node (node (lf 1297071879068287000) (lf 1130531058946473992) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 44535120453701) (lf 8560226089090658467876) (lf 44535120453701) (lf 44535120453701)) (lf 16577847527) (lf 3244397))) (node (node (node (lf 13490135177) (lf 105564793733166) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 1130531063778312272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430988) (lf 1044943972181147718) (lf 131956429430988) (lf 131956429430988)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 7822338305145354944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 9076680864566774104072) (lf 31339772813337) (lf 31339772813337)) (lf 5973385289) (lf 210014640652350)) (node (node (lf 101715094462613) (lf 8264961099116549947444) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 1098956382189322254) (lf 532543) (lf 532543)) (lf 123709958095056) (lf 3359035)) (node (node (lf 12282355879) (lf 1130531059751780372) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 8560181054193896308774) (lf 57730333810761) (lf 57730333810761)) (lf 16040960235) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p23434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c02485d51c5a36f47188bcf00920b8412b85d90baa1cb439a87331c521fe43c387c90ca61f543d1876117c638bc2fe866d0b1538c6024817b0d8e1b340398be917ce2f9439a87330bb219bc3c387c90f461d847178bcd1c620bb45d084c3079617345f1864f03fe0312718c6b70fce12fc5f185cd079538be2ea81fb07960b3c25f86b69b7b2e8426181671b7a0f2a714c5d50e5a1cd439987f90f0e1f243ea87a30ec20f2c0fc84bf04be38a2716cbd717ba01245f385d10f361fdc39582569c571e8471181f89c531adc2cb866d0c7a162c2fe8be28ba3174426083ca9c4f12fc35a4e1f8b96059c03887350e661e1c3e487dd0ec217c432186451c3e2f8a712cd430f39388e3e487609c43148c22f4e1f83f6383c0fc82cf17ce097c70ec5df0fce386e2cb863a9b7f17541f781771b7d38666cd87d884af05dc03941a984ae06a46f64e178b2e1a5a70ac5ab092a0eba272c2a90d39138e271852109c9356e0328d5a9c2712142704e11892e0eba002c045024e00140384e0f85b23812706c6cf0d922f3c15f8be49c17007400c8b3a9c13174426383ca85ef1f2439942f585ea0ce417b42a18d2e0a8434d475d816a1cfe3ae87eb0e7d381e0068009029538162e5804d03f5380e3af8e018fc21d1a166c05f07ad0b2e1668331059537fe2a58dfd8ada15fa6fdc1350ae213824abc0f90aae12da4aac4130b6a17ea0a9c153130a0d7c4aa415386aa0d3c1a88956829f054c008814e9a170344084469f8a9615fa34dc69f0b221a6a317c013013a342a315c62f0b1e18aa6fcc8030ed31fa43b44df78d021a144d84df58e2216123b6c8071a261e443b64df3844a09b26f8c5c303e537be25385329bdb02140534deb8cde1a626f4c66f1bcf16fc34c41c7866a0cbc2b781c69bcb153c3884de38b8607cc0778105002a02741e24de187260bba6efc0d1029937762f887d90fee1e6c1e44dcf8f0e1f723b3cdcf0ecd376e011823f03d13766068810e9baf02140604dd5810a02f26e9c0850155374636d87128d7319bc34e46b58d6a165435c4dcf8ffe20326e4c0f11b9137362f382068b0f152c2a683c48b0b161c28b85849b9720543c2c32d0f221e123f9c2dd101e1dee3f9877a9b93155c6714dc78d661ac417684de9b8b0b8426f41b3832e06ca6e1c56f0afd37060ce8197015102fe04280be845b08b400a4dbf879236f66d180729b7701246d24db985aa07ea660c5d5079130e661c86cb0d9230aa61ccc390d9e33026dbc5e10c7136d602883ca9b670a741a54db18d821afc6114daf83f636b631f872a9b5736ac44d867f112936ae340868511ad36a603787538ea6369e3fc872c9b4b0f240378da38f361fdc39548099012202c3d847b58fe61ed26d0c5990dba19d42994d9f86f60e723f8c8010daa1c8639087f09b3b14ec3714d9b8fee1e6a6ccc1a111c5365e02a80809b2b0d6c37246718dba19c26c9c5a107ea0eb2338c6710a65009e15885a3004e07aa6c8c0d1021502c609a8571039102b6056800b016134061ca8d009b1f1a3c34485989b1b1a9437e4d8b86be184c37441c58332071237cc5590df1044e36d86f70df219bc2dc8598821b043400681129b1300f41df4d87891a004427084df0e3b17941eb471b800e1c7438d4d858c0a10ba6c1c089089202aa6a5c0631a95360667487ca9a97136c6a54d7f8b6a0ef26bec5a303d135ee32c80c49af30bcc270829d090a0442255c4a5095614ca6bbc2a5069535d62ed83d89ae70a741784d71807a043a6b7c0d102a135b601f80149ad712142994d698b7611641e24d678b8600fc1e047978f921e5a6b2c7f90ea5358e33786b69ac310346afc5db07ad3576069834a8123067404845ff8bfe18e26adc5e907ad3566068814a9aaf11cc2bf474b8aa21d2a6aac3710361354e08180f10029354607680fd0029353e2cb86988363155c0d84d4d8aa612d26a5c5e507b535262f483da9a77065c69d4d478bd2081a39bc7eb0e6d34e60cb8d388fbf1fac3ef47758cde1a5a393c7270ee9351636d86f89a871fe43ca47b990161ee26a0c7ff0ecd34fe3fe87cc9a7b1ee440587fa8f7f1f4c3df47bd8e421ef2698c1971a6134ee2ad8d3986ce06ca69bc7970f921d5a672c55b19c934d609a818c9a6315746984d338332067405f4d3186ea06ca697c68106b61b9a325c7e50c9534b62ec85fa9a5716343594d298b2a165c31c4d278b1a163c31c47e78bbe1aca3f2c80910161f92391c7230fcd34963808d2399d21fea68ec80d0ffa0d6468e4d21814606ca68fc42b0a651ca6394877705b934762a486810dcd346e687839c9a3302ec0e3478b8f161dce3ff87729a2f13b4241849e9a2b120c2664d138c1e0912688c3070d020e743728d0f8ffa1e2a686c36d01ee338a685c1b3035e0db40874d0985320b72683c315031934162a486e69a0703fc0c74d01833204cc0e24cff8b6617ea3acc5bf078519063a8863f8fee1d62062c63f0b261902061c0c3001e031267ec815073a1e3e393878e99f718d435386fe99f30c5403b8137031933de381826d10221dc63f4877099eb18d4679c56b0e0533c6068801499df06640e34ced890a12da3fec7ff0ff933ae02980be99d3202c4044ce786520912672c197014a1d2e1b881b28e4b1c943a541b1832e03e40d84ce3832e06c2670c07f031d) (q (ReplayFast.packedGroup 6 0x65c0d741b5832e06d2304c6df0c111bde36d86f6838706640e141c9833207220e0c19903811bee36d86fa97430d8468246378bca18da5c3c0651a8d2d8622a83c095ab0cfc19d82f08ff31a9c41e47dd828e07fc06147c5890a13723d9c12b0029039e28a832d01ce1f12093c04d024e380c702479d87f21e723cdc0290f391e0e2f083d681cf1f4c3c1407580ea2f7436780e7179d1d8e3c387628f2b177c3584743859e389a073c21b01cd1cce70c85f089cf14a4273462f8ab618ba073cad500ea039c2028bdc8cdb1ffc3d940e795aa19b45e680470cda2f343cd8e390e662f7456a84bf00ea1b0c3648be717ca2fa426d866f1742039c5c38e0d1c662f4c2d0801f1c3e2f842dc86ed0d3119b61058e3881cf059c33780750036390c33680cb0e5a1cd416787f90f0e1f9c3ca87430fba2f8c2e3879d17a6039c5f0859d0c8a17c2073c5bf1c7a1bb42488de90552039a3cec5a11c211e6e71c8733097e2f7456a807517ae172402483cb0f3a1e6c3fc87f70f2a1cac3648be51c862e1c03a86c317ce38cc5e985a1003e01c428083ae8e6738e45ee8ad500ea1b0c3648be717ca19bc72b8bcd0b96011c3998ba105c2358c3f385e517c62f5c1088b6100b635bc5c38e491c851cce03a86c317ce1b245f28e57179a011c0b387331c8601c45c3801f1c662f4a399c0751cae2f342e587350e661e1c3e487a30ec238141678d630bca38ec5eb4e578bce0b7c6b14e399c722f7272ac6710a66394e06c848e9ca301946a44e4f81aa14ca6f7c4ad1bdd393613381f89c97172c50e424d8c060932108c21104ce38aa724c7350f0e1e8c1e44dcd80c20bb46e64e458b7238f271cce3900e919b60228e430cda049a721c01b02e601c271dc4c3079538e63678bce9c6f02242994e3580be0f6a719c66f04af16fc12b4e318bce1ac2717c6010a6538b60b580709b9f1cd46e785f082bb369c03841278196057409345a589ae16925efc7630b161e1c3eb47e387ba0f5a03ace2d00e918de03184db07b101d63f18bdf0bb601d41ee86370eff01641eb463795aa18dc03a8bdf0b6a2f4c1fd8bdc8c6f2f3c56a87e31c5e018c5d0877f179a0b4c02f8b61008e2f7c2ed807507ba17ec32186530cba2f8c5f085cf04ce17f431b81fa9c5f1f8c03a83dd1abe2f7a39dc7f70e7538b610e8bde9b7f004c06347e397ae01d45ef8bdd07de087c56a46378c6e1d8c3c387e28eff083c5ef474790161dfc196466d8e8e1f84398407597be01d46df821d00c601640328ad500822f345e78ba102ca0b4c33685cf17c6194c2d58bd3003e01c439987c90ec238ec5f445ab8bb616aa6dfcbdf00ea087c1078bcd17ae2f7456a80411b7d388e1698dae9c1700bc0404e098cde1aca25ec5db08220f5a25cc4b90a3212f22e8c0510ba101d603a8ad5043e2f7a59dc557035d1d163fb8744943b0b4c0fd42bb84e60d2a15bc2bb056e0d2a2e8c5d10d6e1ae230ac5fd0c29286e06581268f43097c06046f585b238246d786b79c461e8222dc45b089a14ca2d5c5b51c9916962688532842317341e4407597be084403a424d84e609341d5c08b046d0b9609d818c842316247188bdd05ca2f9c1088bcd008e382c39987c90ec207ec16a8e4284230b945f38bdd04221b1c5e742eb8dda1c42172c5891c622f741728bcd008e382c39687330ff21f243ca876103f60b3c10e8e37179e136c3368ba085cb38e42d28bdd02f601cc59d872d0ff21e542cd85a51c62176c50e8a1b0bf610245e9801f0b562f9433785990c060eac35982e505d60d2a1d5c59b0dea1a6434b836b092218ac21883aa8b4b2f842d38bd30b4a176c71945a597ae16942ec8e2c8b4b01245f085a517ca2f746dc87350f0e1e8c2e88be70cde1ada6dcc17700e51ade2c487350e661e1c3e487a30ec20f2c71784bf09861adc5e6425789620afc34e40af802602ba03acbdf04ae391403a8e428d73174c6dc407597ba1ae43638be680e701cc00080748d732f742ed8e4b179a011c705872d0ff21e547248bcf0d7238d2726c4090bf5392e71c8bdd02f6392c000804500ea2e8439684db05da1fe43ca8e369c972f74705872d0ff21e54724c5db0b621b345f48be50cb638f42fd849108122f4c723c01f075d35be0bf8d6e9c8b2f7c718cbd71c62390e10e8bce9c6338c45ee4e3f9c2e189271ec66f0dda1a5a59dc65b17d11ade35b82ed1741095e5ef8be104ae2f741078bcd008e38f45e78e0b0e5a1fe43ca8e3f1abe10245e9801f075e0eb470a84970d72124421f8be5170e2f9c59d82bf05b200d45d0817f1bb1382e2ed8a1d143601cc037816702e6005c00f8e0b17422e1c5e984090b6a0f0c1e083d9090a12b42268e4189b214ca71fc0470e5a1ccc3fc87c90f2a1d840fd85d317ce357c2048bd30d73007c1d78e15092e1ae45f282bf170d38f65ee804702f601cc39687f90f2a1ccc3e48761008e1b1c5f48be71c760b3c1698e3709b62e8271dc1fb03ea173c12f8be30c9e031271cc211179d38de2ed83d90d6e10243378bd30dde2f9271acbd31c6710241eb4da79b4e1e52377c01f1c291ae600f83af1c2a12445f285b30d7112be25786ef0d2d38a62e982d903f5095e12b8bde9b7b19bc3584daf8baa07ea3eace27079519b60b282d31b5e01ca12bcbd717c22f747188bcf04ae08445e6425797ba) (ReplayFast.packedGroup 6 0x7ac11c80c88f470064021806e8e8b3a1c039473f8006397459a800116b60064037473384262fca092ccbb0b9a332c36781248c8f00fc1e1459f8032171c32380b79b9e01ba001ce5d166a17340018cca800317346658e5d166a0004001c4051975000672e8b350002010c5c08047181a010413a8dd6800302dc2e68ccb00062fcc2d1800119ae171c72e8b3500e21cb439582f71aca18fc3ed8d7d03d617c411c864319b60324238cc0d0577082c0d4ce59186d032666b85cd1996171c3bc81fb04be0c0414a83a3186d02de72e8e871669000e0008e5d166a02dc5ce80c91702010c001807102e204961098c36800703240018b80819302dc5ce8037000211c464885cd1996397459a808500be005406480bf036e06a42cf80710e5618fc3a282bb097e04fc0928bc68b3f397459a8045008e2f1c606813f1a9106a672e816b166902de2388c91016e06a45c042bb80be03041ed825f0bd2167a0d4c03700be021400a80d315562aa405f80c1072e06a415d40b79cba2cd4021800100de000e72e8b35008617346658cd70e5618fc1048c0d04ce1de2000c471192217346658cd71cba2cd400080170006007400f801b17e631bc5ce8733170208246068267016e1cfc3bc4733810a017c1298de3014d11c672e8b350092335c2e68ccb0b8e11c400b8039006e00d46378bf3173a16843998ddc8f03056c03847339cba2cd4024873305ee38b2399c5cd1996336c32185a10ec21d5c0148d7d186e08e41d182950416097c2cfc779181911c666b8e5d166a01242e68ccb0b8e0f242388ca71cba2cd402487a30e6a167c74380708b3f17346658e5d166a007400f801b17e631bc5ce85c308aa0f142588e3288e3397459a804919ae173466585c70c8e1ccc74c83c90b3616842cf801b0f3e31bc66c8b9d0f0212c4238843107893a6672e8b350092335c2e68ccb0b8e1ccc1e485a30f462fcc39a807104263a0c61b47338b8e1cca74bc5b508263a12748c03d17cd3a1601c8b609cff397473f8b349b4b0acc74b45cd99ae3a2c7428b5b041e30342e785cd1b4a2e0404182670fa13a360318d5e9b4b397459a8da5192239ec6538e7f880232ea6d2ce5d166a0fbc65d45cd99ae083c6068e5d166a3a145ad80191d1617346538e7f170239ec6488cd70b9e39746d28b349cf7176c73d4e7f8b9e006473f45cd99ae083c60685cf042e2fcc72e8b351d0a2d6c00c85cd1d023a447464e978b5a07aa74ac17700e117361ee8e5d166a3a145ad80191d16335c037872d1a863a4c2e68c6e9d2716bc40545cd881232442e68e91803236ea747c29d05e53a366488b810bb60b32745ce5d166a011c744c20f18193a1e0bb8cba9d0b087461b8e8319ae083c60685cf1cba2cd4023821717e6087461b8e8703f2287412f8267178e3a145c04e879cba2cd400e876105ee01b2742c05b1bad3a0e72e817516691f8612f87e09d03173c0238e7f84ce01bc6d681f89cfb0fec65d4e7b881a0b3273cc409078139de72e815f166939d66ba8cda805300a415881ea943b013450e4e738a2e1382738c58d07ad38ce7198cba9cdf152c25a8e6d8a4215fa720c4d31c8139ae26183e7079535d62eb8d749cd3195c66d4e678746336a72ece5d197539960f58bf29cc735f45f94e619aca07aa72fc66b19b5397610f821b1c76332a25ec0590979396e07b836d0ab6338a72cc6cf1975392e13d8dd69c771b3c61b4e338d9233623bcc5cb03f10abe396872b1aca18fc0f581e903f207ec1ab82af044a0e04196877905b9380e0238e428f4318fc3d08bd30026380a3d0c5d500a218fc3d081f88bc709f42f182068c07013c71d424f849e180c7194169898605a2724c29d058908ce11985989c7b12c41e24e398b261892719c087046d38ae2ad8db09c4f366c5e6482d89e2232a0b4c1691059389626188ca9c4701347254e1f8a9612d270cc50309e220b2399c3c90c8e1cca706c54d08bd380e16781508fd303cc06d4025804a1fa26edc0331b8f16d41e048e5837223926d8c36719c536be1c881c09b270b4c3fb4d8d853e036a6bac64f0bf535be2ec8dbc9ac7224c18388ae9a8f22bc690c1db108934662ad81ae9a2738941e54d058a4615fa660c3c1077e16fc25b4be98ade070a5f3c4b10eb12f9602c83d497c701646ba4be18856024250bca17143214ca405c43b07591ffe2d085f08fef2f343f5c6b717a51fa621d8d928fc338ac5e647d78b760f023a7c3950e7315bc677402181060684010809903ca1d3c39c47d38aa206ba3e8c0b70e7e07e21ecc5e907b11f262f38dc68423173410847c786be344a37ac0510de91f0e0288e228f831af46d847af8ace36323d6c55b1a41069e0c981a68f370e5c68c479187f21e6a067c791019d1df63c8877c8f571f4c3e847878fa61eb239ac7870e691c7e3e4871e8f4f1fa43d547198ffe1c62196c7ff06591e963ff87a68e83202c3a0477790161dda3a7c7e10e9d109e3f584268f031fac3d7474d8fd61d32003c7f7000d162e3eb858a8a2b1f1c28a47418f82145238cc7c30a29109e3d28426865b1e0419640cf8e82033a003c719000d1c7e38f800697bb165c3134b3b832e2cea5ebc5e107a52f4e0288dae979f16a46ed4bcd80a23302058c19901611be636d86f88e97065c3a540db8336036a33cc6dd0cf106b60cb81ac835f))) (q (ReplayFast.packedGroup 6 0x2cd45c0804304ae31bc00f806f0e5a35940d482a9057a39920f2c21d015d078e0578125181a172c0efc21d199502be3288e5d166a2e04021825718de007c037872b0c7e1cb46b28125181a000405781df059e07ec0fa85890b960e620efc1e304f207940ef8cef03be06a406886511cba2cd45c0804304ae31bc00f806f0e56366c0928c0d0ae205440318dce83cb09e461b8157197619543288e5d166a2e04021825718de007c037872f0e9a1cb46a18e1519b22aac1d781a901a21cfc412876509f60c0c0f246558ca2397459a8b810086095c637801f00de1cb465d8aab015e30dc395863f1aca0494606800103ea1b3c1ccc25f1996194c74d42799cba063461b8125181a2f1c1698e5d166a05940f18b81038223920f1cc371cba2cd40928c0d04f205d41cc81e3178e0b4c41041e384f2397459a8c3702ea0e640ef8821036e02bc3288b810086095c637801f00de1cbc3a68cbb0caa0c0c0f143999cba2cd43288b810086095c637801f00de1cac31f8125181a0004167839303f6172c6658653018909e672e818d02ae02bc61b86511cba2cd45c0804304ae31bc00f806f0e5e1d34395863f0e5a350c0d48125181a00040688cbb1c2a336455588250e7e19543b281e1036e336c13c865707320b3c0fd86cf0b8a332c31d85b311b3165c34e47658352067c4aa81108733000413c83988cab00042b98575194e336c32a8716815f30dc3288e5d166a2e04021825718de007c037872f0e9a00041cd81750eca0ddc1c780af033e079465d8575194e336c32a80c483bf06a406886511cba2cd45c0804304ae31bc00f806f0e56366c0928c0d0296053c03184bf192217541e540af9cba2cd43288b810086095c637801f00de1cb46a180af19b2385465d40af873606a441280af17e600ec2e0828d03e502be41286511cba2cd45c0804304ae31bc00f806f0e5a350c55583af075a14fc0d4873f02ea1cbc3a68d65154e07a40f58357055602bc0ef81e50aca06e45e380d1022232ec01a849316b610dc11d80e6815f08e44128e5d166a095c637801f0ca22e04021806f0e5a350c55583ad086206a439f8955012e04440578b5a904b2aac3288e5d166a2e04021825718de007c037872d1aca23640d447659cba2cd461b8175073619445c0804304ae31bc00f806f0e5e1d343968d651a8606a43b2882501a215cc0f2819f1976385466c8aab0e7e255408888d9855223624aace5d166a095c637801f0ca22e04021806f0e5a350c1d68d65035200ec01a8bf316b6025c0f448259cba2cd461b817510521d9472e8b35186e19445c0804304ae31bc00f806f0e5a350c65d8aab075e25544124aab84ae31bc2d785a11d422fca4aace5d166a095c637801f0ca22e04021806f0e5a350c70a8cd91aca06a427d8301112e23660f582c317e5209627d84ed114e04ec46c4765986e04946068b81178e0bd40e082d303722152328ce5d166a095c73e8c6e84af095c65d44ad8b4600742e580430e5a1cac6b2863f1afa07ac3bc81fb05320d5c13082650e8e1d941224257895a2d6c3288ccb1d2e329c73f82568ca3397459a840504af095c72e8db91669095e3288ccb04ae3a6471d46518e56366c2568b5b024a303400085b51d2e329c73f8bcd1bba324212bc2f70fb61cac31f81a9024a303472e8b351702010c00085cb080a1de42f8825f0d9e1b243218257186d12b60d4803d095a332c3288be71c65194665d84ad19960f743678651186d095e66c82570b2a386a328c125181a397459a8b81008612b466585cb0f461cac31f81f904be0bdc3ed872d1aca006474c85f10c86336c1d18e62895b397459a8019024a303465d84ad192217541f78dba895b16d40d480010bae00f420483c3094e12b42918d5f07a6018c27044ad835216d401e8409078612b473c80010bae024c5558aa908c637bc32883d30ada12021e4c21717e506a65ce8e03186e2e040d48e9d1cba2cd400d804302e201b4734872b1b361cb46b280010bae085c5f982b103d6166c2d783c918dd06a65c08e5d166a010c5ce801b1c0630dc0b88955194e01b43968d430b1232ec2008d490352332c72e8b35173a006c0928c0d1c0630dc5c0804302e201b43958d9b179a3244204818f104925565ce8e5f1cba2cd47018c3702e2006c5c0804300da255472c8bf29d43085c6654e59842e396466549558e5a359472e8b3500360004158802703d6332c2d785d712aa31ba74fc39f069539a673480009d3b332c0d4ce0303513a6e14a8217047207a45f94e039cba2cd45ce801b043a332c0928c0d19761014701872d1aca2e04021872b0c7e172c0fd82cf05f62a9c733821317e6168c0f582af055204540c3831e9cc70a5410982391cc53a662d187328c8f170c3234e8787d60f946538c6f1c5b19444aa4ddd881239d26e7cbcd192135267088c6e99af1d4c0f547458ae233ba39fce5d166a007c2488e7d075d19ce33982a6879317ec72e8b3500860f7420483c91921173601c83be89b313641ed45c78b8600fc1e240b78b4602da238c237069509de00f8070824b0004734800104ee032606280008007165c2c7869c800317346658003000211c2001c0031cba2cd43ed82f70e89000672e8b3519ae011c001800116b61734665812517e6168c00c85c70be2190c66d873f0e5a1cac6b2863f1afa) (q (ReplayFast.packedGroup 6 0x56c50d4edf8b7616e425946058dbe18142994edd8aae02340428533066e06ca76dcd31006a3aaa76cc1db03ba205a76bc13f028a005275bc48509691a461618eb68d171a2c34885989dab0e542b8814703893b4e2ca858d0d393b461ca813303813b3e2b8813503853b362b8813503893b2e04e80149d930e540a181c09d8f16fc74883c30493028c0da424384920c8c1214ec5907e073c42b4ec387ee0fd45974c5798ae2c042018c6a9d83080417a4ebf86ea1bda75ec48309de127a732c55d1cc93aae2ae8eaa85430a841624ebb86a2399a75cc55d06ea1bdc33086fa9d6f17040f94ead8aba3ab259dc0f916753a761b68e9c9b1714e456e8d8a9c0715a47014eb583fe0bd2759c0f909693ac609c818c97cf1c043bc830717cd1f8e3528e588f771eec3fe87e29d5f15446864ead81ee3aae1ba8ce29d530dd469884570df13a9e38885809d33153c74c4ea5891a036a751c3690e160aea6a2c3691a893a861b183190749395672a880099e70e2c6794cf5870e33d274ec0f70359192e236864a9d3711b45d148d98b7223643144e998e163512745c5450dd12f260dc8bc89d131a943f88ba09d0f1b543bc87009cfb024c73e4e838a961cfa73fc4430a1e15da73ec0dd035939de29b84fb0aed39d62e085bd0df539a627d849e9ccf08941224e6586ea3512731c5451b15397e1ba81b0864f0c9c15a4e5d8636063a72cc48309da133272ac7b5093d392e1028de09c770dfc637c56718dd38ce1bf87009c37195c266474d8ac61d3270ac6a70da9202624184ed0d4a127c40487009c070e2c6374d258ad20e2c3528d250fc52cd61b98b349bbf07b41624ddd8c6a1c0a6e7c52308c510ce3a087b50866126a3dbc5bb07851c9e39387b69b7f0d5468d86e69b4f15ac3a64da38a821b5439886e69a9318341ce8d0f0dd133c667e874c99b715443a58ce3006a026c0748014966b153c59a4cd98b7e0f02665c55119c532ee335857e994f122406d4b358e0e2cd2648cd1b154d31be352870098db0c7403b818c986f34c42ae825b1a89303624284de97e70a443874be78d0a1b525f1cd0508c52f1e07f82c8974718d43254b9d8c1a1b8a5c0c59107912d6e23e8584966b18746a24add900a1eac2bb4ac98d4e2b1e3ce874c95571d3433f880d0ffa3672553c5411a5d192e325870292c315bc68049558bca0f4a338c6710d39239640687fd1a5d20962a0867f0dcd1f8e33f8ba08fbb041467147bf9a461b9a3d0c9c70c2625823cec6d50ef31c84407476f8aa236c23b2c6ab0e011d361c286a70e011cfe2b685808e67152c2c047318e42200232bc7bf102519562f2877e8ca31e1c402463d96f606e45dc45e3896e12cc208c03d0fad0f262cb86248733154469c42d18aa206ca15ec06307a90aee1c683130749013e15d82bd00a2013c56342bd85762b740268ac88577011402380491745078602383ef0baa01c46d183ca835705f46ef41a988222f8a094c5b30b6a31b2064c51909523952057c0350222065c0d58532800300040578129019206a464881e10baa3a220f0c1e1178e09ee00080af019206a46488129041e08741cc8c0d186e1cac31f87c283c3178c15e827b000202bc06481a919220aec09480b30c622a9c02d83990e5a1cac6b2863f03d207ac1ab820f043a392c6068c3716b62f4c0fc82ab04760b440f04399879209ec094821d073230da2f1ce690192000409485d70b3617ea1e4c001015e03240d48c910252175c72e8e8716690af65f98001019204a42db8e7484fb016c67840c999760f7415d80c9057a09ee0948e5d166a00741e440c9825209ec2048c910e5618fc06482bb015e000412f827d181a13962ea81f8819304a42fc80c884f704a42fc85f707ba00042eb80af1cba2cd4637801f04f6087410b8c3717e616bc31e859707321cb46a18d65075e36940f5849109ca33621ccc2bb1cba2cd4741807085773a2c094423d81a60a9a094cccb197638ec094873283c7016c6df81548253332c05780b3000218c472e8b35154e00740948c9100920fc40f1805d181a079411e807083cb168c00e872d0e56359431f8d7d03d61de41ab822503c908f6057805b1cee2f1a0f1ce5d166a332c0948c9107e2172402480af03c62d6c15d8c0d047a1d443ab863f1b360bdc5e983cb00e612fc0ab811f0f422f1a0f1c0af1c960002094c0af0002017c09481e2857b397474a8b34825300042f080af00be1f8c72e8b35003a04a43ab82f700e63a0c61b820b181a09e6023806e8253000405785e100be1f8c72e8b35047a30341058c3702521cc465d825782f601ca094c20b186e02bc000805f0bc60b3c13d85e107b612fc72e8b350fba030c7008bc7036e01140b28128847b332c72e8b35003a35f411d823d0b4607ac00080af016618c4553804703ca1d8417b806e83cb172c023877903f60a641c081e083c7392c5ad41e1865a1dbc13641df8baa00746dd41a980be1e0a0aec01f02f6057470a41258036390c6d3879c815f02bc3998e5d166a095c637801f0ca22e04021806f0e5a350c05781a903c632ec55583ad075e05fc5e381b902ae35940928c0d154e07a40ef872f0e9a12b427d809703c1078e05786511cba2cd45c0804304ae31bc00f806f0e5618fc0928c0d03c607ec16781e51996168413c8e67063d09e605786511cba) (ReplayFast.packedGroup 6 0x2a04030803100762784500809914da10345438a9502e61e443cc873500e50266030800700620f1c0118217083d0186094806113c22a1c10c805680c3008c52e85a1000e0f740cd8197033a007c0308a6d002a2a1c0208063024a282c500816700e21cb46a183af0dde12447728aa480c317240118a5d003e001c1ee8dba80470094540802303f227c2011c0251502001c20a89e1150e026450081730046288c0ce819b1ada00642038a6d0092104c54a85c907ba0664038872b0c7e366c7738603097e282c0308a3517a60b3c109818f029d02660118a23007e00945408007150e104c54a819b032e1b2455284b11dc9008e0128a81000e10544f080190046280401e80251502001c20a89e10032104c54a8a8701321b245524099804628040128a81000e104c54a8a870336065c2588111057e015e3678a44804700945408007082a27842098a950b46101c53680490b922a1c1ee81911c861cac36486cf0d86366c5528a4515523b9c30184bf055e395c51a4007813222ec00389f900be014c0114007917602640038a0b00aa018c011c9e1018e29b2003c0cb14ba026400480251502001c01189e1003a006451189f10b862d82011c09900b229b40038115019629740128a810a4e14b40fc89f100ee008c5118219148a2a1c26f8168800f015c51a80cb14ba026402080251502064419a81970a3e06640fc89f1010606e441a81a3034206945008e910df6218c13d807713c2078c396872b0e36001c066826504c21e1440386e884f7066440c8163150d078e04c804100da059c543405791760264032805714da27841f8820f1529032e45d80cb13c20fec54340cb8132016453683e303c5026619a81970682032c54a827b13e2026452e8e2d11760ff44f0802f0062086c5008a23148a0b140d082b1107502660cd819d013200521a2cd3313f1026613d89f1033a066c6b68a23004600cc01e89e114020d142188d3313f2020c021816b034201b404c87370e5d0d1601989e1068a09ec19a819d033635b412e89f101962a540cb8841080a2a1a13dc0cb152a009454081f914ba38b401689e104f30ff445d41f9807211546e040cb804a2a046b08a6d1176031c10f89e0818f0fbc54340b787ca22ea012c19b033a00944f880c70072005405b80cb03c7087c54a40cb816e01545058057146a032c53683e91b26086c52240cb818e00944f88039016e016471640b7804a27c4063803903c627e405b8a230322278400e804304f609e451a81f900de3a042568aa101962a5213dc9e114da0fac05b8a23003a36ec2e485d503ea2a5213cc19b033a019400a420b881235d20f2c02d0151031e233851f0a62117c52e81e313f202dc511802513e2031c6e08239005a27841fb80430b5e00ac6d481e883c7078c699805d146a29b42ea80511a66014c4f083eb03321f8406141e3804a27c423380c7033a066402f82810179031e29881970a3e067405680a70072117a05bc02513e200dc0cb819d04a6029a012c0b713f2082c01280c7146900960f180250253085c54a40258252278400c804700de1cb46a181e3016e27e423385310a3e024c231819b033a17b40128a5d1ada359c02f842083c704a44f08019016e064451181e3152a100c2d18279146a011c2cf81e500dd09e605b89f9018f09d406341e383c607d61078a3483c7288c0fa8a5d03c6082e09481f98e7627820f1c12913c2011c00c80b713f201bc395863f1b3622ec0cc840914da2a1c2ea8bd31cd60f2c0fc82cf141612fc12f81e283eb04a44f0801907ee3a4c3cc820f0e6a09e451a4129816e27e40ce819919d502de05b89e10a4e14b4094805900aa29b450584df1c4a2a1a094c0b713c2119c298851f0126118c0cd8197033a21b452e843b122a005401781a1140102de05b804302522a84104820f14463bc454a412983ea291405b80190336065c0948209041e1e8c5118a950e5a168c6a18d6503d63a4c6d28027055229745528a01007a12c408841f5841602de51a80430106048455081290f4636b405b412987d6100c1fb8a6d152a2974065c6530b5502de0418043146a048455081f5141600643d1872d0e56350c6b28d9b000e2f3453680b71c0a2a5438d80cb043a28045228129042e288a094c4670a62147c04984631d26369452e8129007a39e205bc25f00320b3c16982d9148a09ec10e8a950426288c05b86431c3907d651a801900861cec3d1872d0e56350c6cd8bcd14da162431f81fb059e07d22c4c5890b96174c54a8aa90c6e10244058a5c8e77100454341f58e56366c02184670336149c28f8199179a29b403181550296136c00086b9148a15fc18e8ee28243099c2e787d0800f1cec31f81f5016a048400340b78806172c05b48e791ce244448281d111c5239e4738939039623ca473c1d7039a239a776c59d0be1031e0ce819900ba031a771c19703323bb40cb81991dc53bc620185a30b3d3bbe42d8845039a22ba776ceed106a07544244eed83b6073442f47438c7e366c5e9874307953bae0b384c303c13b8e76288b2917316ec01984151dc521b60cd819d00660052420c8b91082025c4364ee982e20ac44774d4f9a9e189a348c03b0d213b9e02483ca9dcb0b0c08842df85be1aca771c45307813b86024817b00e138b60cd819d00291d4e3a9806c9437175c716415b808a)))) (q (q (ReplayFast.packedGroup 6 0x15c470949918cfe2642372c60f0dc90ad61a782b4866b183c19a41af814606ba288cedb0f2507de5ef81f684c733a42888262937f38243378df0937b17946d047998a461e624b2c22506ae0cb2372c6810dc9258e7558edb021d1e463c889bf12ca18444e5479192c618343c84963937a258a708c55308ca38442314e578d5213b436a4e4b802600440604e11876612024e4c2ff05b9266e34289c89307266c708898293370c1c180899a9c870a941784e3f9d9a1ad2054c01301511c162b387049c7b0d6c2c44e2d823e2b52341c2a305e519f62e581fa8b1719f4341858a9c4b039434282b49c3b176c2cc4e11860625fa68ac3951a29353e3378ed30d6506fe15181be8657122424382a684830cac155824095ab0e1435587f3037909c62dc8d4e84df09c456a426b84de0ca41354e059a4631ba6f8c58d0d31378e2d986989bc3014c0604c3986de30e41d24ddd8cce1c5a6edc155030d3756004810a9b9f003c00480aa9b9b0dbc34985550df509d61dd81071a9905ce768827502e53706145870e9b23364455249bd8c2626f26ddc509099936a6118809d17c11fd61d98d4c8c4f16e4313477d8efa1fd2324c7230c91368e02980be9b2b16f431347058d561c126c9c4850aa60ecc25941438b26189a09ec143027a00526b5c5531ad535f600480c0987330e413042498ab60db41244d6d8cde34ac34b41ef8cae1322080c36d020207ba39bc59f06da065c2ad8e5b055e112c39b85269ac3159c35581bd09de120c08f8e1a8dd70b142e082c8848b0d7c1228df90dd5168e14e85a29a67156430d86fa84c70e04674877704c61d1a68dc571039109b61c4863504d934562b881470391344e2f286b29a231aa424184ed0246133267dc2930e1d33ae295851d0969336e286866d093d30e615f8eaa986f17b41114ba384a60b125b0c1371c952aae1c08cfa95530e441d240918a46026c0484aa5853a0bba550c1c500b633ba54ac36b020202840d64a878ff62a0667481bc829701540a54a6d805a020252ec80d037929162ec86b2946b17bc3264a23871231ba505c05502a128062778d1493f30d5437345118a221c02131c2630dfd27c609a818893db03fc16549eb861e00c20f7c1ef058918ce34985c8845308a4319826c93c30cec12e46f98c361be24aec51909bd24ce029805b030d245609c83cf09c51ece28c852908c91e1628b8dce845f1b7c117834a826304c43d940a5814a1e12420c12b194d0b6e242895684c70cac13182da8f2702ec3c9480b8cfe14046d14249820209220f3c1e70589201e6e682228fc31f4474e473b8cf61cea3eecdd50012374a3e8ccef010a1ada3d6c69705911e8e077810100291e6e76b81c48f3310ac35b433f867e0ccc1634793817200523c8c60f12b91e162ad81b48ecb023404284608e7703fc2e443ad8ab60db41d682af19c60a6c225873781de0052397cce30e5e06ca119c23306951cd61be837912651cbe01a80aa8ddf06cc67180351ba51ade0e28cef0ce7016c060465380720f12320c01302a118be32081ea8c0719d42cc45c9876612e20f4c55703d1168e1ca834a8b431da475d459f86da0eb22c4c60d1d1514c607b836d0369149e1b68ce28a2b0e245d140c98a520322092c3e30249033e2ea80ce8243012c09044e58b963bb226cc1971db912b61f78ee0892714dc73444598ac62aaa225c00b0c5d10de01e8de2837716fc0dd4419871237720c8c5610321082e2da820a8813121475943d986e630da0f1c56b03c506f61c281bc80a3014427243cb87f61bba1d7c5e109b106ae02a81aa875b155c3ee434587221ce219ac3551a210b8668d8d94857330e435e86c50d8630a2157c1970f590a6e0cc879a84f70d9c0d840e78572039a071c5bf01c509961b48e9884c3157475f423b882e376a10cc06507b100fe01f8df084230e4476641f98ade16020fac1b31db602aa0f4cce3036602146a941e387161c020efc36f01fe1a4c16441bf83fe37820dec5670ec906ee1de855b1d8d06961b88cda834727b44f58532832313a468a417382660e54177416986aa2092094c44b08b214ca092c01f0b42172409280710e5a1cac6a18d9b075e13b477341258b92007c2d0850109ee344c1d740e781a619ca071c03d1c79033e30186b7143903362dc8e3e8197072c0e98848818f0aa434d409980120f5a04ac0510421018601585af03d100a62d7802880af015c40f80e11075015e07280e3102d01061d18710806304ec0c440258396216a011c65d0b6218a2003c007004a2a0402089e1081e29b420c8a950b922a1c1ee819b0332008c3c98d9b0c061b0c5058aa90d9e015452282e10302052a011c007004a2a0402089e108322a54543802314ba00c451185af00560f740cd8197075e38442488a01005e042c0c180568083001c03380410046107c536803114460f740ef81f48083008c52e8031144600ac00383dd150e010474a804100c228040188a23004a2a04003840d152a2a1c0118a5d0b5e00ac1ee83490a62066c0c881970a4e14b40cc872d1a8635941d783ad03d635f4248853f09260aa41ab8111015e00244f8823b086e025c04a871b053634cc4fc88350132033c0dd8514813306f40df80e680c300945408007081a2a54543802314ba0f7409280418082010c1a240318046297400383dd004a) (q (ReplayFast.packedGroup 6 0x95614380c483e31b7c36e81f1148616dc70e41f19456001410a89cf04aa29342e983fd03e2178452482770ffe1676321864500e6291a13bc0470fb60bdc13b8177148107c636f86dd0b3207c42ce42558dba136c2f286b0800b085419e834305de085c00289cf1456290c50280470b96095452685f10d2228f435d87db05ee09dc0b38a408d771b743ff864300e61f9c35d8a468d2308544e7821714861b7436d86f514961a440f689928deb1b2452046918a4a147436f852f0692170c4de8a3f0d2227ec00d8eeb148117c61fe83f1147a28fc2f28f4084ab085400289cf1456011c50282171486383c3b082f704aa17ac35e8a4b0d2227ec00d87808b3b1b7436d86bd1326292a12ac217000a290c10a89cf051e0954523859d0bd71014520459d8b3a28ac5028e0f0c7e1f6435085cb0dea17c42f586bb8c8a2922002c0050d76283251bc66b0e21283610b8a038d8e2a1235dc6c5000901ce36f86db00e517ae36f8db680e709546ca4005842e0d0c19e82ef042a1b7400280731a26279a039c6df0a5e0d24292851d00e628cc5018a39008a05942f289bd1e8217045168a3704ee28c4528872c80e717ac2f28a9d141a388c0b2876105ee01cc2028a8e84ef0ff413b45eb808e1b7c36e8f410b3217042f58aaf0d761b74292852b0d6613822f5c5eb1412296c54d8165003e01c43968a8514a3350c1e545eb8bd61f5652d83fb150917ae20283fd14ad001610b8343067a0bbc10a85eb1e820f94002404f87e20ff45284005809e1b7400286b313cd001653280050fa9299636e86b3141900161698165000a1f0c7118a6a800b1b743af87611c020bdc0028071097e007c35d8a648fab1b747a445eb842a013c10b8343067a0bbc2e285eb146627345018a2f14720fc453a872b1b361f5253ac16507e201ca2f5c215042e17ac2ef8a9d13ce283453a83f11c4605943b082f700e517ae10b8343067a0bbc2f585250a563d5237aca2b140a28fc37a8a4c87cb29ec4ed8a6907ca295a53dca7b13a60fbc5284a7b87c20fec4ea4a458dba2912529ca5314ae0fd453d4f5589be1ad27a9ca4107da28fa557c6cb155d294e1fc83ff14a53d460d98f4f9d8a217c45981cd10913d3652786c515693cf679f8f3d14813d2e7a583e307da295a7a5ca6907f229427a4c6b314713d1e3628a749ba315fc6e84f458d8a1b0c5204f438b1a1ac27a0c6df0dba170c2cc4f3f8d9e1b0c5264f3d8d8a2a3a79dca6b14b60f944ef4d3f86d234fa79cc5bf19d93cde79b88df0c26231279bc6110c1e231a79ac36703593cce2b7839103893cc615882b3173d36d602980808bab17546da4f2f85663152719cd231c653cb6294851b096539de2b68c0c9bab154c2594d37802237521d8c02b1b4a34dc1d84e2f86c63c241d2479b87221e6a170c34f0c1e0b8269fc70b0ded33b62a58cec974315242bb8d3f17411d0676f86250dbe38ba24dc2991c5910d63f889f8864b13ec33f85450906158473b87cb0f9a19b43fe849b0dce1b8c19284350e811be61b487090df13cae17e839c9e53176c1e94f278a7a2112792c34f1e470c1c75f4f21844a372c20c4e55954e1a1c72a44cf8d4a133a688c5691a2118ce07f8632824b012409244ad803a12b2225c197089506fe18a81be9e3f0d9c554484181da210278ec54b03f10ebe03183ae9e37007403a48098ace20225f3c37f17cd3c6657a83f5163d3c5e1638e9105893c561af86e69e2716fc1e24f119cc621aa787c0e3067d3c360078009014d11762f4859886d711741b54235846a1822781cf0115ea3c0c58f436f86de1bea785c5631c653c2619c832f058d02ae009800d01553c1e2ae86fa819715cc06544639bda118a3f4c4890fd13c161fe8c4c8b4706642d147a38f46338a780cf0118b20f9463f4f0387c62c12780c3f107fa310277fc5390a6e2302772cee5109d385e6b383bd1b1216fc16541f58aba34c404281f48c5b16e470b862c9dfb16cc2db82c69df716d41e14ef99df223d427989aa9df313f427488f697ef171c1634819974e30ac16c8bf68197032c40c81d91069032e06581cf102d117e2ad845e9def12d425b86950781338618d80ff19c11fa614f87e8922f14ec29e8539122d02f6005800901793bd66398c9507e22c42779c0e3058d194e2dd83bc86d716ec32942a186d60a82485c35306a20d544854ef1916219fc45b4ed982fa0712411ced9107e0764411405d80b601745524ec59d8a076c0ea88349ddb14ec29c89429dcf16542c68696848b089433f861304893b9673188628f5b1eb40e981dd10ad1eb640c81d510451bae164866f0dd61eb2771c35106aa21e2770c56109913b76182889c8c83003c3204ec7802200240884ebf86fe33f463747679cce1d9c20c4dbb9b7634ba324c64910213aee20c8d230b113ace69186e89d330a644b2499b826e081417a49938b821a624c8c9911336264a4c8c681132110262ab84089d2b155c0d945bd8b7a07ca173c0a101ea06b206bc2e701ad35f60058d7c9d27004c00880bc8c07180c29940d781ae19dc15345119d5603a42888ed09d170c741d24e8199d21eba0d7c55b01ea06ba0dfc12d037d343e1aa82fd154e343c6cf4e798ef21b5a735c0c519b939a6106818c9b43048c56a4bdf8272014c0c6479b8ae21e6a052c37101491c161c287049397) (ReplayFast.packedGroup 6 0x1640028a2114861b7c292833d0db60d0c15982b1153627fc748817d14b6083450481c505de28cc16985cf143a1d6c6b280610472189c54b8bcf13de11740dc80bf13ed117649a860f126d0fc654283370a3a14ac22e817d13fe338c1f88a5b096a125c4c5445d94860cf41a18a09041a0bbc51982d31119094e53580051442290c19b851d068614ac542825302fa0b144ff8ce305620fc452d84b507c2125c4c343f193fe00145108347066e00cc45c82f9152e11544f7825d034208fc4844253950a29ac0028a2114860cdc292833d068614ac50484df031222ec26183e1041a296c1778a331d220b4c1638a9b056625f2020c1670082059c1d1825287970e8c3ec42f98a3a14ac66040c783d6124406341f18bb6193c31d82870e2107860f0896e83531764358416782ce06a454f416782ce07c44f4416782ce29dc176c3f11175059e0b38a9283e3086c17641a9843a0bb20b3c167156a149419e83430a5607c453383cb141e1384262821914760be416c899d07f20fec54f81a913d10f2e0b38ab50d863a3454f41f182ce07c42ed83cb156907c60b38ab503e20f2e3618a9e83e31b7c36e85b50b31059e45d8167153e2a4c2f2871d0dbe1b7402c859913d216d41fd8a6682cf17940b3877f13d1059e31b8a0f05da2a4c0028a29003a01140b3840500e21cac31f81f1002e28ec167867c85db0bb452783cb148a2ad43638a9285db0bb41e5c45d15250bb64d982ed14ee016c5278005145213bc4f4801d0b6616d45598a671b4a1d5c3cb83cb15250bb64d982ed041e2a7a176c3c713661b74292833d068614ac17687c905e50bb64d982ed1e9926ce1678a4f000a28a427789e9067a0d0c51d82f105de18dc53b8bd30ec20bdc2568a9289df293c10f84ef153d23e6017805502fa0202277c6cf152510fe24284b2887b3be4277443b887610f45a38439168110f621e843f189910ee64b8b530876316a277c9ad136613bc47c4a8f81ee377a53ac6a517cd1ea63da87a894e319fc2a088088487024c1214a6f88de20bc20c4a6590261eac278857694930e345244a51861a35ca526c5630831292e417874c94930c347474a4789d220ba51cc3891e4128ae69784f115b928360c084e2940b184428a4a039a46398a4fdc3950389279e7598cf293ab3b0c62b404f809e3cea4e9c61b1cc9273618683a4890319a424045438a8626f63428d168c3b1c2430e8d44836b0dd40da49b98d4a34740f1499386b63242424c29d061a0e34177482f9b0215da3ffc56d09b909de5448277152d1fae14c8da08fb715b426f474587221d123ecc6db0e211e062b787438aa2160237ac3971d991b2e28b8ce28d77173c50e46919e020fbc20283fb188519661f083ed15ed18e61fc8b068be31b8438745eb872e07122f0c58d0b2618a22efc35f0c1e14ec37445d392c238fa2e1c5b90dda37aa2e0c4b519b212da2cec59d0b82170c1ff8bb103722dc22e1cbaf03722dba2e0c3e707d218f22cec59d03722dd45b983ed16d916765da8bad07da2eca272c54f1a7d117652786cf153d10de36581fb15190f76292852b09ba27344f389d513b60b54260899c85bf2a6c52186cd150909de3678a4684af1b1c54e42538a4a14746e842138bae17645568a8b0d8e2922020c6db0cd6010200dc5d9003507ee36486cf149507c636e85e705bd078631a89b8809f013c4ea83e313a50496411882f1166075c424409587fe0f9c53540738dbe178432c863880df095c37a8a4a80b71b7c36e845c800b08241098004802f1b746894005842e01cc09280050dbe1b7400b805b0b32170454d806f09b61ac2037c6c11539016e10b8073002e3d04519821514d63cec272801b8dba1ac435984bf059e09da00bc1f100e6085c5198047024a00142e2858d09ca17942ef8a6b1532005c35a82cf03f61d8417b801b13de0064535806f003f0fbc542401b953229ac10a803704a607cc00d89f7012a0f741f58f3b1d0a29fa00dc253006e0cdc28e805b010a1e8c6f64017897e2a140bd83ef03c2025400b801f0032006c4fb8a5b13de27fc02d8253086e37b2272c073042e0494258ca03153909de3f585d483e301cc10a821713bd05c636f86dd1c3901ce03981250dba1b6c36786cb151a170434b8993058633aa039c12500e607c40b882578d9e1b2c546417182e212c412b417182e21b3c518417182e20fc40248f410b8a1b3c36289fd151e006c03887430e55095e2e186dd0db61a5a0b8c17b02e227f20f8c125042a1b3c4ed40738b86085409286df0a5e0d24292851d00e627544de86c513cd01ce0f8825714de01cc3308a7684af07c409285c30dbe14bc1a485250a3a26f412b80730cc23d3212bc6c5000107c609281f10a4a170c28e86df0a5e0d244de86c51e7e2a3a0f8c12503e228bc13b87db05ee29a4202825684ef13942028a6883e33d04321807303e229bc3228a710bbe3d1a0f8cf410b861b7c29783490a4a14744de85e10d8a2ab43228000824b08544e78a2b024a28f47a081f1147e176c2f08a43149216747a085db148609dc3ed82f7148210146dc42779e82176c52185eb04ed07c60f88217148507c60928a3d1e8208544e78a2b07e207c413b8e270fb109de2728a4700e6198452741f18c8601cc52386451492177c7a28a4c824b07c451f8217148608544e781251481))) (q (ReplayFast.packedGroup 6 0x12862508509094525be2228e4f1ae124de28485070d4a13223f2c6170b31193632687e519e5042e2a786fa815300d4054810a926b15bc09e81c491cb14ec472874c83eb0dd40fa4909898a13045d248ef802a0424087809b1d2923b61b881b291732e945d584c1174d01360268e288fb3145c0e247d588f216123dfc38919ed1e8e29084ba8f2f15446fe47579e123b64165465d8cce19747324753844a09b2395cc5713aa32941fe8b1c8e3b14ec56e8aa68dcb15446e1866b0f011ae62b686b91bf91b2e0b487fb19d238ea360c7bf1c051ae633585808d63152c2b78cbb1e3919f61838dbe8ab3156437d42e98d4a31bc27b8e7885c70ba4171834a8c531b2c0e240cd8dda03322d6c5970c5112b62d6801d095a0acc66b467980120f5233bc0890892361232cc53b0d021fc4697464f86ea3c1a2a1c3130d690036006800902a1133e2b384ce81cb03942a1449b87de196217fc2ff0935032629080c8889f0e34528443f8a9610fa04ac44f01290eb672d83ac8c770db43d1452d86ae1b92120c3210481032629680c88c5f0a9433c40a581f20292313c4890969098e3538262856b0bf414c82b48bab060427045d188f2370a21ac5410cfe13b421a41b58aba06d22d5c5ab02de05dc0bc8ac08b5716ac576816d158516ae0ba816b1711144e0ba815f174d13be2a68be2896311cc2c2449785322722248c8bb08c711bc467445d88ba309435f8c3488bb1b043638cb8886f3cdc43788770c1a21e21f8c65915e10e0e09183010d520e0c68442c9853a0c3c16443e58882144c24e43dd872e1ce217ccce5052907861cb81e085370c2c1a88ebe84fb1a1440442538b661dd2109c3670aa20b441098ce283d333bc55081e884273ccc0bd834483e315bc14d41e18ade1ce413e81c48347176433b85988087010c0ba806c80fb01f403c801482f7021401a827c82e333bc19781b282cf153c2b7837519c60b4476d8739038a021413e416580be0f520aec043003201b2067c56d0f89031e01c836b078a16fc37d40958c020224217407387ae164c21740418906009e2a08e54803f00cc1df401b803e006c020802700c31b74292852b0f923cf2013cd5b003f006c2f68041000a088c0b380410036009c45d8293051e0a243358661066e149419e851d14a600cc2bf806119de3d3c0d98ce31d22007c04081b101d23b2c6c440618a3a14942bf8033066e0cf4029806111f207146eb8f5080c314bc19b851d19c6118c17c401f80b2007a014c65509bd005e292852b002e3d52013c01b0082001419b851d0db60d0c2958029004e23e41628f3d008b1a6c6f484b4804f011436f852f0a4a0cf428e86db068614ac1778073148228c450382d31c461d6c6b2802713fa3a4452b80610472189c5448bcf0346071445d845d1e9606e402c80bf13e901ce1a180050dba0cdc36d86cf00e60b146f3800506860cdc162851d0db614ac25a869a80e73a4451e805b87f222ea022c00514261b3c50f4029808201bc00d401f886e3d4a00dc01f043e007c0b380410036276c4e78667000a1b7419b833d0db60d0c107802913ca378c67f82c50bb2176c74882f114f60f72014c9db0d9a273a00dc01f0082083c0028029143e016c022801b1449016e00283fb07de285450c804f8b6a05c200dc0051422011c509852f0a4a1474295815d142a16d40b88a170ba2006c5134029805222ea022c01f02ce199c02086db19fe1c44109828703c100a600f8041041e001436e83370db60d0c01483e5008a3a441628de2808b00740228a41151a29a46d2804902ea1d4a022c01d07de29cc51f8a2f1b4a05ec02387528053007c0b38041041e199c00286df066e1b6c1a185db19fe0b1c38885ab03e20a1c01482cd009e0fec5318a61145a01144f9404f951a28c454589f5008b0acc133887a8053290451e83fb139d007e00280410052088c45d89df009e007c3ea805b148628240b28045000a288400e85bf153601c63a98da4809f290c02786370961013e0028a2113be007452186db14d6012400f804f02ae01c43968d431aca369454d807314b616bc0638e4680e7001436e83370db60d0c74885bf058a1a62027c01f13be01cc027401f94d6007c4ef4073800a28845218337068601cc74882c715360acc477817b150901ce0028a2114860cdc1a182c51dd227fa027c04f117500a60208073012a08340028a21148628cc6cb800d005e00cc4ff8a5b00521d4431f8d9b019e282c25884bf0c6e29ac54283e10ba9033e519833d06860b3c1788bd30c6e29aa04ac005144201045218337067a0d0c504809505520b1c1628e9114b608342d7802b05de28cc02681eb0ea218fc35c87c3153a005c5354095941201cc0028a210082290c04a82b305622a6c4ff8e91005e296c1068a33010201645358a8507c2033a04ac073008208345048a43067a0d0c1778a3305a60584476407382ce01040398a7f000a288452183370a4a0cf428e834304a605f416289ff150a15fc15885751312025431b8a9d041a28cc17882d512fd094e29288bb02ce01040398a7f000a288452183370a3a0d0c1298a5b150a15fc0c485751d220b1c54d82b3112d094e53f83f3150901ce0028a2114860cdc1a1866b04a601cc54c849107e20b1c1628e9102fa083452d8a09146616bc01585cf0c5e2872248c0731532) (q (ReplayFast.packedGroup 6 0x261a535c46d10611fce1c287f294d30e4c5344a21863629aa251c12f14410e061c684a2819314ac06442638702098a1d6c197075921be04a886e92273b5c0e1490b91e6074c49c442d8a06292a11ac8cf0c6a220a0f9c8bf0c2621c20dac42d046900de0f9803b006e06d20a9c90b1226054a5f9c5db09b92f4e1c28bd297cf0ae46584be3871a27325f0c03307892f7652688ce97a70e2443e4bc791be33d44314bb58d5a390a5d7c9330bf52dce5b984e297570c4c17a4ba79aa2063a5d2c6eb14912e8e28b8e209703171c7874b758b2234aa5b9c48b0d652d762428b6d16ba02025b6c033005e12d25aec05500b23032317c48b0c5d2d066ad865505e918be356862e808b011425b47e789c6122c3f34b1d831e038c20f4ac980663c4a561ce8d09b92b062c68e38956b066c6ae4365974606b205ece93017a043a125c00506ca092c74f491386b60d6448943f9880a0fe45794a938bb2382244fc89f08d2228234ac6951525018e24284dd00c6384a559c5db09c527be09a857113de37ea3ebc0330fad22561aa8353109908b6019803d030d037e116809f0029015e02b88471056037c44a4aaf919e11b445f4aad8d02224a550c30b1db9186630c89858006193a0a0c149028200524c0cdf7130a19fc4c04a999532102254fc5191ce52a6666c82da82d3217442b816910c518962c685d9078a107a116c22d002908be1178624951f026c5474a9580e614ca549c3b91ba908b61168be0951f028476b47a782721e9a530c09b14c12a3609c84df00b2061a2c9c42f0b2e164c359413f8ae20e5c67781c5027e1e4a545cbc7108d1ed6472883c8be315cc2f8449389f6124a3d3c12f0029124e23685390cfe18346ce8801100620143da87a70f5615dc287850d088639f42494a7f8cfe0c145644a7b90c2074c4184a778a0620ba539c85103a62072477c85b11db074c414488f904e074c42c47bf903e074c4294095851a02523a6c46d119d0ade3a686a706021e72142c12f01d2062211ec09b002a04e403b81848457005403e8eb0812b0254457817b83aa216a092c3cf09bd02560cc85711daa04941b88ce5012a0e5c1158cef038a02e40bd8ed701422a540d688ed0076147412e834b050a2e0411e4095824a02542b88a190722071409f8745042215cc44782b70f7d223e1c88aa106e203043e8800b11de3cd215bc5710722071409f8aa103322a5411687d11a723cd428e82b68f7f2fcc78f4095812a19c6457862183ba20a204ac1251d9e02cc766833909b23b542b8828f0ae6339438b8a73111e0bec18d80950ac61a9c3a6880f102a1c843c78dab0daa13ec45888850f7e235204ac1990aba34c47328261012a1884338488f99ca29cc535888e94e7158c77f88a510fa22a445084fb149a11b44174a6b86e22a3a447c3d90d3636ac61d83030602223a092ca6b072e3b342b98283024929ae1468a6a8fe71a9c3f9874c94d7208c76780b31daa16b441c883f107a0c0c3a68563102a1e3c3df828f10951efe31a87bf1b3d16b60ed88ae854b195470941a9854a06a2238c0e7047a193c2c885ac8027004c069847094d307fc18a8e4294cf3aa42c246d989fe1a1436c4167872e059a531cd410481298605080148ceb19d47294a4b8ac6292a048c39704560dc4173862914221e4c098809119dd18a609580e90c51296e2c88bdc94af15342bc847313ed294e02a81548c9b18d43264a51865e1f42173c37105cd293e6fc87c6948b028c69d4a419a462a9a50ac09b14290946125825106951efe19187be947f1b746bb41e18aa2078251ec0b3022a2fa251dc371072928d620984b2946717346c487d294631e4c6d44a2f9a760abc6e4809d027a2842516c3090cb105ce14e81728cfb1a0433e4935812e2d721eec39707ba07140958792872b15441688ce3006a0e523b3c60f0ecd0e561ca8935010a1ce20bdceab02f634c230ec55d0c3928a64128d230e99289e2378a34943f1c2c61c4a178b7e0ef2509c3910ae2285c3a2478b835e02740518131142507262b88ed703910ad63c582b48913148424480fd0f2633ba50ec455141d06ee1ba8a1f037628740da4a2182722882512c079144334c4051c09d01460052499c5b30b62193a26cc1b1065e3b32078c0f11d5505c60428187126600b400a40f18ae21214078810302e2136476b8015079e14220b8c571090a155c0cb81c319de05c476b833d1c6d287e01e8e910f6e193a50ec36b0c9d28662b88745072234c47558a1782f60712077c48d027e03bc6c64a1582621f62509c933038128461cb879303811ea635287a883d30d9c1c881e8941f0dd42ae80c7036a00f407183c50b76193a3ecc3910fb236c23d4c3090da912762f786d0888311043d4849c9413153423b857e824f0b640934a078a9e1c2c2c049ff8ada384a4fecd51002a0eec25a49f7803614ca4fac3d307aa163400483c093e70f0421f49ef89be27a62f282cc83c30dc43a5809b19c602840f049d58a9e27524f2c3bf077a002473849d58e0e16024e7c58f085d272633d864e8cf319e41df49b39bfa37942c24987876e3ada0f7c6a503de31ba38cc719130d160e2b785510b052676385854f03f1262e23c8dfc931304146764987901a31ba4bfc09d0146016400a497d8a9a355a49bc9370f7a203c70145098ae23032251c3631b65) (ReplayFast.packedGroup 6 0x92c47b41ad835a075445741ad8e0a1324441805d035a167c76241ad83b618cc2318eed120a07a442c809506da03dc0d6809310ba091442746339292118e31984628e0b017449c46339d5a07a2293c1cf03aa2442264c05d0859118e0ed8904885b1eb472d8ec4884f203c3de8d1085af14ec2ef846f15b90946686851d01ee065c18c8363071a0a741288e4884db0c3c09d86af05ea17a4271426b905e06f202ec05d110508a62788a4a844f16546f8405d80ba224a0ecc0dd1a9906ce40f81d91075028616b826880bb017405081b3115e0e44750853d032615cc149870f0422232c27885611446204c3d5857710221dc440787bd0d4a0e242488463155e18cc21888cf046a232424187e30e32132408a8daf016609b41358229044e2f34213879e836722bc42283911a1a145c3f0405d8d5202844148845036622bc43d86f90b3e286439b88cb00ba10b2281c3051c2906ce0d988f3036624442b18527116e140c2cf8ed5116229fc44e452790f6156c1c488cb116e167c29388b101ba29c2216c23511461c1446441b386c61df4413842d0366238a413c8cb11c6167c4808389105620cc41385a1064a206c1488a6a9203167c46583890ab6149c06e890114e2240a509c1b308591df61b1887b108a167c2ad8db103660374465838911a229c4464405d87220c3402e8ec88367156c6d88a1303651aa60ec8828886b0c0c21a464b8ac618d4308864a8143028444944358d5210d2050c0a10c423ab4690419190f620a2050cd2106da1df404a88cb0c4206c4050830f11a20d540c8477d86da3b8c3108e5b1d3a06c468685171a0223443be8ecf0322232a3becd7d1ba506463658ebf060622920c2c6ab037a195c0c840a181ee3a7429380a10136145c09881c31bc20612158c357034e0ac412346d58d021b543f687ef0f721ff46dd438387061df472b49fd8aa627f2341c12d0d052e2e1fc8c3a81b70cc406d4af795de05ac5c543f995ee0fe45164af787e60ffc2008af696272c4c77a83ed160530ee78c8b10955700f41e0476b932230ea382c76b0cae1c12084c00902110afe0c682bf030d1dae2b3876a94e7120c27684c885470a8c0768ca6922715c44894729871629ca1b2c48306c91c9e190872881cb03943938aaa806f0dd42ae8e75006d32964f78ece98731a943ce8a22930f00546a8898695570d6471240eb81d603ec00a48d98aba343472f8e6511b2098253dc56d140d29de2b386a51cb234f44124a3d871629c2501c68106b61b023ddc5670d4a1eec72c47898d4a32aa2d0ca0318dd0c8e3098e630b42200a131c2630f110b761818aab102a1e3c4088771101e1dec3538d9f06460c841368a3d05b9127670186a509ea203c390849c94e714fc13e4333866608c4397471989061c62516cc4f192a0fec58943f19e061a441f84a018846176c20e49cd8d52196243dc24b117d0d960de811f06c920c62798a2c8f7f0d8c4e647878fee09a23b5c11f0d562802219c7fb086620023a6c30d1c9118c608f811d10a90b8e118883084970774125424184822592125c8af14f6092c2ae86db0a7207a446584f306ce065c2b1887b1a6207d4397808705261dac1c88daf155e1904171874d0aee09fc3e586311d011dae0f488cb03a60a4c698855d06ce1cbc04380930db613cc0cb8861109e11b4308878710261dac0de8855070229dc3df487b83d2232c30e8aaf05061d362b185390aee1f2c674887a849707a4465824b14e613cc2b1874d187129ce14581e9119621ec40687fd194921ee5118882849707a44658a7309e6158c29c829110f61d342bb828304952f760de83658d56386a125c59f06ce065c3e587cd19d219b40de8ab5061a0a7478f836504960374163867b1d7a221452688d490f707a4465829109e6158c29c874d0aee0a0c3e58ce910f6222c52688de90f71f343fe87cb19d22f744448e3d10f52ad64cf8a4d10f929ce0e984f30ac6218c55a8ee5109e1fec6c58ce908da21841458a2314e52ad629c81d309e6158c55a857708da0a4443047d981ba04543ec4ca591a2398c4384ab58f9633a4511828310a129ee0ec8844899b1aa42664985849e261253bc35719ce31ba516c6a5145910b6143842c88b30d7c51441e9905207740f4435186a20d3c43341e9812a23bc2b881d91daa22bc4228a1903d21162487c47f195123f6493861312a523ae0ff8222911f3c4445b4831872636ca3a2c835012e213a338c49310e513f6308846d0f0e1dac733442d885a19c444788fd1daa15c42b181d91086228450c81e9118e230427e8a7e885b10b465c867114e623ac2b88ca5012a158c65d8865143207a4445888509fa362a216ccb90ce210b44878745016602544188a4d10221dc43a9881a921f158c2168cb9012a206c4878a7a885b19c465c842d14ee0e242b18a19012a10dc74d88ce8f0f14e43d587871cfd29de2b181d31972025453d890f109d241e75586db06ce065c1c68381156a258a216ccb9085a158c04a881b121e20c2216c1d903a6241c76a842c921f11b4502442d8a722464487846d0859241e29c890708da29342b18a769977076441c4cb9852619c222cc8d11192228c0f984588dfb158c41786fc994b11b44444c9188d222ea62bc3891d3130e64388d8b11a13096612842e986b18343088928984b181c1a549878aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa0e9ca810e9106b66a887f4817702ec05081ad107502ee05080bb0cf6074a127c52113f9074e41d86ab037a0c04278879c81771b6c25f82cf0d6a036c2a98199014202ec02e81d3049e0e441b48daf0d56071437d8e4b0a42185c1d5834b054e165471a84b30766114c2488249976e32742618c7c83bb154c00580fd07761e8c35b40bb8aa615cc1cb81d3038a070429080bb0172354425d83bb0f26210419886f7050e1c5a0e9c115107604c618082990fe5036e46481dd01b6017409881d3119608441b241d3890613a402e856311a229d41ad8a77004e1f64457413183ba04c40fa8ecf11963b4475580dd01b6017429b835d03a5036e09886f51196036c2748563049629d4457824905162aba124c4e90491036e0ee86f51196120c27481310ac614dc0508eab1db6283c288835f01b61ec4336811502fa33a43dc87cd099615dc1e38467083a18e2098c1dd055a04ac108813100ba0d9605085730d361c4c27d868519850ab609881dd025601742ad8537119613a424182ad1b620374013829712e90ab61b280a10d3613a42b98713130225ac2168ab10712288c61c82ad12b22594406436589d20d92124c563049104c60ee83ad1196084445781dd075a232c76683771d9e06bc698809d02623aac07480a3025601741a7805f17be138c17d86a119fa3c2a216c5370d0a20241c4896a875b3aac06e812b00ba14dc14b888286bb0d7440643658ac629d2095c1af01b604ac518813081b70e5c50881c501d218a429080da86bf0e5c0cc86db1d561574288837501ba1cbc24f82310cf60d2c130864f0cc211c21aec66d13790cb61b482ba85c70c5475a41dd9192028442285ad05c607742d682111196017407288a285c7211414385ac85af084446541dd9da20c4c09981dc830b13c40c24297871209f2127cf251221092e050889284931c744684245921a1ed442641dd9afa392c0888188835b23944264185860227320b9c30118710106274804081cb0a6418080e481df315c52e40a1814214f429b853902e603bc43d88e10b3e23fa077c173035a03ba0b9c0a10a6a343479340a1814205cc0c880ef9046167c154811f0f5a15cc1d6844b01de09242af801101763b244658a11022a061421e88f3113a0d94458418583ba093c415417382e60aa40c2828900b9077e0e286710e0905ce0508295014215cc38b81731d5a396c3158aaf08fe10dc6544185830a216a0b9c0a11d8a077c187817283cf13c466241df81423b141cb8ecd0d6a232c2b98717105a1a9466240a1814206b61548287023d02861b182a9063206b4050805d15520a2c2f841d3837a228a050c0a101ee3cd40498e5b0b3e06b41b18185050e220c1498633124e248c249891e81430a4c0c282a90ae606b4370828703ce13c4441856306c6218438782bb109e0b5c05088bb19c221720d6c319055215cc0d68ead03a601746e08f1e83a706b40c28ead10c506b6154824503a60d8c0c282a910c606b414587090df2079c15d80ad097e1ad441a88590d4a24d20d6c18510c206b418c856310ba077c14b8835050e064c1ae8a39110506b60c288610ac613ec0d688cb09060a1c441822501420b3c3528389083218d4537880f10221ef43b887871dc10286112883510aa2f4c0c9835d0d4a1c0431a8a39101e20443de8771014239620d6c2a9097e0a1c0d641d38552074c122c28700b9074e0c2884e836f1fc478a4185865a167c0db8185085a0b8c0ea81d3049623a447888fb11ea07a41af82450cfe1b02125c32d030a0b8c07b859f03aa0aa445b88b110d60d7c514867f113a1b04080824a865b149c0c2c2e3030a167c0e982a90ae60cb408f863b1066206c4158459104118ee1c786910f7d0cb61548573050e079c25f82930659177e43488ab0b422282196c1b7050e03dc79a8e5b0fba0d8c387862b086e0aec5c1863b179106160db80cb06c60b8c0e782a906320a1c44181e7070e0654426883718de0d7c112880d065a1b0414b867b0cfe2a2a091c12303090b8e4768ead0bbd04061b6831b02020014724410186360db414e81bf05c62d8408080148e8f00e466c46919b821c4a273c29d16c203ac171c19d05c5117e22f8ba309cd18ee74e8e5b0156373c0aa4639837a227a24dc6b50f11112e2ad844b0c750fc678183f10d22126c31c471987d631fa382c1c1038a37b43c246718f0a00e45d1464b9766131c63944f396e6137a13ac75d03f90726242827481df0e5c07782490f2636a40e4411f83ce220c02e811e849f0614410411f90521eb414985730f5a0d8c08f838d061a0e9438781d310f6032c2cf89071a763aac1c4885d049e037429b89c91011047e25f86b5029e13cc0e988550d4a047c5e04463877612ea123c36317c5079e46581ad835a220c02e846305261c140e78387032a10c40f4831906c602543258ead04f603dc74e8093048e237c0f38876848f02541c381cf048e192e425864b106d079e11281e6848f025446882470ce11c1604a886108da158c502884e8c67091c43041e79cc60d7c30981e6899317e42104463835a118c26481cf0c66210c18c83631d5a09ec07b88c1118e21bc1af8a2911420a7409d8ba48c67396c2efc1cf10891326476846380ba216a123c225149e177a0f3c7fb10061d1c3b4829703ce091a0d6c1ad1195092e0d689a4848b) (q (ReplayFast.packedGroup 6 0x23ba009c38d06ea3aac69886db12c6241c4c2801284970a3403e423386ce28ba118c28300f9073e10881ce8453075442941e983d2025403e4205933e094444c4203852201f20f9c135030d079e1aa8d488117022c4fe41d989da29d20e9c30f09cd04b61a7812c820303dc08041cf86ce284a0cdc5670fc5047e154811e8327055c43d413188a225ba009c19b002502e62f2862480fb02e403e8131039e24820b8c5c90fea121c34c40b98172073c098c19302e209ec42240b983b201f40c9817104f602e418e8131050e2142098c1d3044a293431a8389101e20443de87710e4609a451388bb00fe063408a813110aa04ec46584f10fee133a0d6c45d000105c643888c903b2079c12580a102e215cc27d86870d3606b20f3c17111a1077620c888082e307640b840ef827603ba0b8c19302e214dc03e80a103ba3aac06e885b1126079c27d8685063a01fc1438889070e0adc40488a905ca232a0f3c0a1032605c40ee807d1d560374698809310b6224c1ab80e91db614dc0f3831d00fe13ec342838b056e2024465822b031a027409d88a109fa21f20f3c287032505c645d8193052605c20efc7210db105c60b884fb014236ac34d8573035b1c3c66141718326077403e80a105263aac06e8d31012605c427d853703be079c24884fb0aca3aac06e8d31012605c407485370aee1f2c3e687cf19d219b439089bd119606b446280a30946078c525831d0d423b044cf41ad8d0a3aac06e8d31012605c429b85ef0db21b4417d83010d4207cc0d68287110107ce75580e91a62028c25182871d822ad20f3c899112211bc2b285770f9633a475580e91a62028c70181ad03c6292c46588830d42223425182051755077e27d853710c20a1c0d6885083bb01f442281cf10b50766149819283a721840e7884a8383304c6148499171106b62b18a6f1175069e18087ea8327064c45741a38d0a0c041c1419383aa01f442d41858276341a0b8c53908d20ea427c81710f9a15dc287850d088105c63d2866d07c9054e15a812d86f23caa095c31511d5036e09682a2817301f405c408b833a022a05cc0a1125d02c6088819b1c9d022e2a98533085627f203ec07d05ae02c406d807d1196136404589170142054c2b881351c261a842b18ecd06ee2344380880d0ffa07cc374408b81b601f4465808b0163036c03e80a10ae6232c76780b1017612142b8813509be27bc02f80c10172364c215808504e2384205cc0b1090a15c409a84df0aa627bc02f80c1076611d43b240b1890a15c409a84df072e02c44f7805f017206b205dc4850ae204d426f8e130bca066436d8d6b0852363c6c98dd513de04a468d832f0ab1022e2b881351c26121426f81990db615542d2808b1a2a0a8c4f7805f011a261a045c571026a384c0cc848509be155436d85a50bca1acc2cb842f011a3b3a03ec08b01b601f40d8833110820cbc07c8b3b04f6397c125812b022a04cc05d837f0bbe0a6417e8ad4825705c40e040bb915a223c543889c8117036c03e81b10662210459d832f01f21e2a03ec871108a01f405d80ad1a8e22fc04b808b02660c4c64880ef80fe0632045c4bf0d6a13c43528b5680fb01f4077808b0a7a04ac0c2856109e228ac525887910d21c2419640ef817602b403e856101b6022c29e812b030a03bc51588d081df064c2aa828b0e120da46a282bb0cc603bc04b8b4e825716b4045c0bb00fa158406d808b030a068c48b812a834712fc2aa870906d2351415d86630935022e045883e81df22840778880830b0a2c02e40bb80fa028479380bb10ce20dc0c286f910f234bc3fd8ce914460a1c432418583b621aa05dcf2701b6154c03e80bb07221be40d18467108a234412584f10d4a061469786590ff6200c4028ce90ed21c946378a230652228c0998d010546077c291860b0562024c23083bb1422220a0d1c0a101b601f479380bb0df215840d181a714561be42b084f10aee1f2c6748a230516222a0d3c5530ac20174114889b09e222345d081331a0219ec1518a110a4203f423141a39e4e158441d812b9456213205dc8af0142076c792883a81173c9c2b0837f14ca31ba03ec08b01b609ec2b98e5f0e2a01f446780db1cbe10dc3158573117e11b4487408b80fa02b44228d47119e21c403e8aaf117e15cc23f80970c222d2c2f085ff169a021e143823480fb036c03e827b02560a5203ecd470722211429e84bf01b60664050857300fa04cc6808ed10a4614941438d7d1bda38442de824d010e0c4c3878a5b1d160cc41798e3105dd021e18983690c3e185c1a58a3f0b32080c17a86a10346088c03f849109e208d437e407d914602ec29e82cf01b6154c05081db115e0e4413583b311260d6403e879901160ab404381d304e2119404987d1034e14840ec408790820e443cc855303321b6c1b48e8b06961bb42328f0d0fa2021c127408b87221e6414c80db07660b3c25f86b50aa60664050857303ba12cc290852b0656071435b8cef0fa204540458e11069616f41d086ab15aa337c1598bf480fb028405d82cf01b609ac1d981db115e0e442b982a7055a079c03e870e83cf12fc16786b50d56079a03ec0db108209ac29e81db115e0e440cc86db06d21a243478233069608c403e8a0108ce08a2156c32b01ce3532153c3b30aa6172424484b284d714f42b0849109e2) (ReplayFast.packedGroup 6 0x1a6c388898106b625842a88091012a24fc49d891d0d4a009c2768541104a183c0db80dd10063cc43e98769048502560ca8095135d065624e8a03117615042a284b1134102461ad837119ca338c06e8027127602444d040a58aa2397c07c87110b02148425a89570b7e37a45348698806f3c9401b8e5f135100de052807d032a26c401b8d30832b029434284ed032a34c403e8037806e017425f81bf062a068c051807716c2266c0d4812a834701740ff81bf1d560dd436d839312c2154425f81970dde0ccc3978a0f11b209fc51f80890f2a123c29982e3075e15e40d58d27083a35d409541958e221a6c66140a58502017203ec0a500f905ee180868509da159c56340a5814a05ce143805c814b3c94020405d814a3abc02e8892827b2a1c3734137802622cc461832310e90296441805d014a04f43708137072201f467d8ea0826f01740528173026e04f2050c59f002622cc05088d2827b004c02e813c82e7004c68085171a1a2632052c01300ba02940b9827b11a60294009885f114e109c6d3417382e604de09b80a10081029602e81730dc202941b38cfb0575029602e817300fa0db407b82c9014a19ec1c48541008238144fc4173802604f603e8ead11b904de03e80a58026167c46940a1802610d4453407d8026225a02ec05d026e029202ec05d0142084c03e813d01f2268a03ec05d0142029403e813d8aa215bc3e98a5119c504de1ad8f228143004c4438f2501420a4c0204123954e234a050c0a502460dec050412380260294370805d097e1c3c46d88b31e3e18d435285431cd5047e00989c4814b004c02e811f1116221c72f8213110a029443f411f9e4a0174065821312c2227445b8e5f11621a1427681728197004c46640a58ace076202ecf2500b9028600988db060e0cd433e899310ea151446980a511850176457829300b902562a08a0281231514360407d81ba009a02ec05d00fa215c428886104f621742b38a41083101f603e805d012221fc13d876f110a037451e409180fa017404883990ede024c06e827b0ad20254672835b004e23543b38872812b0d6c01388d51d762302048c07d00ba0d6c45a80911162355459d886b012608943b6852c8123150445a85511a5e009c40180dd0ed21f4c671809306e221ac11287c680fb004c4b9807d00b9009e24184ed004d01f6009835b0dc222cc13d88d309062a9c2768803004e1da406e8f351b62024c2ad828d0f22399c43a405d9e4a0174149805d04f601f42ad8d3b035e36c404e80e9002a0254065809112f224b40d18969026e31b2048c38900ba01f404a80cb0ab636c406e8d3b0126339413d85670122254c4a780a11251024604a805d00fa032c69d809319ca09ec0ca85670552235c46f8879178e0d5c4068dab09da0242065c70b14cd0256009805d00fa237400981af0ab636c40748d3b013a0054672827b055200dc04a897b125625dc35284ed0d0a068c701849d12ce203c4b883130e4228941008c370da1025600983890ab636c406e8d3b0126339413d8567012a25344a8892501431064276868504fa0d5c4068c390a16298c51c4095832a004c2b388d311b621d420c835709da1a1440680919472298c61c407d80ba01f4048876f01ba09ec46b88630e52231a048c70b07b2236203ec01300ba237413d8eab01ba004c469888700fa230a02ec05d05f202444d4870713a50246009805d05f2339449e89b512da256c0ca838b06ea397c6988d33135a024c701867b09da30e44068d41048101764d48e5f1d56037402e407d8a7e0a5a02ec8b110ae1ca44564041934e004e02086210025010600981db108a0174009807d012a232c0ea8d550122217402086cb10c5010603e805d0122010202ec0a100ba004c03e80951e4a232a050c17b0025010600981d500fa0e6c2b98f4f1aaa217404a88cb0ac23ab40ec82288027010435480128083092c45740138026010409188af023e032c0d982830141032e06582a9027a238a08fc8e3023e06cc065813d8dc2091476a813c8247048c0c9c287115d048e0208013024620a447781cf00ba04f641888ca8247048c02e8041002623cc09e8831002504f64658ed511ca2272091c90b00832114457801300fa02544658d5505ce048c09e805d0326037402088c88327285479a4123915e08c403e88af002607a4148807d19ca355404a88cb0ac2064c462885903ba2304091880d11421ff41288aa71121064e03e85751aaa025446585610a7611b446a8861090606540918193040907a603e88af052201f46728d550026025446585610a7607a446281dd148e23020f4c07d1aaa004c04a88cb0ac2220c0f488d50c1a14520f4c01300fa025419288ca83272a9c34384328027004c0f4884d002607a411986f90326080c40b4233802620fc0f4c8d1115e187437c828b0e12028403e8037032607a4130881d103e206c465867b1c320e241ab822518722fb45488a230556372a0c8c7a90fda1fbc6748773064e1c0209ec09100f9004e42288d1115e09340e788cb002604f4050819111460bfc4494191849620a209ec24b049d004e1258edb1a62004c4148193013a08cc09e890704e636ba009c24b049e02840e788cb06ea34c40098dc90322028c76480b311060e2411a8a2310221dc41348df310ed09a63a98870849f33940c8424d8496))) (q (ReplayFast.packedGroup 6 0x9162428740848728dc34f4241860a1a9c2818e870fde141c66d423d8482334411e8cde8483090435e86c91989090666986bf196908f63618cc284671d1442c42318c8e3c5a117c1d103ae20d2115c3c11e720efa0f7c501119107a61b1874c838f15443e98ce314da014c0e341e58e1a1f52047c08f0695077e0ef81e903ca07bc58242298b223d0a112c2271b79084e10189f2840b173c7264203887e00f46764201862e0b12052c69b021a02920ffc69b021a015c6d58b8c83eb187c3f241ef83d20fa458f41e983be07941ff83e7160d079620184010e31077e5898ef5080a0fbc63a41dd83ba05e40b08bbc83bb309c0b18ba881a7038c06987e917ed076e28c8e6c83b3242460d41d58982130c5e241cf865e27820dfc259045d06ee3db83bf0eb215620dcc51b1a0906de54f8dfc832b14040ca41b389da120c0f741b19d7e232a0d1c309034506be207877e835316146f2857e834f0dec16e41a589aa164c2994195860a06520d1c5670d4a13dc36a419b8332168c29982730c0e0eaa0cac6a7070a19fc281880b0e4e1fb208ec11d1c06195c0cd417f8c921eba0b9c287110505c627b87a8828716340a14101986a247c307894281ef23f44a040e9886e099408080f70c2203a20a9c343000a0b1209bc2130195047e57b817502da2b12089c6511c79008620b80330785004e00980208203004c46140f78026257a074c013138502e607f8693096d02966d58057173d025604281e481231544686800280f315b44be405f8dba1b7c2cc404180f2009c18d8a2101ee232c14f8e9d05ce08f2011cbbf03722dfa001c0271196000c02080230ada15442c08a090e21010600180271196154435c800300be009c46585510081017e0118003004e232c2b685510121017602f809480473aac0118d3101d20174050c077014502565f382b9185e1b1c667405f8cf61f0415c8cb30d9a30c202ec0271196000c2b689d50046154403f804188fa37f2011c027119601e475580dd1cbe0614457889306a2008c34288c88047224c0a988a28007017410f805d004e232c00180230202004c2f688bb112e029404a88d303be2002011c027119601740118135043a0632011c00300ba01e42fc80a50081000e02e8e5f0006008c1308ed30cba2eba011c05d0046193c32d8716804701740018e5f1da6199c5d740039d5603a472f805d00f234c41ba855d004e232c02f82611cca3b4c0018113122a028c011405f9bba017601388cb00ba017c05c811f0302060c050855705b612140d88b3b08122db419885bf1bd20f04752897f09c5047e05c802711960284080c0f905b62cec2048747018f06bc0c38d19013a1e9a05cc05f00ba01e401388cb014203e426c8b3b08120ed40b8809305f60104144801311ba04dc44340a180ba009c465805f01723b5437a80a081730bec18a8013112e22cc46e88d30e6a264a02fc027119602e4063805f0aae03e42428b3b16da2a6414281890272028a02fc01300be017434d8991023e33443678cc2818f01fc05cc01300be017401388cb031a063c09d80f91306047a02fc71300bb01e401388cb0aba0dd47558d311cbe069402e817f030602e41308ed30006068c02f40b98e2e3aac02e81831cbe06940dd8173117501760d28e5f1d56009c465805d04c239942dc80c702fa040202fc0131cbe06ec46c8ea90329017672f81a503763aac07480791a620dd401388cb00ba3b5476781350e2e07d430d8d330146353c02f866b08bd01766988edb1d5603a40638077002a022403c80a303ea1c5c0be8e5f034a157436d80271196017405c8eb91da61dfa05cc4e31a9e3ae202ec0271196065c02e85a5041a0bd202ec66b0172167402e40c78026397c0d281bb004e232c0c6813b0946260c45d847b018d06966988eab01d2397c03c83750aba009c46581a504c23994769800306d6044c48a80a311b2069c0c186630845069601388cb1d5603a472f8d310e2e069c0c181a5079e028c507866b0845069e01388cb00fe34c476d8eab01d208ac0448e5f0aba1b6c0cb818d1c8206962108a1d083d068e08989d309c6373c1eb41958e5622f20bdc4550b9905ce335812397160fe40918a2d07ee3162091c4031e09047e009869b0ed501060098041112e21d442f88db11ba0df434082e082033b4c34e866f0efe138a063cb8b07f2308c1fe8c128173004c4db40a58026225c18388b280f30a3403c40a18026225c44388b311ba229c68788d2812b004c44b812311b902462c0898b0e2101e60658551004e232c35c80cb00f2154401388cb0ada3a9a03cc0271196032c0d283710aa20b9c67281b10e9637f42b68b35018e186436d800f004e232c0cb847d085e24541e780790172107c499860280fb0d3c0a9405d8026251a013c02700ba01f4145838f1d423ab4757870e80fb009c757807d023e017408080a080fb3ab4013c027112500de2b783dc804f05cc02e82890d4a01f425f80270d6a00dc37087110aa21a0466f869b01f2355459d8f1d1bea1604662852109ea12d445d8455082a02ac6e78dda806f3c9401386a500fa01744d481671cbe00dc49d817b126100de0d38eab01d2037472f8999133e380c1c5868509da2034407827d093a24dc33687210a7e26541e384a10da2265c1d385ed144a107a013cf2500ba01f405280370dc2) (q (ReplayFast.packedGroup 6 0xa4c159436f850e0a4c11a433f83a222ba159cb9d119d07ae33f886280eb111401e8def1df501c62b684851c3e105434f403780f600da006c54b01022d74006404b803a17ea024c049075e0f941738c448093316c65682db1901010e19f8380803b083c2fa8d270b6e106400e8075043a16d42d985f70b1a166c038877f059a3a341ef8043009207ac0258b6316ee1aec5af41eb95be0c9c601404b80962c5c1938c9880932fec629804b16cd010e3ad8d6503d601243ad8d6503d61d8417b804315d60c9c60e404385662c640218b7880e310642da85f7043e10b2024cf2f1821007610f820f043a16dc2da85b10b6617d42fb8481003a39ec7948e8d087e063403880490a2620a2038c18d00922af4570836f164901261258325105500ae1258828803b17d410e85f7090211f421885b70b6a16c42d9859b003a00ac024842f0b3601c41b78abc80e30ec4219404995c20ec456d402b843a17dc2db85b50b6216cc015401d803a01240238bfd07622fe200ec42f00e210d40ba801d17aa02dc5ec407187620bcc0bb8c0f17a2007600e807080571534042842f0862166c015843d15e900ae21783b1088200ac21a444197fa02dc57043b1864e0ec4217443d8b1a0b34218859b076210ce3668ae687630b5c24a8ad307622ba2015cad7160a00ac6d287510c7e1f0c0288acb04be19ca1b7c59b15ea2b5c590802b06de349c591442f886610ba042c08d010a119221acaed182602dc60c443388662bf416b8b0c88670bcc1938c48885f317c64280b7164910b62168c4d15e60bcc61f442d885a0c9c05b8c72885b2c0c16b8b10884f16944aa44238af627da20cc5f5119e17dc13588bf0b6216d423380cb0a9a2e8c2bf4417955637bc205c58d045e003c1eb440994f20ae4541440582ea2c8a127c30b0cf6093a201cb2105c63202200c1cd12350ffe65b8c3317e22cc464784ad19a90ff662e8c4705e62bea1fdc6a518de0fe63bc86d087ef1bb42f143f59b5a05721f9c3f307ea0b9c1768b2087eb2c2415d8c8087e72cac65682f319110fc61f78b2115f2016c59543ef87de316c15d8c6487df09e41938cac87db1e844dd408f811e14ca1f5c3eb16122c8416b8af887d70fac62d82f318890fae19380b719010fa619182ff18b50f9e13d8d8902450f961d78c6487bf01d478d802b15e50ee633381de874b0ccc31b805c84ff0c0c678422f8b1e0ee42174149879e0d5441481491daa08ba0a4c0cb0a9a0d54414854b079e3b5413f838d06c60c3470b83df02920f941d2857b07c2048a1f2ce0b07c708540f443e1861a0d8c14e8efd052634b4107844e87bf0c341b183550196152c1e78269053a292435786eb1a6e382c123857b0e1a048c77e85fa86ab032c09d830f06aa06321eec25118c50f6e1878e6910910f664248637089d0eee28b851907750f3e2a880ca8777371426e43b584e20bf436b4191834605640c843af80b60b5c64443ad8a020902086c10d17310d160a78641072215bc35b420380f20d144ce856f033237fc6b5842b088a1e6c79681c9044e0b3410143ab888a37ba1d4cb4305ae2d420a5c4790195036606c814a8493092432584c509822eb21c9cb2f00b62c021c4c38916d22dbc16d8b7a87130e245b2805b16e10e2616b82e716d50e1e59f8b4900b62d1a1c1cb7500b90df6773805c804f009c465437b86f60b9c16b8c6886f732cc16d8c6086ef0b5c57f436f8b9e012c2fe875b0ec6162c73040bf810a02fc09f80c086d715b46b541d98b1a1dfa0bcc1791641058e45c81631832131c6154163898607620afc1631782057c593416382ee058c56843698346224a1b2c551004e1cfc465435f881e102c737435d84e2233a1acca9f0e7d0d5e39f83558a322a7c32a87da86a315b42c28581081e25720f3c54503cd0a8e151885c866f00cc19883be866b0cd40e68ef0866b0a8c33f884c86670ccc19a8c5505ae326a19ac2dd0592317a199cc8518920aac63d43318a961702196cc67055632c2014c56d03b600a40db432b85fa0c944a5432984e20c9431e406b80d622ea193c3fb11750c9627f88ba86470fdc45d430787ea22ea034c06911750bfe20088ba85fb13d445d42f989d622ea179c3ef11750b9e1f688ba85c70fac45d42e187d222ea16ec3e711750b6e1f188ba85af0f8445d42c987be22ea15dc40511750ae620188ba852f0ffc45d41d583aa0a5a069c0d101a503a630580e883670dfc0d9424d8a620932100c363040102e62aa80b8840b0e6c001404b8096081215bca1f01950ad626a867482a70cdc0a940218b6a0082158c26906dd0ab65f28f29024504262da8aaa8023004408442ab87e622ea154ce13090a2b0a153c48500c6384c097808a8547211c0e688b083ab07545dc84c719650a5e5d88c7f098a3232148cc250a65040620f81df08e6038a07bc10101ed0a2e2c38dfc80cb17a4032856d07b509fe42b81cb107d09f635a805c829b0154505874f029909ee0c785ab105109ce139817702c62b3a139cbbd02be2c8a138c5ef1175048e0918423117509ae23588ba84d3153c06542618d4a232a101c0cf137e080a0efc42103be22ea127c37f049d09661f888ba84a30ea445d424f8ace1a9427b8e86849b34e4001424b8a0a22ea0a3c1471a2a14244f489ca83230c2427b86a50ace0642120c3850481) (ReplayFast.packedGroup 6 0x83e2c080ca841315fc06542058afa032a101c57b019507ee2bc80ca83ef153406541f58556303a0b7c7ff019505ae2c683c282a705bc0b58b2080df032c29283490a5e14ac28e85810846052c52b86db00de0a34143862b018a08d421b8aa280df032c36d85250a3a16041a4852f0a56108c0a5871080c3032c36d85250a3a16041a4852f0a56108c0a5871114ae07d4030806707462c7403782de80c3032c0fa86db0a4a14742c083490a5e14ac211814b0e22295c1d181f7082a0184542806114861b74292833d0db60d0c29586cd0d8e2a6c54e87c902a5018619e86db068601bc79e806102a707ec177813b02fa054c11241fb8db635b45ba8ceb01fe37aa0fbcb1d13b607ec4ef41f5819614941a4852f0a5614742c084230296103c1e5818d1a963cf45428257148507c66f18a3483c729840f141ef9996032a0f6c1d110b500c601888be83d3107c12c41e38e96032a0e9c6c7000106be0048dc6830b04d46064107850e030a04ecd3b1c560abc04e80d11bb2005409c802681df16ec5f040db84e231fa058c48d0fb5028605080b101de000a058c3130e210286065800302760d440c2403184d6233a016cca318aa016c64d4003819606bc00d80db005a04ec2b6857b030a0c545a08031181a1f6c01781070a5212340588003049a0a4c050847c837b19ac23e41af835e06ee74180ca835f04ec0d780cb06ca1cfc1ac8187031a0eec1aa86af1d8e0f5a0d7c13b034b0d5c06541a385760c9c635419f87262ca206dc0db0267161406540db8276036c099818d0776058e6fe80ca82bf0bfc16e82ab15e104ce09d80298052032a094cc2305c2306206dc13b01b60c545a040db8276356c06d831505e9036e00d813b0d5e135c26883d7001e002406d8123011a061c099812908b6052627780ca826736241e0822f1bdd036e33380d3803a34b2046c08d01a629f415d89d681a70bfc14b89dc811b10244ec402d819600b4751808d01b500b6065856d01a600b412180db8196006c09d81330d3500b606580910ada034c09d854f0e0e1bb4378857f08fa036c0c28151029200b4769877f0fb5054601981ba805b12340a487b3005a044418a803081b7032c06987070ada153c2bf847d0036036c2428cf901150526065801b027604ce15f813313d5034e0658e8302920c3c069869a82930b9409d8356820f052439f813b061e2d040a48dfd09c61ab4136810708fa05441ed871082a307d41584133827615b41878b4109be14a4271814906ae09b41608e4503a61ae418780c5041a2a94424833b0e221824345410782921ae2082c105019322fc1b085890ff61ddc674860d0c86151c0cf80cb02a208d41c780c910b6380c0f18da70396232c35088a3105215b41898683027600c40c6802f1af103260658f33022a032446581bd114600140998893034620a2064c0cb1e6604541088ed5027e20a445186a7070a065424b88c9112603242428107076e387a0a8c9e70f5e216c4658ed511461a9c1c286fe829b3abc10240d38a9e1cfa064ce830e1a152c6e18ed50036080c23e408d9bfe15b409d83131cee384c0c685e5035d01c6463884d012e21e2006c05500190196385809080bf1a8c0fb40438086017c03280e3007a0f142da8005070501961658ac904f5017e021800506c6017c06980e301fe3c2471782c706820d0c0328aab02120e0a032c0cb1052129c071854b00ca03242bc84070a6601c40a684dd034a003c04687391ab105361a2814f03e20542038c0cb1cee01c2064c0cb1b8637f40a780718d6a09840af4065819608ec20a8dfd04f9017e065854b008600141b182c5059609ec14f84a5066e0d7c20a80711b86232c35a826114a606240b1882902da05845c240439ace07b406585c7000a0a1c1498ce1018a08d44148043068a0772021c0cb052603a42e3856d1bfe281c209862b029900161b180cb048e0e3414e82930e16010c2b6805f00ca00142e3828d0a9612143158437000e0322032c29d061a0d8c77981e880bf0a3403280cb008615b4123870b05260a741c6830d06c618ac21b800703de007410785f3042e017c552844f176a07a416384d5095e03220f7c2930196091c385862b086e0c34143814d818a08d46638c330d9e32da032c0cb048e1c2c14983e1051a18ac21b819b07b208341f8404380860c341f1827a8087032c123870b05260a74186836300860f84032814d037f0a340cdc62b086e01220a6cd671e2d019610c83d88087032c06e824703de1c2c149829d071a0c341b181bf00ca147c2a5857b06962e040a6819b042e010a0a6c38d061a048c017807f041a3642032c28d06c60374186838d053a0a4c06582470e1607bc0df862b086e001c0328043042e08541048aa5089e352c20f84210b8e129c2bc80c9811e0a42032c29d06c60e341a5830d01c6066c0a6858f04522924178826f019208dc106808f00ca107a0cdc20f1ade113a0a6c29d06c60e34123870b061a0534178820d1ca2107a0a6cdbd0eea179c2f280ff01e612a4552841f083606ac0a68579033506fe4658349068e001416381bf0c5610dc35280011ade09da0dfc25d0b7206fa0f7c28d0159041614988ce81bb0dbc0658eaf10521dbc08280dd026e216c45f88c903de15ac1c582b311a20adc272838d0cf6090445142b38a7e19fc381880d0ffa)))) (q (q (ReplayFast.packedGroup 6 0x28e097805502fa0e4c13e80a308f900de10f803680ef1f9c1d84037812201dc01b8eee80ef01dc03d806100be0f1c04880ad02fa00a4058847d027e030c05340ad80ee01ec030821b012227c40c480c3025e03b4053c0df0529022612e87a709aa0cb2030c03307861d64010800300be0f1c5ba8a0d00b9017e12e807b00ee01fc001805f10da02241a48061010a0c7401083c30eb20e0a044c05f00fe01ec1e083bf03b2032a030c06100ee017c436807f00f6021401083c30b1a02443bf88cf0802036a042c2770376121423e84450695018602f807f04ba084409a8ecd194a0694197848502a2007c1a4871080bf087c044807f04ba086c03082a505aa0a9403f80770f060854106821b00f60974048833502fa060c0fb8349041e19543bf805d09c217147738ed3091a1bb407580851d9e037c4678401052a09c462c8c05195e097c0568cad1966029c2fe805e8307086c18340ed8546233c45f840104e2094462c4061843e022403f807b00c2032c04581b9026a06f40d2408b80fe097419d8293037d0186044821f03360184106807f00ee09741a4813f011606e414381731af6030c1c4835d17fe099c645408b84ba12141d780ed011504fe12e81f7041e085410d807700f627c409f8185026a3b3c0c184e301823914042419b843601fc03b83cf008202441b28285148a0194172819a866b01fc03d825d03121e9c269830700360cb2183c25d054a01fc23e833d06f90b5619d837c85a722fc151840107b90a9603f825d090a0ebc0be82a48373087c03f825d012206e41518c4118fe09c412888bf0692233a0dcc0910801025e0fb847c8113025c03f8089060e0e92044c07f037202841ca8089063a0a4c0188c11189a1b3c627408980fe076c65281b901420e5413b839300f610046268031117e10ec1478088812f01fc0dc80a1072a0b4c04b821f066a0f6a04bc0a104ee025c16a430783b60a4c15042d583720e5445f42d380fe06e4050839504ee0c1c04b88be815b16bc2d38bee814f206416982d51781022605380ad01120e52155c2ab052e0f22155c40705ba0aac6214407880e313a204c40905ae016c5c9440997220b9c5c7438798260b9c607426b80fe0284218826b0c1a007c628809780fe10c400f800307260944452821b043e102404b828d060622c204bc847086202b44398097070d102660f805b1839101e16b8c7487930f2c173805b187d0e9612e833303510cd621c88be8667199c099428b8b6a0a2a0dac60503690cc612c8331011a002c54a432d83ee067468f40ef84ba03ba150c25d0096034c5f94289890a0eba016c02d065a0a5c1838c5e848b088c1448b8683eb012c0698ab281df096412240a182c604cc13481f701de028432d8ac100960cd4099816304d207dc05084190cb618ac69a8393051a3bba050c16304ee03bc20381330726048c0be81b71c8a02840fa8215030502860ed825d01de05f426f81b70bca058c0fb8269052602845ba83c90d6507d61c98eee830705f40c1825d005e04fc0e187571c960442077c0ef0b720ccc204840f02c607dc134827703ea0a8431641f5842a1022077c409081e06240b181f704ee03bc13481330832105420d81f4866710240b181f7026609a420c83a483eb07d41e586cd0665106632d8ac100fe012a1d2c16304d209dc34d8409081e06240fb80ef074a106c20ac4db00b90e96134869b1b560e92207c16303ee09dc077825d026609a40ed83930baa0c6c03f8221063a170c6528dab080200b462f8307196110260c781330cc204cc1d18336866b058c13b807f080e0cd40914407807a35a219ac65b063a0cda0f5c33503d60a8a200c32505450f6612e84aa83eb0f6420082dd03e9100660882d7182d0f963ac805c87bf0f7c1f28c9905ce31e21f2c29705c2320a1efccaf19160b74650432b86560bf4192840113550f6e6568c650556327a1bec77f0caa0df21eccc19183a0b2460943cb8796313462082e118b10f2e1e58c7305b632521e5c2c9060e31fa065c3b7090a05f419840b18162032a0a6c14d0195019603280ca8777108c0654037806e032a006c00d01950d961b280ca876f39dc06541e583ca032a1d8c7db01950cc619880ca875f387c065436b86d6032a1a2c34501950e6651d80ca82030404065407980f2032a1cace0d019508ae11580ca87271e5c06542138426032a0e3c1c701950e364ce80ca8703262406541b7836e032a1b7ca7b01950a2e14580ca83b7076c06541b98372032a1afc733019506a60d480ca86b31cfc06543578ba2032a1aac7d50195024604880ca86a328cc06541a7834e032a0f0c1e10195059e0b380ca8697295c06543499412032a1a3c74301950d0e1ca80ca8683160c065433d93aa032a19dca0701950cde4d980ca8217042c065430f93fe032a17ac97d01950bc635880ca85df1b9406542e58d72032a0fcc1f90195033e06780ca85bf1e0406542d1887e032a165c5d301950b1e3b780ca858b3ccc06542c19e3a032a15fceaf01950ade75180ca84cb099406542b385a2032a158c39901950abe5ad80ca853f37d4065429d92c2032a148cbe9019509f63e980ca84ef37fc065426f9b86032a136c69f019509762b680ca84b3152c06542578e0e032a121c56f0195090638680ca846f1c2c065422f88ee032a112c4730195) (q (ReplayFast.packedGroup 6 0xc7c111401585a21a34242825901e603fc34a81c904ba08941178b5d054207a400a8059003300640108a83064e2962010c2bb04f2295200cc9dd13b2016c4e84015885210ac2cc83d10029002e12c80f30c4d001e46b80e110990006005800700020b8c1798c968003002c000800718ee0bfc201400b8002001c5848b1505ba100a003c00107e600041f5801900020084003804d03f6006c005821d023e20a200cc047000208bc00c804a809b324c1798cbc80430084000821d07e50086577817900020fac1f980211d2e278c003804d001607ec59b404d956e2b1413e8d98804300041f583f3009a08bc0278b3113c6001c0c78021001603e412180871ddd013e00083f314360faa026c10904f5002e03a8108800300041d383f10bb6002c333804a801704cc2ed8669009500060058069009e01ac03980831ab6302c0fb8007195a0bfc64f844501b6000402682bd119613145e1404d800e12fc12e853309a62f0c16c804d0ebe38040ad86bf17363a44664408380e6002c034804f000e3ca46af80091df60dac222827680e701a463285db0016032c041806a801701a4027806b000e002c632807301070fa4628407388fa1994638400b93ea097408b822b001600241eb80730b1a0ef42558212809f2a5c0278a5e80d701a457c8b2b0b6a176c0358099078101ae0fb85db0b6a278c0038f291abe356c166825d00122b8c55f83c306d611142268205156e082c0418121166101a6003806915f2278c5908297162a01ac5998e91158a037c0fb844501b6356c0008ae3015a12fc12e853309a6049c56640df8b7e285c1e0800b001227d403983d881b707dc2228426815b232c15e84c5159901ae3648b2080d3036c15d80df00d201ac15c8c97015a09745448007020e03b408bc4171b11041e15d82b9192e08bc1ae40ad8432301c2e582bd13ea05945eb8bbb08aa2df465b8b5304ce020c05640ed82a62e5a06fc2b90576325c06f8219180e0af44aa89f502ca2eec000845516fa01341fa8b5281bf0aec15c8c971512001c12e80df04b21214299844508160f04005800900e5037e4f28d5b180e05ec5a9825d097e2a2400381f7088a14cc2d284d300022eec16c804d0ebe1d8470082f702b605745cb8b7d007a05ac16640db8bda0fba067c37b190d03360668b0f05ce2cb2066c2f305763232065c22f0095030e3528c86816f04a460e40b58c5e1662059c25903ee1732056c0ad022e046413a40ad8e3e1c6c3b0873d03fa046c05a40a7890a0a82040c25d04b2121402c407b8bb6012a033c19f034632d413c8c6280c301841fe82d700cd01661dd820e80630a34315402d80f600b412082371582012c01880c30efe048a018c02d048208dc560804b015900b603d8661006200b42d88d2d009611f42ed8ac103b600dc13486ed0542178c13788cb049202040d58eaa805b198405b80cd0166029c018807b0186048c02c86550059030e330847c816f02cc330847d00d902ce33080ad80f611f403b40a78cc201ec23e807701420ab203dc7d7014e01ec1d1847d015902c65938cb305da321a056c7d700f6194c12c829f03b60fda03dc65f0cb601ea053c4110fae09ea040c6a5117e0cac151825118c101ee0ef812300da194a016c081005a01ec414824b193a1af464a401380ee00dc12e826d0666004a046c08d035e357a046c0a713ea006c242825d04b20234299840b07822aac0048330814f35fc1de801f077e163404c81de8147097412c8b5c80ef0aac1e54037885a057c216803715ea0b24582406d84ee27d41564067816e2c8a030c0611905008677d8021007a063a00cc051012201447778019043e087469a826080c30ff41938b0a80a30184024821f051a01441b7814307d6233c438860f11a1018610e821f031e176401e8efb019e014646586a50033006405185d900a2087c1bb8b0e80a300642ec807700c2006410f8e970bb22aec2ee8ae50bae2ce40338453000210c4028821715b101462d48bcf047e1d443aa863f0fbe014431a861480cf08ec023c109014d006605180610bba176419382f31802312c0238e97168a085c5ed801900ce05dc036872d1aca2f3c00084530822029a051c5d90146085c5f540a38bb2087c59385d7190e17746048061016e318474b8b570092028c23e40a7843a09ea051ccbf190e114c0008bcf0ea218fc028825f046901862ec80610146321c171821f164d028e03085d905ba0bfc03bc21f161d01862ec8c9d18fa0bcc10f8b1a8093199c3348132806f10b41718323188100a602f83c704ba07dc17a8013090a2db41db80cf00360222009c21f006e0c74014805f00c201ec00d83c7014e004c17383cb08fa0224362837a8027017c1e38061006e084400981070711004e02f8061078e00dc18e802902fa01dc00983a901660974001821101460cec05688d1119e018401b831d005201ec0978055020a017c1e381f701be058c43884570c1e0122056c84d108e20f441a867f0d4e369c19283f88027097401b831d0052028c19d839b02ae068400988cf109a10c423e826a80ef10245ca4029806e000c12e833b00be0f1c2718d6d076200a423e84f300ee07d41088061014e233c0568283046a09c466686cd195d02b6467814310e21ecc024860f1b46235c1948862814f029c61182d71829029e1e382db070d) (ReplayFast.packedGroup 6 0x19a01dc03b031a063c068803306de097434d803d0562013402080f51b0602bc15a805c807b1a6c0688111007a10540f4403b8092063409c818f01a200cc12e8a4500f200ec07e80628077044401e803b03d2356c1114067850e081c111405588fa0f9a01fc18f031a04e407580fb06c604ec0198055007e01e404483e480ab067412e81e90246134c26d820300ba039c0474049831a04ec0c7803f03d2136c02e80e709a604e4019825d04b206ec5d3819d00920e7c0dd403f831a04ec0c780e3007a017426a803f04b203fc0dd80d7073e06343d3819d00660974024c3a1011d00fe01e8b75078900ce28e806f02c5006e11b88d0801f00fc422400b99c201a4024801b0066002c07f80670636062402a886d001e07ec22284ab042a27b2007c06900ce00cc000802917ca003c14f8287018a08d41ef4069801600cc6e680b908a6076a033c0ff031e0c6402480010e21018e04482a680930afc160804906323bba024c2c101fe0afc6818eef1d420ce410a8200801f0c6c10f8d028017012410f80ff04b20ebc290820f09721a4c0008711009203fc18d818900aa002c1448be51196003c1f18154801f0e44165800e80b71c44107404981fe3972019c00108fa000412c82af005a373407f829f03b60c6477b83af0066340a01fc23700d223442a48361007e0bd4121885b1372349436088930e76232201fc013119e09c411b88d1119e0a1c146823510e2183c0bf4019802612fc35280191126091c75086b5071e031411a8cdc8033006435284bf007e0a7415b885b1372234201fc8a30d6a0c0461e401985f60c641898893114603943f588c90582216a009c01300320a4c0174025804a211201bc68106b60642017c047115d00660008828802f014c05f401385de004a00ac1c7005e23e46da8290801f1a940074013800220a442d8293067d0046091808d03bd002624282a10021000e2a2853f11ad000600a801900120f1c00080270006079401f801303ee0d5c00b85670d4a380c40787bd14e60a8a00bc8570d962172009c8bf006e00642a2803f000617e40a5807f0246171c00b81e50ace00241e38001004e1a9406d829d048a004c17d8082807f006400185f9029601fc09181e504b20ecc1ab88bf006e215c1bf85a1051e213a01bc019071616841478870803300241e38003002e000401381e5109a26a42b381b311ae09641ab81cd10c5005e001825706a90026001814b00fe1322001c0030cd2005400080030012255411789f517ca1a9417e8cb318c209e459340158002232a004c00111960024000807480130a7400086b50d4a0024001822f001e0bc400f400f86f6033c625805b1919002600088cb00121a9406680b08013000400181e9045e359c11486b5155604ac18a88070315000e00480010266000c1dc88cb062a060411086b5002d000e0008f2917ca000409980030246021c036867880130a4c0078015000208641ea83d31e522f9415e80090b1a0a3c111818b078603fc01f40158002009c00a81f704de3bba00bc1d504920b8414b80c2802b003c19981df006600044658d67003e0f042df89ed05fa358c05b400f80020ab403b821f006d000e00080270006012403b80b304de04cc1208eee80070004013828f1e1a0f52000c25d0692003c04c8001032e0f3c026824d00820d4400a8d830101000614780990006003c00c83bd16ea007c6c481f3000208cc00780990032285c6bf823d0482095c2e68d89003e005c0c3813503d5000600780990032285c6bf8003077a2dd411e824104ae007c3298001117e21c4309884d039a26a200cc1bb0cd609da00bcab916aa0aec5ac401386360912007c01700260264007866b00cd003e009866b0132004c117800f06ca069409a829305a5005e3348013801e026400b8013006e357c746839304ba076c546818d06363b1a009c099002e12f40094017824602b403b400f84b212142598099000609740078a930551003e04c825d002e0cf4007401785120edc47c81e8801f0a2407f8259090a12cc1138099000609743bf83d70032048c007813900c608bc00b8deb139e1692065c1df083a00f414540ad878e017a04cc079029609dc03f80cb036e02b414e809916ea048c11683c4815b052c1c980ac81b7215c71981688197052c1c98135015b07947774099829607941d240878cc20522041cdab0ace020c0d9884711ae22941a9813c810722c44d4883f09da3a2203ac29300e7009c777406b84863bba034c10511a10166039885b00d620a402c846703a201a4457407380d620a402c846704860e3445781d7066e09b442288cb11920dd41a18d61114501a611b813280b301d403488cf00e604dc02c407388ce01a445781d700e62112034c8bf08ce01a441488d110b615140e58845079e058c465833f01ba280c449407580d620a2039c711068101ae2338069048606a4233806904de09a4121826d009a0b141088115119601644e389190f762702034c4670266013477782371dde233c02cc8d1009f0324422404d8726009a023c1d7108900e612189fa8043070c0e283971af9005601c803d04f900460918225003207a4144801505a2121412c825d00b210a421584470892008400883d11b1e0ac4091822f0e2206ea010c28905a207a46ad83d71aa61794113830f04ca342c01d88e7028e))) (q (q (ReplayFast.packedGroup 6 0x239c012839b0376002c36d848504b200040cb83750a6600340858d8f036a3b6c6e4872f03c60504092400d80261214300802905d602d2005c8a30736005c46580190012003400a88290016121400e80f1005d007600988cf04e2092c150801d1969003600a800c803b004c00088cf04e2092c01682a11959002600488c880330de400c88d08017004c00088bf119e1844438860d0012182c00b88cb002a20a40e8801d003e3734005401f80260094004839b11ae1c441af401d8026000400a882903a222fc467860d07360074388886303ae0b7c426401d8026000400a8829003a074445f88cf0c2221c4004860b002e232c1b9810b003e002e4a281d70016211a00fc67b0502004c467839b002e232c1678015063e20a418584850082007c0788021002a20a40eb883a80430054414830b069e075c14c812d04c620e200fc6a7002a20a40e8837910a6125c0ac807c803b1a9c3bd878d003e04b400e401f8026005441488cf0ef61ddc3f6880f06f20c2c33d86d30c8a1bfa00ec0130002005441488cf0ef61e3445f860d0012182c00b88cb06f20c2c1ce834d0216225446b83811135005e00a8017105100660098001002a20a418588cf03ce22fa004c0150011005e1858e2d0ace0c8402840158026233c00b801506a6006418181a703621bd44414019802e0a7445140178736007a00ac39b01222112004c009001b007442d4009806e20a4280800910e207841cc800b04c21ad40098235018a32fa005c01306e20acc04d81ef006a07845478913046a031400b8272801300dc0048013004a0f3c1cd805a8013004c11c839b007100060128013001a0e6c0fb805b0026009436d88cf001a0064000839b05ea09c400488290176002c13088cb1ac638ec3bc83b48013009400981f704120bd41bf8157008e0c2c1748015007600244654019801a0e6c7778001005620a401380f90095000600c8001001a00840a6882880430e6c7774019805600060008025002600341cd81f700b50006000800d0032059c0234019804a004c00082f5049600341cd80311daa2a840ab88cf046a03140eb8c27063e09c465781f501a6051465f87370ff100060128013006200341cd81f705ea083c38888290002012409a801903e600846c3831b0221006609a801880630034018885b0736074403988288063004c465800d073600fc026837f046a159c381880f102a1ef43c788c911060be414a80310906159c1a981d71b3e20a417d829d0032228c08a84cc809b00fc02680251196159c2f581151192014c17c8483053a2f744514053801a075c414404d804a004c0fb820f001a0e6c42281670e2100fe01282f48073059c14a4037808e20a2015c85b03a2003200ec1d11051003600688af004a004c467802b119600fc27b82f5067609c400e804d006e00e408a836911a1013600988cf04e20e2c1fd8aad11a100de4658863006e214a015c02503ee083c007802b10510106009827104960a84611402b802608dc00788cf00f209c4125801d00560c4461181f5009a0e8404e81fe80570c24449401d861a0f84611816102ea05b45dc8b1f11f22e52006c01d115e228c162800f03ee00341128163005500361c682c5001e0664006802b850e0d12006c115001e00344688053105100360128013001a0214004401d832622bc00988cf001e010403c8235018a09c4015804d00260a840fa807b003a381c06c83c300c100ae0158cae80a70654464404184c20102028c38504fd013600980a680970004063402984b23b7a000c001005101260328364808b07bc1598035021d0096024803f048600940268049007e13dc02482c7009a0114025805104ba00fc1218311050e08d40ee8c2703561012028c2550091013612e88ca80970a4c0244045809209741218044803300640c6404984ba0124013806a809320a4457824303d901163528041808200fc31888ca8083003c0a786b505260a1c0628235179500ee121803a802311f4008403f801e20a201ec83d020a22aa01dc19708aa0acc13e836d075604c2019c6811a5e1cc40b8403199ca211200fc091003d006600780911dde090c2f5800f00020a5401982430522014c2f580c1013e090c2f5800f000200cc0e280190062188c38840338522090c0e2832f00660f3c02086ee8067090c2f58291038a006403f802d012a00c60078001052a08540e7401f801e3bba00cc00f06ca00640fc8eee803304cc03f8001012d003e007801f1196009c00c8844801f007c4658027001d007e000801f00620a840fa804b09a60142018c01f06de00c412c800b04ee1214206841303e205bc33782d080630c74000807906de00c4146801f003a000403c807f00b206341b7821100660ad42458697035a03dc2f681730c9a0fb2019c36f003e00cc206816f04a617cc000807f031a04ec03c86b31a5203a410b8287046a0ffa019c00100f201fc0c78059031a028406584db051a03a461081d3192d007e019836f003e017c1e3825d04b2002c24287c5076e05f4022401f8066017c1e380010052022c000802900fe007a019c31d006609740c7818d027200ec005836301d600f40fb8079065a0d64269803f03d20ce4118403d807a000401d800b00aa063c08081e90b8e3c2401f8e2e807b000401d800b00aa0f340c684db027604e40c7805d0586) (ReplayFast.packedGroup 4 0x964005823701de12142998d830cee0a0411a8cb6800b004c0048001009e233a001c0130012002c11b8001001e20a445f88cf0006001c30680c9001a211c33f86e310021c84281803d000a1a6c02b8014801b0004004800b046e003c09b82c705620d9c06e80450d3636ac06880ab050202f4011885a800f0094004800b046e0004007882911ae001c09b82c706ce0374022898f10c636ac06880d506120e2c2b5811d1d0e232c35084e0800f0024005823711ae00040078829000e004433d869b075a0032008c009001608dc0078829000e004400ac009001608dc0078dab02190046004800b046e235c000800f1052001401e83050022010c0e080a9167a0a34038401180120e8c005c02500020024007882906760d1c0058005007a0c140088501062e30b2008c013004a00241a3833b06be000400888ce801700941af800b0011004646b80c9108d0036002803c80130024457400b801e0292004c009004a096410780130016232c00a882907361c44006887100220dcc127810a8023004c00588cb07361c440068871002a20a4379825b03ae0acc422400d802a0a6c414400b804a00342428001002a004426e86af0015004600983cd0bb6028c008400d8376004c1cd8711002612140008015001a028c1508010801b002c76a839b002a)) (q (ReplayFast.packedGroup 2 0x142a28009119e0324306800f1052000c27b88cb0a020164464884504b209b424281970562037403785330126224c212811308850016004801b0015000e004800b046e23440098003000200240078829117e233c3068545000a037400388cb0066224a003c02500260024163810300020ac40cb826d00de) (ReplayFast.packedGroup 0 0x4c0128001117e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23434 : (runProg 6 (evenMask 217) (s23434,get4 s23434 0) p23434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s23434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z970 84),Z6214,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1836,Z7603,Z1836,Z1836⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z189 u72 72),(R (R Z4817 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6610,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7777 u108 108),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z502,(R (R Z5029 u39 39) u103 103),Z502,Z502⟩,⟨(R u60 Z1417 60),(R Z6847 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u60 Z2258 60),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z599,Z5601,Z599,Z599⟩,⟨(R u29 Z1564 29),Z7165,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2484 u80 80) u108 108),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4739 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z6380,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u108 108),Z7707,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2778⟩,⟨⟨Z290,(R (R Z4840 u8 8) u72 72),Z290,Z290⟩,⟨(R u93 Z1287 93),Z6674,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,Z7804,Z2160,Z2160⟩,Z2999⟩,⟨⟨Z524,(R (R Z5214 u39 39) u103 103),Z524,Z524⟩,⟨(R u29 Z1469 29),(R Z6864 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2318 109),Z3333⟩,⟨⟨(R u16 Z682 16),Z5718,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u88 Z1647 88),Z7312,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2525 49),Z3649⟩⟩,⟨⟨⟨Z88,(R (R Z4758 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1116 u24 24),(R Z6508 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,(R Z7734 u108 108),Z1946,Z1946⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4869 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,Z6753,Z1352,Z1352⟩,⟨Z2197,(R Z7830 u108 108),Z2197,Z2197⟩,(R u60 Z3056 60)⟩,⟨⟨Z554,Z5281,Z554,Z554⟩,⟨(R u93 Z1494 93),(R Z6994 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2335 45),Z3410⟩,⟨⟨(R Z771 u80 80),(R (R Z5819 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1761 u97 97),(R Z7381 u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2557 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4780 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z6556,Z1160,Z1160⟩,⟨Z1972,(R Z7752 u108 108),Z1972,Z1972⟩,(R u88 Z2881 88)⟩,⟨⟨Z472,Z4912,Z472,Z472⟩,⟨Z1396,(R Z6811 u108 108),Z1396,Z1396⟩,(R Z2238 u108 108),Z3158⟩,⟨⟨(R u16 Z571 16),(R (R Z5484 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1510 29),Z7087,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2383 45),Z3505⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6010,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1820,Z7541,Z1820,Z1820⟩,(R u113 Z2613 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6272,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1847,(R Z7616 u108 108),Z1847,Z1847⟩,Z2731⟩,⟨⟨(R u65 Z227 65),(R (R Z4822 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z6636 u108 108),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u109 Z2116 109),Z7782,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2978⟩,⟨⟨Z506,Z5089,Z506,Z506⟩,⟨(R u60 Z1429 60),Z6851,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2298 45),Z3305⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5612,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7241 u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2490 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z6400 u64 64),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),(R Z7715 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783⟩,⟨⟨(R Z295 u72 72),(R (R Z4845 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z6682,Z1307,Z1307⟩,⟨Z2172,(R Z7811 u64 64),Z2172,Z2172⟩,(R u60 Z3009 60)⟩,⟨⟨Z537,Z5220,Z537,Z537⟩,⟨(R u29 Z1474 29),(R (R Z6868 u64 64) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2322 109),Z3341⟩,⟨⟨Z714,(R (R Z5730 u39 39) u103 103),Z714,Z714⟩,⟨Z1723,Z7349,Z1723,Z1723⟩,(R u49 Z2529 49),Z3674⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4763 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z6520,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1954,Z7738,Z1954,Z1954⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z406,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z406,Z406⟩,⟨Z1356,Z6770,Z1356,Z1356⟩,⟨Z2210,Z7834,Z2210,Z2210⟩,(R u60 Z3066 60)⟩,⟨⟨Z558,(R (R Z5290 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1498 93),Z7010,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2339 45),Z3451⟩,⟨⟨Z776,Z5845,Z776,Z776⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7391 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2578 49),Z3756⟩⟩,⟨⟨⟨Z150,(R (R Z4801 u8 8) u72 72),Z150,Z150⟩,⟨(R Z1170 u24 24),(R Z6576 u108 108),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,Z7757,Z2041,Z2041⟩,(R u88 Z2885 88)⟩,⟨⟨Z486,Z4955,Z486,Z486⟩,⟨Z1403,Z6830,Z1403,Z1403⟩,Z2243,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z575,Z5530,Z575,Z575⟩,⟨(R u93 Z1530 93),(R Z7130 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2395 45),Z3531⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6028 u64 64),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1824,(R Z7545 u64 64),Z1824,Z1824⟩,(R u113 Z2617 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z6352,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1854,Z7689,Z1854,Z1854⟩,Z2750⟩,⟨⟨Z244,(R (R Z4829 u8 8) u72 72),Z244,Z244⟩,⟨(R u88 Z1242 88),(R (R Z6649 u64 64) u108 108),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2136,Z7789,Z2136,Z2136⟩,Z2990⟩,⟨⟨Z510,(R (R Z5140 u39 39) u103 103),Z510,Z510⟩,⟨(R u84 Z1444 84),(R Z6856 u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2305 45),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z618,Z5633,Z618,Z618⟩,⟨(R u93 Z1582 93),Z7251,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2508 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4747 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z6424 u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z7721,Z1924,Z1924⟩,Z2787⟩,⟨⟨(R Z299 u72 72),(R (R Z4852 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1321,(R Z6705 u64 64),Z1321,Z1321⟩,⟨Z2182,(R Z7820 u108 108),Z2182,Z2182⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z543,Z5247,Z543,Z543⟩,⟨(R u93 Z1485 93),Z6874,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2326 109),Z3355⟩,⟨⟨(R Z720 u80 80),Z5736,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1737 u33 33),Z7364,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2549 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4770 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),Z6536,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1961,Z7743,Z1961,Z1961⟩,Z2872⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,Z6777,Z1365,Z1365⟩,⟨Z2229,(R Z7841 u64 64),Z2229,Z2229⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z562,Z5303,Z562,Z562⟩,⟨(R u29 Z1502 29),(R Z7016 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2359 109),Z3488⟩,⟨⟨(R u16 Z783 16),Z5990,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1811,Z7522,Z1811,Z1811⟩,(R u49 Z2589 49),Z3762⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1175 88),Z6588,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7762 u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z492,Z5003,Z492,Z492⟩,⟨Z1408,Z6839,Z1408,Z1408⟩,(R u60 Z2248 60),Z3197⟩,⟨⟨Z579,Z5546,Z579,Z579⟩,⟨(R u93 Z1534 93),Z7139,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2421 109),Z3540⟩,⟨⟨(R u84 Z924 84),Z6082,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1828,Z7557,Z1828,Z1828⟩,(R Z2651 u20 20),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),Z6368,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1863,(R Z7698 u108 108),Z1863,Z1863⟩,Z2769⟩,⟨⟨(R Z269 u8 8),(R (R Z4834 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1255 29),Z6660,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z7799 u108 108),Z2156,Z2156⟩,(R Z2994 u124 124)⟩,⟨⟨Z515,(R (R Z5168 u39 39) u103 103),Z515,Z515⟩,⟨Z1451,Z6860,Z1451,Z1451⟩,(R u109 Z2314 109),Z3317⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5656,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u127 127),(R Z7275 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4754 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z6444,Z1095,Z1095⟩,⟨Z1936,Z7730,Z1936,Z1936⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z340,(R (R Z4859 u8 8) u72 72),Z340,Z340⟩,⟨Z1343,Z6728,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R Z7824 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z5260 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1489 93),Z6879,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2331 45),Z3376⟩,⟨⟨(R u16 Z729 16),(R (R Z5764 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1755,(R Z7377 u108 108),Z1755,Z1755⟩,(R u113 Z2553 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4775 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),Z6546,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1967,(R Z7748 u108 108),Z1967,Z1967⟩,(R u88 Z2876 88)⟩,⟨⟨(R u65 Z447 65),(R (R Z4889 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z6804,Z1380,Z1380⟩,⟨Z2233,Z7846,Z2233,Z2233⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u16 Z566 16),(R (R Z5456 u39 39) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1506 29),Z7024,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2363 109),Z3498⟩,⟨⟨(R u16 Z790 16),(R Z6002 u108 108),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1815 u97 97),(R Z7532 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2603 113),Z3793⟩⟩,⟨⟨⟨Z176,(R (R Z4811 u8 8) u72 72),Z176,Z176⟩,⟨(R u88 Z1183 88),(R Z6602 u108 108),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2073,Z7772,Z2073,Z2073⟩,Z2942⟩,⟨⟨Z498,Z5007,Z498,Z498⟩,⟨Z1412,Z6843,Z1412,Z1412⟩,Z2253,Z3208⟩,⟨⟨(R u16 Z584 16),Z5570,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),Z7149,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2469,Z3574⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6150,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1832,Z7588,Z1832,Z1832⟩,(R u84 Z2673 84),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z971 84),Z6244,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1837,(R Z7605 u108 108),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1229 88),(R Z6630 u108 108),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2084 45),(R Z7778 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2961 60)⟩,⟨⟨Z503,(R (R Z5034 u39 39) u103 103),Z503,Z503⟩,⟨(R u60 Z1420 60),Z6848,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u60 Z2261 60),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u29 Z1565 29),(R Z7166 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2485 u80 80),Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4740 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z6382,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1870 u108 108),(R Z7712 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2780⟩,⟨⟨Z291,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z291,Z291⟩,⟨(R u93 Z1292 93),Z6676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,Z7805,Z2162,Z2162⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z531,Z5215,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z6865 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2319 109),Z3335⟩,⟨⟨(R u16 Z685 16),(R (R Z5725 u39 39) u103 103),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u88 Z1650 88),Z7323,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2526 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4759 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),Z6512,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z7735,Z1948,Z1948⟩,Z2840⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4871 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,(R Z6757 u108 108),Z1353,Z1353⟩,⟨Z2198,(R (R Z7831 u64 64) u108 108),Z2198,Z2198⟩,(R u60 Z3060 60)⟩,⟨⟨Z555,Z5283,Z555,Z555⟩,⟨(R u93 Z1495 93),Z6995,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2336 45),Z3413⟩,⟨⟨(R Z772 u80 80),(R (R Z5828 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1762 u97 97),Z7383,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2558 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4782 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z6560,Z1161,Z1161⟩,⟨Z1974,(R (R Z7753 u64 64) u108 108),Z1974,Z1974⟩,(R u88 Z2882 88)⟩,⟨⟨Z475,(R (R Z4913 u39 39) u103 103),Z475,Z475⟩,⟨Z1400,Z6813,Z1400,Z1400⟩,(R Z2239 u108 108),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u16 Z572 16),Z5499,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),Z7120,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3506⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z6012,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1821,Z7542,Z1821,Z1821⟩,(R u113 Z2614 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z6274,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1848,Z7618,Z1848,Z1848⟩,Z2734⟩,⟨⟨(R u65 Z232 65),(R (R Z4824 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1236 88),(R Z6640 u108 108),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2121 109),Z7783,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2979⟩,⟨⟨Z507,Z5100,Z507,Z507⟩,⟨(R u60 Z1432 60),Z6852,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2301 45),Z3306⟩,⟨⟨(R Z615 u108 108),(R (R Z5625 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7243,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4744 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z6408,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z7716 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2784⟩,⟨⟨(R Z296 u72 72),(R (R Z4847 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,Z6684,Z1309,Z1309⟩,⟨Z2179,(R Z7817 u64 64),Z2179,Z2179⟩,(R u63 Z3018 63)⟩,⟨⟨Z539,Z5230,Z539,Z539⟩,⟨(R u29 Z1477 29),Z6869,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2323 109),Z3351⟩,⟨⟨Z715,Z5732,Z715,Z715⟩,⟨(R Z1734 u33 33),Z7351,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2530 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4764 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),Z6524,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1956,Z7739,Z1956,Z1956⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z6772 u108 108),Z1357,Z1357⟩,⟨Z2211,Z7835,Z2211,Z2211⟩,(R u60 Z3067 60)⟩,⟨⟨Z559,Z5292,Z559,Z559⟩,⟨(R u93 Z1499 93),Z7011,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2356 109),Z3456⟩,⟨⟨(R u16 Z778 16),Z5864,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1789 u33 33),Z7393,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2579 49),Z3758⟩⟩,⟨⟨⟨Z156,(R (R Z4802 u8 8) u72 72),Z156,Z156⟩,⟨(R Z1171 u24 24),Z6580,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2042,(R Z7758 u64 64),Z2042,Z2042⟩,(R u88 Z2886 88)⟩,⟨⟨Z488,(R (R Z4971 u39 39) u103 103),Z488,Z488⟩,⟨Z1404,Z6831,Z1404,Z1404⟩,Z2244,(R Z3183 u61 61)⟩,⟨⟨(R u16 Z576 16),(R (R Z5534 u39 39) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1531 93),Z7131,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3533⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6074 u108 108),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1825,(R Z7550 u108 108),Z1825,Z1825⟩,Z2626,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z6360,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1856,(R Z7690 u108 108),Z1856,Z1856⟩,Z2754⟩,⟨⟨Z247,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z247,Z247⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z6652 u64 64) u108 108),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2138,(R Z7790 u64 64),Z2138,Z2138⟩,Z2991⟩,⟨⟨Z511,Z5146,Z511,Z511⟩,⟨Z1445,Z6857,Z1445,Z1445⟩,(R u45 Z2306 45),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5645,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z7259,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2511 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z6428,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,Z7723,Z1925,Z1925⟩,Z2791⟩,⟨⟨Z300,(R (R Z4854 u8 8) u72 72),Z300,Z300⟩,⟨Z1322,(R Z6708 u64 64),Z1322,Z1322⟩,⟨(R Z2183 u108 108),(R Z7821 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z544,Z5253,Z544,Z544⟩,⟨(R u93 Z1486 93),Z6875,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2328 109),Z3357⟩,⟨⟨(R Z721 u80 80),Z5738,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1749,(R Z7370 u108 108),Z1749,Z1749⟩,(R u113 Z2550 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4771 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),Z6540,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1962,Z7744,Z1962,Z1962⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z440 65),(R (R Z4884 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z6797,Z1368,Z1368⟩,⟨Z2230,(R Z7842 u64 64),Z2230,Z2230⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z563,Z5308,Z563,Z563⟩,⟨(R u29 Z1503 29),(R Z7017 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2360 109),Z3489⟩,⟨⟨(R u16 Z784 16),Z5992,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7523,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2590 49),Z3763⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4806 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u88 Z1177 88),Z6592,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2067,(R Z7769 u108 108),Z2067,Z2067⟩,(R u113 Z2928 113)⟩,⟨⟨Z495,(R (R Z5004 u39 39) u103 103),Z495,Z495⟩,⟨Z1409,Z6840,Z1409,Z1409⟩,Z2249,Z3199⟩,⟨⟨Z580,(R (R Z5561 u39 39) u103 103),Z580,Z580⟩,⟨(R u93 Z1535 93),(R Z7145 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2435,Z3564⟩,⟨⟨(R Z934 u81 81),Z6132,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1829,Z7559,Z1829,Z1829⟩,(R u84 Z2664 84),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6370,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1865 u108 108),Z7703,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2774⟩,⟨⟨Z281,(R (R Z4836 u8 8) u72 72),Z281,Z281⟩,⟨(R u29 Z1260 29),Z6664,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2157,(R Z7800 u108 108),Z2157,Z2157⟩,(R Z2995 u124 124)⟩,⟨⟨Z518,Z5172,Z518,Z518⟩,⟨(R u84 Z1453 84),Z6861,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2315 109),Z3319⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5658,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z7278,Z1606,Z1606⟩,Z2522,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4755 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z6448 u64 64),Z1101,Z1101⟩,⟨Z1937,(R Z7731 u64 64),Z1937,Z1937⟩,(R Z2835 u127 127)⟩,⟨⟨Z343,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),Z343,Z343⟩,⟨Z1345,Z6729,Z1345,Z1345⟩,⟨Z2187,(R Z7825 u108 108),Z2187,Z2187⟩,(R Z3051 u127 127)⟩,⟨⟨Z548,Z5261,Z548,Z548⟩,⟨(R u93 Z1490 93),Z6951,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2332 45),Z3382⟩,⟨⟨(R u16 Z733 16),(R (R Z5792 u39 39) u103 103),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1756,(R Z7378 u108 108),Z1756,Z1756⟩,(R u113 Z2554 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),Z6548,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1968,(R Z7749 u108 108),Z1968,Z1968⟩,Z2877⟩,⟨⟨Z455,(R (R Z4894 u8 8) u72 72),Z455,Z455⟩,⟨Z1382,Z6808,Z1382,Z1382⟩,⟨Z2235,(R Z7848 u64 64),Z2235,Z2235⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z567,Z5459,Z567,Z567⟩,⟨(R u29 Z1507 29),Z7029,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2364 109),Z3500⟩,⟨⟨(R u16 Z793 16),(R Z6004 u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7537,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2604 113),Z3799⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4813 u8 8) u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1184 88),(R Z6604 u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7773,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2946⟩,⟨⟨Z499,Z5010,Z499,Z499⟩,⟨Z1413,Z6844,Z1413,Z1413⟩,(R u60 Z2254 60),Z3209⟩,⟨⟨Z585,Z5577,Z585,Z585⟩,⟨(R u29 Z1555 29),(R Z7152 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2475,Z3575⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6192,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1833,Z7589,Z1833,Z1833⟩,(R Z2675 u124 124),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z6252,Z979,Z979⟩,⟨Z1838,(R Z7612 u108 108),Z1838,Z1838⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4819 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1231 88),(R Z6632 u108 108),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2110 109),(R Z7779 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z504,(R (R Z5065 u39 39) u103 103),Z504,Z504⟩,⟨(R u60 Z1423 60),(R Z6849 u108 108),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u60 Z2262 60),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z612 u80 80),Z5606,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7186,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R Z2486 u80 80) u108 108),Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4741 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z6392,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R Z7713 u108 108),Z1871,Z1871⟩,Z2781⟩,⟨⟨Z293,(R (R Z4842 u8 8) u72 72),Z293,Z293⟩,⟨(R u93 Z1293 93),Z6678,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z7807 u64 64),Z2170,Z2170⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z534,Z5217,Z534,Z534⟩,⟨(R u29 Z1471 29),(R Z6866 u108 108),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2320 109),Z3337⟩,⟨⟨(R u16 Z686 16),(R (R Z5726 u39 39) u103 103),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1655 u80 80),Z7344,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2527 49),Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),Z6514,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1951,Z7736,Z1951,Z1951⟩,Z2841⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4872 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z6759,Z1354,Z1354⟩,⟨Z2199,(R (R Z7832 u64 64) u108 108),Z2199,Z2199⟩,(R u60 Z3061 60)⟩,⟨⟨Z556,(R (R Z5285 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1496 93),Z7007,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2337 45),Z3422⟩,⟨⟨(R Z773 u80 80),(R (R Z5830 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u97 97),Z7386,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2575,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4799 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,Z6564,Z1165,Z1165⟩,⟨Z1975,Z7754,Z1975,Z1975⟩,Z2883⟩,⟨⟨Z478,Z4925,Z478,Z478⟩,⟨Z1401,Z6816,Z1401,Z1401⟩,(R Z2240 u108 108),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z573,Z5501,Z573,Z573⟩,⟨(R u93 Z1528 93),Z7128,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2386 45),Z3527⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6020,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1822,Z7543,Z1822,Z1822⟩,(R u113 Z2615 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6288,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1850,Z7625,Z1850,Z1850⟩,Z2748⟩,⟨⟨(R u65 Z233 65),(R (R Z4826 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z6644 u108 108),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u109 Z2122 109),Z7785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2982⟩,⟨⟨Z508,(R (R Z5119 u39 39) u103 103),Z508,Z508⟩,⟨Z1440,Z6853,Z1440,Z1440⟩,(R u45 Z2302 45),Z3310⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5627 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z7245,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2506 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4745 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6412,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R (R Z7717 u64 64) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2785⟩,⟨⟨(R Z297 u72 72),(R (R Z4850 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1310,Z6696,Z1310,Z1310⟩,⟨Z2180,(R Z7818 u108 108),Z2180,Z2180⟩,Z3041⟩,⟨⟨Z541,Z5233,Z541,Z541⟩,⟨(R (R u29 Z1483 29) u61 61),Z6872,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2324 109),Z3352⟩,⟨⟨(R Z718 u80 80),Z5733,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1735 u33 33),Z7362,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2531 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4766 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1125 88),Z6528,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1957,(R Z7741 u108 108),Z1957,Z1957⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,Z6774,Z1359,Z1359⟩,⟨Z2212,Z7837,Z2212,Z2212⟩,(R u60 Z3068 60)⟩,⟨⟨Z560,Z5293,Z560,Z560⟩,⟨Z1500,Z7012,Z1500,Z1500⟩,(R u109 Z2357 109),Z3471⟩,⟨⟨(R u16 Z780 16),Z5980,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1799,Z7493,Z1799,Z1799⟩,(R u49 Z2587 49),Z3759⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4803 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1172 u24 24),Z6582,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z7760,Z2044,Z2044⟩,Z2893⟩,⟨⟨Z489,Z4979,Z489,Z489⟩,⟨Z1406,(R Z6832 u108 108),Z1406,Z1406⟩,(R u60 Z2245 60),Z3195⟩,⟨⟨(R u16 Z577 16),Z5537,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1532 93),Z7137,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2409 109),Z3534⟩,⟨⟨(R u84 Z920 84),(R Z6076 u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1826,(R (R Z7551 u64 64) u108 108),Z1826,Z1826⟩,Z2628,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3886,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6364,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1857,Z7691,Z1857,Z1857⟩,Z2757⟩,⟨⟨Z257,(R (R Z4831 u8 8) u72 72),Z257,Z257⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6654,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2150,(R Z7797 u108 108),Z2150,Z2150⟩,Z2992⟩,⟨⟨Z512,(R (R Z5157 u39 39) u103 103),Z512,Z512⟩,⟨(R u84 Z1447 84),Z6858,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R (R u45 Z2312 45) u61 61),(R Z3314 u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5653,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z7272 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2512 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4751 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z6430,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1930,Z7724,Z1930,Z1930⟩,(R u63 Z2796 63)⟩,⟨⟨(R Z321 u8 8),(R (R Z4855 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1330,(R Z6712 u64 64),Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R (R Z7822 u64 64) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z545,Z5254,Z545,Z545⟩,⟨(R u93 Z1487 93),Z6876,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2329,Z3359⟩,⟨⟨Z722,Z5745,Z722,Z722⟩,⟨Z1752,Z7371,Z1752,Z1752⟩,(R u113 Z2551 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4772 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R Z6542 u108 108),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1963,Z7745,Z1963,Z1963⟩,Z2874⟩,⟨⟨(R u65 Z441 65),(R (R Z4885 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6798,Z1369,Z1369⟩,⟨Z2231,Z7843,Z2231,Z2231⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z564,Z5432,Z564,Z564⟩,⟨(R u29 Z1504 29),(R Z7019 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2361 109),Z3491⟩,⟨⟨(R u16 Z787 16),Z5996,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7524 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2591 49),Z3767⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4808 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 Z1180 88),Z6596,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2068,Z7770,Z2068,Z2068⟩,(R u113 Z2933 113)⟩,⟨⟨Z496,Z5005,Z496,Z496⟩,⟨Z1410,(R Z6841 u108 108),Z1410,Z1410⟩,(R u60 Z2250 60),Z3202⟩,⟨⟨(R u16 Z582 16),(R (R Z5564 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1536 93),Z7146,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u16 Z2453 16),Z3570⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6144 u108 108),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1830,(R Z7566 u64 64),Z1830,Z1830⟩,(R u84 Z2667 84),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4737 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6372,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z1866 u108 108),(R Z7705 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2775⟩,⟨⟨Z282,(R (R Z4838 u8 8) u72 72),Z282,Z282⟩,⟨(R u93 Z1281 93),Z6668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R Z7801 u108 108),Z2158,Z2158⟩,(R Z2996 u124 124)⟩,⟨⟨Z519,Z5211,Z519,Z519⟩,⟨(R u84 Z1456 84),(R Z6862 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2316 109),Z3320⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5666,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7285,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2523 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4756 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z6496,Z1112,Z1112⟩,⟨Z1940,(R Z7732 u64 64),Z1940,Z1940⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z347 u72 72),(R (R Z4863 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R Z6741 u108 108),Z1347,Z1347⟩,⟨(R Z2188 u108 108),(R (R Z7826 u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u60 Z3054 60)⟩,⟨⟨Z550,Z5263,Z550,Z550⟩,⟨(R u93 Z1492 93),(R Z6985 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2333 45),Z3384⟩,⟨⟨Z741,Z5807,Z741,Z741⟩,⟨(R Z1759 u97 97),(R Z7379 u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2555 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4777 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z6550,Z1146,Z1146⟩,⟨Z1969,(R Z7750 u108 108),Z1969,Z1969⟩,(R u88 Z2879 88)⟩,⟨⟨Z459,(R (R Z4896 u8 8) u72 72),Z459,Z459⟩,⟨Z1383,Z6809,Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R Z7851 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z569,Z5476,Z569,Z569⟩,⟨(R u29 Z1508 29),(R Z7036 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2365 109),Z3501⟩,⟨⟨(R u16 Z796 16),Z6006,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1818,(R Z7539 u108 108),Z1818,Z1818⟩,(R u113 Z2605 113),Z3800⟩⟩,⟨⟨⟨Z182,(R (R Z4814 u8 8) u72 72),Z182,Z182⟩,⟨Z1193,Z6606,Z1193,Z1193⟩,⟨(R (R Z2079 u72 72) u103 103),Z7774,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u60 Z2950 60)⟩,⟨⟨Z500,(R (R Z5021 u39 39) u103 103),Z500,Z500⟩,⟨Z1414,Z6845,Z1414,Z1414⟩,Z2255,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z593,Z5592,Z593,Z593⟩,⟨(R u29 Z1556 29),(R Z7153 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2482 u108 108),Z3579⟩,⟨⟨(R Z962 u17 17),(R Z6208 u108 108),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1834,(R Z7598 u108 108),Z1834,Z1834⟩,(R u49 Z2682 49),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3879,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z988 u81 81),(R Z6268 u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,(R Z7613 u108 108),Z1845,Z1845⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4821 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z6634 u108 108),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u109 Z2115 109),(R Z7780 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2965⟩,⟨⟨Z505,Z5069,Z505,Z505⟩,⟨(R u60 Z1426 60),Z6850,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2297 45),Z3304⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5610,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z7207,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2487 u80 80) u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4742 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z6396,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z7714 u108 108),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2782⟩,⟨⟨(R Z294 u72 72),(R (R Z4844 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1304 u81 81),Z6681,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2171,Z7810,Z2171,Z2171⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z536,Z5218,Z536,Z536⟩,⟨(R u29 Z1473 29),(R Z6867 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2321 109),Z3339⟩,⟨⟨Z696,(R (R Z5727 u39 39) u103 103),Z696,Z696⟩,⟨Z1712,(R Z7346 u108 108),Z1712,Z1712⟩,(R u49 Z2528 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4761 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,Z6516,Z1120,Z1120⟩,⟨Z1953,Z7737,Z1953,Z1953⟩,Z2846⟩,⟨⟨(R Z352 u103 103),(R (R Z4874 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z6766,Z1355,Z1355⟩,⟨Z2209,Z7833,Z2209,Z2209⟩,(R u60 Z3062 60)⟩,⟨⟨Z557,(R (R Z5287 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1497 93),(R Z7009 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2338 45),Z3427⟩,⟨⟨(R Z774 u80 80),(R (R Z5833 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z7390,Z1765,Z1765⟩,(R u49 Z2576 49),Z3741⟩⟩,⟨⟨⟨Z141,(R (R Z4800 u8 8) u72 72),Z141,Z141⟩,⟨Z1167,(R Z6568 u64 64),Z1167,Z1167⟩,⟨Z2030,Z7756,Z2030,Z2030⟩,(R u88 Z2884 88)⟩,⟨⟨Z483,(R (R Z4929 u39 39) u103 103),Z483,Z483⟩,⟨Z1402,Z6829,Z1402,Z1402⟩,Z2241,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z574,Z5527,Z574,Z574⟩,⟨(R u93 Z1529 93),Z7129,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3528⟩,⟨⟨Z883,Z6024,Z883,Z883⟩,⟨Z1823,Z7544,Z1823,Z1823⟩,(R u113 Z2616 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z6292 u64 64),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1851,Z7688,Z1851,Z1851⟩,Z2749⟩,⟨⟨(R u65 Z239 65),(R (R Z4827 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6648 u108 108),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R Z2133 u97 97),Z7787,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2989⟩,⟨⟨Z509,(R (R Z5130 u39 39) u103 103),Z509,Z509⟩,⟨Z1442,Z6854,Z1442,Z1442⟩,(R u45 Z2303 45),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5630 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),Z7248,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2507 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4746 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7720,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2786⟩,⟨⟨Z298,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z298,Z298⟩,⟨Z1315,Z6704,Z1315,Z1315⟩,⟨Z2181,(R Z7819 u108 108),Z2181,Z2181⟩,Z3045⟩,⟨⟨Z542,(R (R Z5239 u39 39) u103 103),Z542,Z542⟩,⟨(R u93 Z1484 93),(R Z6873 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2325 109),Z3353⟩,⟨⟨(R Z719 u80 80),Z5734,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1736 u33 33),(R Z7363 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2532 49),Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4769 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,(R Z6532 u64 64),Z1131,Z1131⟩,⟨Z1960,Z7742,Z1960,Z1960⟩,Z2871⟩,⟨⟨Z429,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),Z429,Z429⟩,⟨Z1360,Z6775,Z1360,Z1360⟩,⟨Z2214,Z7840,Z2214,Z2214⟩,(R u60 Z3072 60)⟩,⟨⟨Z561,Z5296,Z561,Z561⟩,⟨(R u29 Z1501 29),(R Z7015 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2358 109),Z3472⟩,⟨⟨(R u16 Z781 16),Z5988,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1800,Z7514,Z1800,Z1800⟩,(R u49 Z2588 49),Z3760⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4804 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1173 u24 24),Z6584,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2047,Z7761,Z2047,Z2047⟩,(R u113 Z2921 113)⟩,⟨⟨Z491,Z4981,Z491,Z491⟩,⟨Z1407,Z6834,Z1407,Z1407⟩,Z2246,Z3196⟩,⟨⟨(R u16 Z578 16),(R (R Z5543 u39 39) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1533 93),(R Z7138 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2412 109),Z3538⟩,⟨⟨(R u84 Z923 84),Z6080,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1827,Z7552,Z1827,Z1827⟩,(R u60 Z2645 60),Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4733 u8 8) u72 72),Z35,Z35⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6366,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1860,Z7697,Z1860,Z1860⟩,Z2768⟩,⟨⟨Z267,(R (R Z4833 u8 8) u72 72),Z267,Z267⟩,⟨Z1254,Z6656,Z1254,Z1254⟩,⟨Z2151,(R Z7798 u108 108),Z2151,Z2151⟩,(R Z2993 u124 124)⟩,⟨⟨Z513,Z5163,Z513,Z513⟩,⟨(R u84 Z1450 84),Z6859,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2313 109),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5654,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R Z7273 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2515 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4753 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u81 81),Z6440,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1931,Z7725,Z1931,Z1931⟩,(R Z2810 u39 39)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4857 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1336,Z6726,Z1336,Z1336⟩,⟨(R Z2185 u108 108),(R Z7823 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z546,Z5256,Z546,Z546⟩,⟨(R u93 Z1488 93),(R Z6877 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2330 45),Z3375⟩,⟨⟨Z724,(R (R Z5763 u39 39) u103 103),Z724,Z724⟩,⟨Z1753,Z7375,Z1753,Z1753⟩,(R u113 Z2552 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),(R Z6544 u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1966,(R Z7747 u64 64),Z1966,Z1966⟩,(R u88 Z2875 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4887 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,(R Z6799 u108 108),Z1374,Z1374⟩,⟨Z2232,Z7844,Z2232,Z2232⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z565,Z5441,Z565,Z565⟩,⟨(R u29 Z1505 29),(R Z7020 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2362 109),Z3495⟩,⟨⟨(R u16 Z789 16),Z5998,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7531,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2602 113),Z3774⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4809 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1181 88),(R Z6600 u64 64),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2070,Z7771,Z2070,Z2070⟩,(R u113 Z2934 113)⟩,⟨⟨Z497,Z5006,Z497,Z497⟩,⟨Z1411,Z6842,Z1411,Z1411⟩,(R u60 Z2252 60),Z3207⟩,⟨⟨(R u16 Z583 16),Z5567,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1553,Z7148,Z1553,Z1553⟩,(R Z2456 u64 64),Z3572⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6148,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1831,(R Z7581 u108 108),Z1831,Z1831⟩,(R u84 Z2670 84),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4738 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z6376 u108 108),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1868 u108 108),Z7706,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2777⟩,⟨⟨Z283,(R (R Z4839 u8 8) u72 72),Z283,Z283⟩,⟨(R u93 Z1286 93),(R Z6672 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z7803,Z2159,Z2159⟩,(R Z2998 u124 124)⟩,⟨⟨Z522,Z5213,Z522,Z522⟩,⟨(R Z1462 u124 124),(R Z6863 u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2317 109),Z3325⟩,⟨⟨Z671,(R (R Z5683 u39 39) u103 103),Z671,Z671⟩,⟨(R u88 Z1641 88),(R Z7291 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2524 49),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4757 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z6500,Z1114,Z1114⟩,⟨Z1943,Z7733,Z1943,Z1943⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,Z6743,Z1349,Z1349⟩,⟨Z2189,(R Z7828 u108 108),Z2189,Z2189⟩,(R u60 Z3055 60)⟩,⟨⟨Z551,Z5264,Z551,Z551⟩,⟨(R u93 Z1493 93),Z6993,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2334 45),Z3385⟩,⟨⟨Z742,Z5809,Z742,Z742⟩,⟨(R Z1760 u97 97),(R Z7380 u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2556 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4779 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6552,Z1148,Z1148⟩,⟨Z1971,(R Z7751 u108 108),Z1971,Z1971⟩,Z2880⟩,⟨⟨Z471,(R (R Z4899 u8 8) u72 72),Z471,Z471⟩,⟨Z1395,Z6810,Z1395,Z1395⟩,⟨(R Z2237 u108 108),(R Z7852 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z570 16),(R (R Z5483 u39 39) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),Z7060,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2382,Z3503⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6008,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1819,Z7540,Z1819,Z1819⟩,(R u113 Z2612 113),Z3813⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4815 u8 8) u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1200,Z6608,Z1200,Z1200⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7776 u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u60 Z2958 60)⟩,⟨⟨Z501,Z5022,Z501,Z501⟩,⟨Z1416,Z6846,Z1416,Z1416⟩,(R u60 Z2256 60),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z594,Z5593,Z594,Z594⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7155 u108 108),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R Z2483 u80 80) u108 108),Z3589⟩,⟨⟨(R u84 Z967 84),Z6212,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,Z7599,Z1835,Z1835⟩,(R u113 Z2708 113),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23434 ok23434)
