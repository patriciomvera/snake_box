import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s37511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 11068316684945203691532) (lf 131954482479200) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663115) (lf 95663954591790) (lf 1663115) (lf 1663115)) (node (lf 68727060930661) (lf 129754184122395) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 1144013269854748688) (lf 16308953267) (lf 16308953267)) (node (lf 7852302357) (lf 9372026952319524274228) (lf 7852302357) (lf 7852302357)) (node (lf 132507192107217) (lf 7305586267904576503816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12147925125) (lf 94562295316515) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558540946620442) (lf 810740296198815784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 137453719142602) (lf 8855355999663247949896) (lf 137453719142602) (lf 137453719142602)) (node (lf 136905775538359) (lf 114359142055956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 810742497369554988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 1130512367516958732) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678910) (lf 8560226106682844512324) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1144046259834699888) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1116988373153349678) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1130537660042870852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 4295254032) (lf 1155085) (lf 1155085)) (node (lf 846776247694688404) (lf 139646432968720) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441649815) (lf 7896125297933001785398) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 7674728314962298044424) (lf 7986913395) (lf 7986913395))) (node (node (lf 188437) (lf 819750793317302307) (lf 188437) (lf 188437)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1117004865827766348) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 135249997512726) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875364007) (lf 6442999872) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 94564442964012) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 129756331606096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 1134999473395925008) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 900818886352961588) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1130537660848177232) (lf 1957999) (lf 1957999))) (node (node (lf 25839664226311) (lf 136350381572112) (lf 25839664226311) (lf 25839664226311)) (node (lf 135801968320663) (lf 1135024762163740688) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 9372026953419035902006) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 135249057988616) (lf 8389566517) (lf 8389566517))) (node (node (lf 1810621) (lf 819754099167117364) (lf 1810621) (lf 1810621)) (node (lf 12819292335) (lf 918826689403387944) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1117024657037197408) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933528) (lf 114360350015526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 139646432993344) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 9371909854331165917228) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 1130517865746268182) (lf 136904835915977) (lf 136904835915977)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 95661806960656) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843385361) (lf 918833286473154612) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485231) (lf 16846258284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10035389073414974177288) (lf 900812289283219496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362510377) (lf 7379472340983537303592) (lf 4362510377) (lf 4362510377)) (node (lf 761939) (lf 1144026463994478656) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 792723703900438542) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 100066497396790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5167980613) (lf 9372080988917983051816) (lf 5167980613) (lf 5167980613)) (node (lf 7315693637) (lf 1130511267736879112) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 1062968271127281752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044931881915941000) (lf 1080976073842098252) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119311039013001) (lf 8855247898978539700270) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579047833768) (lf 1130517866820010022) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 138546787385411) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 1144009971319963694) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429645) (lf 138005085290612) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 3557187621) (lf 100062001020944) (lf 3557187621) (lf 3557187621)) (node (lf 12544308438262711091220) (lf 900819985864589366) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 132507191877809) (lf 90169080578056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838659603) (lf 918841537910636588) (lf 5838659603) (lf 5838659603)) (node (lf 2056381) (lf 810740298346299432) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 8855401035659521736776) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 90170020102166) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368103) (lf 109955995164736) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9371756731943835041836) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 1130533258238197772) (lf 7986864231) (lf 7986864231)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1144050657881211000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9298239972726016966702) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 972886377069330459) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217707533) (lf 109962102112272) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 1117002666804314128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 9298077847537477845046) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 729111) (lf 918841538044854318) (lf 729111) (lf 729111)) (node (lf 1548469) (lf 92365419708456) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 9298239989218691383372) (lf 843877) (lf 843877)) (node (lf 66528440393833) (lf 11812503588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707362447522) (lf 131948912074816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 1144008871808335916) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 1130512368053829652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244303) (lf 129756868477016) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 819749693805658128) (lf 96218744414351) (lf 96218744414351)) (node (lf 114362766901390) (lf 1080962874132135988) (lf 114362766901390) (lf 114362766901390)) (node (lf 69826438291503) (lf 1130533263338471512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1215997189164187654) (lf 138551552344080) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1107986125593821334) (lf 138546787385360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 918844280247222336) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320629) (lf 82472767504396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1564815) (lf 918833285130780707) (lf 1564815) (lf 1564815)) (node (lf 17114325167) (lf 9371864816135868874792) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1144050653250650208) (lf 1925315) (lf 1925315)) (node (lf 136905708339416) (lf 891820490170613828) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 1144008871808598060) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1130534358420930582) (lf 132506789388489) (lf 132506789388489)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 131953275027628) (lf 95663954444304) (lf 131953275027628) (lf 131953275027628)) (node (lf 16174948557) (lf 9371864822732938641460) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 1130538762775740532) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 918841537642201128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 991285) (lf 9150359772062875484200) (lf 991285) (lf 991285)) (node (lf 778315) (lf 1135024762163740736) (lf 778315) (lf 778315)) (node (lf 66528440148023) (lf 11812323342) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414894044026257412) (lf 918834390481076278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 7527055302971760164908) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 972852292208517128) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054703804) (lf 1062977067220303976) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7181033515) (lf 1144026466477916236) (lf 7181033515) (lf 7181033515)) (node (lf 7969930299079227113608) (lf 819750793988456494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 1130534359494672422) (lf 16040960235) (lf 16040960235)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 139651063988320) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9150503890549486485550) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 891820483057057819) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109962438189188) (lf 10939293712) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852171301) (lf 1144014369366392848) (lf 7852171301) (lf 7852171301)) (node (lf 65426780905495) (lf 1080963973643763766) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 91268592222216) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 1080958479508570156) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 9371756729744811786280) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9150666034429723279432) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 972874286602321942) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120685952352403462) (lf 112155286855744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 819749696624312364) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 138000521609230) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 774711497837576208) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 819754092523339828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130534361642156102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 117653515821072) (lf 13758472331) (lf 13758472331)) (node (lf 3691307031) (lf 112156629106704) (lf 3691307031) (lf 3691307031)) (node (lf 1108004270019068054) (lf 9298122883533751631926) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9224480056519836713138) (lf 7969930263337716285448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 729097) (lf 1116988376039227438) (lf 729097) (lf 729097)) (node (lf 2072765) (lf 1144006672785080360) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 9372081008709192351820) (lf 942187) (lf 942187)) (node (lf 8121147497) (lf 129753378816036) (lf 8121147497) (lf 8121147497))) (node (node (lf 1384489) (lf 136347495456832) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 8855355984270085161004) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 1130537656821645332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490065) (lf 129757942218856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 963864884028997648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 7527172400960118521908) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 16846094424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 774711497837576227) (lf 11745222791) (lf 11745222791)) (node (lf 3691421737) (lf 1144046255204073488) (lf 3691421737) (lf 3691421737)) (node (lf 991321) (lf 1117002666804314176) (lf 991321) (lf 991321)) (node (lf 136905641205941) (lf 936845488912203788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 319523) (lf 1116991674574110772) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1080956277062631464) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 9372081032898448162936) (lf 1597603) (lf 1597603)) (node (lf 2072827) (lf 1044943977013116998) (lf 2072827) (lf 2072827))) (node (node (lf 128104984289445) (lf 1144024264971190339) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906183) (lf 9372062976718496792620) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 16845553686) (lf 136905372803273) (lf 136905372803273)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 1144009971319816208) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9298122882434240004148) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 792710509358055432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 1080971124227833896) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 783718698434543656) (lf 516157) (lf 516157)) (node (lf 614427) (lf 138546787385408) (lf 614427) (lf 614427)) (node (lf 69826975031351) (lf 129751902421006) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517145063557) (lf 1080963977066709046) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878649893058) (lf 9150368781461153497132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 1130534357481406472) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 15839133804) (lf 2089087) (lf 2089087))) (node (node (lf 11745452171) (lf 1080981565829988419) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443753096) (lf 819750796135940142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 138001864065092) (lf 16040943787) (lf 16040943787)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1135039055815114819) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 9150548926545760272430) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 1130522266879852612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 95668450738192) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 6442975248) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 900819987475267638) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 972874285662797832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429905047) (lf 1135014320024813612) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 819747497601056808) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9150548943038434689100) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 118757322850326) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100616656707719) (lf 117653516083264) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130533258372415502) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510375) (lf 92363272028176) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 8855256909476329340980) (lf 16040730823) (lf 16040730823)) (node (lf 8855504637150434525356) (lf 972891874627551259) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758734477) (lf 6442999824) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 1144026463994478608) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1135007169977778230) (lf 6510288983) (lf 6510288983)) (node (lf 8389599349) (lf 118756383326216) (lf 8389599349) (lf 8389599349))) (node (node (lf 1548437) (lf 1135014320159031342) (lf 1548437) (lf 1548437)) (node (lf 8523358271) (lf 8855337967672552390696) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9372026971011221946454) (lf 1990885) (lf 1990885)) (node (lf 136905775554793) (lf 1044931881714122790) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046766631) (lf 138546787147840) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 963864884700430380) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 138000521674774) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424537) (lf 134156391448686) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1135001672419213328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 9150485879449511854132) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 1130538761970434152) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898509) (lf 92369916002344) (lf 44531361898509) (lf 44531361898509)) (node (lf 532535) (lf 6420241649148895789096) (lf 532535) (lf 532535)) (node (lf 14564376776) (lf 112156629106752) (lf 14564376776) (lf 14564376776)) (node (lf 1135043461982863540) (lf 7969930265536739541004) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130485978969063432) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 1062963873080770640) (lf 2072701) (lf 2072701))) (node (node (lf 1044931881915957412) (lf 112161125564492) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 7379508373079091216430) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 16845668388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522861))) (node (node (node (lf 1140924421) (lf 3416479) (lf 1140924421) (lf 1140924421)) (node (lf 12282405043) (lf 98962489376784) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1135006070466150452) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171752) (lf 7674512142180183867400) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 9150368779262130241576) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 1144046255204073536) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 8560027921910960783380) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 1116999922186387510) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 810742495222071340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 1130481581190922252) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9371765740242601426990) (lf 1679563) (lf 1679563)) (node (lf 62129722712141) (lf 118759067967576) (lf 62129722712141) (lf 62129722712141)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 11068532865973856059428) (lf 136350381572192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 1080959575597252654) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 138004548419692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308920467) (lf 100059853537296) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262711205956) (lf 9298276004821570879540) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 132507192107185) (lf 7674521149379438624776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 98966046916740) (lf 94568939257900) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 7379508369780556333096) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9150503904843137646664) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 118757188632596) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412490009117514285188) (lf 1144014369366499382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8855247897879028072492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1130517865075179532) (lf 7986815079) (lf 7986815079)) (node (lf 140204511772862) (lf 114362363281476) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1135043453861691459) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1135002771931267118) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42332338626571) (lf 10939269136) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098981675319574692) (lf 918844280247222288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804250415255) (lf 918834385984782390) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896979) (lf 7969876220142187741192) (lf 7986896979) (lf 7986896979))) (node (node (lf 5972877333) (lf 819750800632234030) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 900812289283194920) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1135019264605683788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 792724804888477732) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338427527) (lf 13087014976) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 1080958476085624876) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 138000521658388) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 134154378182736) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 1144006672784883728) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681615) (lf 918833285130879028) (lf 16040681615) (lf 16040681615)) (node (lf 62129856929839) (lf 1130538760359821392) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9961448974183116652550) (lf 136352529055760) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855784546461073558) (lf 1144031961552699408) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 9298276005921082507318) (lf 6510288983) (lf 6510288983)) (node (lf 7852564533) (lf 792711609138135052) (lf 7852564533) (lf 7852564533))) (node (node (lf 120958896734348) (lf 98960341893155) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564855) (lf 8855355982071061905448) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1135039055815114848) (lf 1892547) (lf 1892547)) (node (lf 136905708437736) (lf 118758396592166) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7046766601) (lf 139651063988288) (lf 7046766601) (lf 7046766601)) (node (lf 99135164195684672269221896) (lf 1080958476085887020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 1130522263792844822) (lf 136904835915945) (lf 136904835915945)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3162487) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849705) (lf 900815587817930768) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192721) (lf 8855355988668131672116) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 1130537662861443182) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250851340) (lf 900827139132686376) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 532533) (lf 7527046293573482151976) (lf 532533) (lf 532533)) (node (lf 761931) (lf 117654187327552) (lf 761931) (lf 761931)) (node (lf 69827109511283) (lf 792724803412082702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274414894044227608610) (lf 100060054945846) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6778626117) (lf 6641611587432091074604) (lf 6778626117) (lf 6778626117)) (node (lf 7852564549) (lf 891787497707888648) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 1098997068146311256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400875) (lf 1117004870861127756) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 9150395804158429397038) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 1130522264866586662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 138551552344160) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 900815589428756526) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 138005219508342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 900812293645844612) (lf 3473791) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412517) (lf 1080963973643681808) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 918834384642506806) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 792724803009429512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659591) (lf 963864884029186092) (lf 5838659591) (lf 5838659591)) (node (lf 1564851) (lf 8855247895680004816936) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 9298122893429356281928) (lf 761933) (lf 761933)) (node (lf 136905775440055) (lf 7305658333195195957270) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 56628540203047) (lf 109964249595968) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 819749694476828716) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 129755526299716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1144052854756982908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9298276001523035996206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1130522267014070342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887652990688889487364) (lf 109964249595920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098981675319459988) (lf 1135017065582231568) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 9371864823832450269238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 172041) (lf 963865983540813870) (lf 172041) (lf 172041)) (node (lf 16980091061) (lf 1080956277062369320) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 9372026965513663807564) (lf 942181) (lf 942181)) (node (lf 66528440393817) (lf 9002902910864219226148) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8486285992611741450374) (lf 131954482479168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 7527172396562072010796) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1130522263658627092) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 130856380121176) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 94562295316496) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855844003982) (lf 1116991671687970868) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503521126143666995246) (lf 1130534362850115672) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 139648916504592) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220062870) (lf 139646433230864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 963880277192015936) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 792723703766220812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12751913102) (lf 98966986031156) (lf 12751913102) (lf 12751913102)) (node (lf 2089151) (lf 8855401018067335692328) (lf 2089151) (lf 2089151)) (node (lf 1925283) (lf 1144052852273938528) (lf 1925283) (lf 1925283)) (node (lf 136905574121688) (lf 1044942877501489220) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 97318121824393) (lf 1117002669690388552) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013063) (lf 9298239971626505338924) (lf 119311039013063) (lf 119311039013063)) (node (lf 132506789388457) (lf 1130537656955863062) (lf 132506789388457) (lf 132506789388457)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027624) (lf 1080959575597105168) (lf 131953275027624) (lf 131953275027624)) (node (lf 16174948553) (lf 963869282746941492) (lf 16174948553) (lf 16174948553)) (node (lf 17114718383) (lf 16846323828) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 92369916264488) (lf 10134659219) (lf 10134659219)) (node (lf 532521) (lf 9297933724652820332584) (lf 532521) (lf 532521)) (node (lf 778267) (lf 1144031961552699456) (lf 778267) (lf 778267)) (node (lf 69826975260759) (lf 7969930266636251168782) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413531813) (lf 963877534855512118) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 7895990184446622285868) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1130522262853320712) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054572732) (lf 1071984266475061352) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11745468587) (lf 1144026463994478659) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 7379517380278345973806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1130537658029604902) (lf 15906726091) (lf 15906726091)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 1117024657037197347) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9298077843139431333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 131954482479139) (lf 1138699) (lf 1138699)) (node (lf 7852171285) (lf 109955995140112) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215151174) (lf 1116992771199598646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 882802293115224072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782145171) (lf 1080971124496269356) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 819747495453573160) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 9372081006510169096264) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 11812388886) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059377319) (lf 112163272884288) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 8855256905078282829868) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 1130517865209397262) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 127556637229126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 783718697226534928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027415751) (lf 7379517383576880857140) (lf 14027415751) (lf 14027415751)) (node (lf 139104127393965) (lf 1130537660177088582) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 117653516083216) (lf 112711552835723) (lf 112711552835723)) (node (lf 7986405415) (lf 1080976068271767568) (lf 7986405415) (lf 7986405415)) (node (lf 1108004270018969750) (lf 9371909859828724056118) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275651919880) (lf 1116999921649516590) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 7527172394363048755240) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1080981565830070358) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077785) (lf 130852890460196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2751782949) (lf 136352529055808) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 9150503889449974857772) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1130538756333289492) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522833) (lf 130857453863016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 94564442800144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 7896107282434980642868) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 1130533264412213352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171591) (lf 774711505823563816) (lf 1171591) (lf 1171591)) (node (lf 450613) (lf 1135043453861691408) (lf 450613) (lf 450613)) (node (lf 6510288969) (lf 1135017065582231616) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 972874285931233292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 1116991671687995444) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1116985074618466344) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 13288996934) (lf 2089211) (lf 2089211))) (node (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 9372080991117006307372) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 1044925280483049499) (lf 136905372803241) (lf 136905372803241)) (lf 3440941))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187603) (lf 819754091852234768) (lf 3557187603) (lf 3557187603)) (node (lf 712787) (lf 9371909858729212428340) (lf 712787) (lf 712787)) (node (lf 62129856946257) (lf 76974940848136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 1116999921246863400) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 7379481348182792060968) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 139646433230912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65427854778423) (lf 792716007721582612) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 125906229469349) (lf 1080963973643788342) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 9297942734051098345516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 1130537656016338952) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529118) (lf 15973351534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772016811) (lf 1080981571400237142) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 138001998282822) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1135039060579942512) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 107214061027344) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 131948912050192) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 8855337975369133785142) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367650955440) (lf 1044931879700856840) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118209782145159) (lf 1144008874291871788) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 8855256902879259574312) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 9298122895628379537484) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 127553416003606) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005875314855) (lf 117660831105088) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 900814488306450476) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 16845488142) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 8707836094666878156880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 97318524510351) (lf 918826688060915728) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 9150404814656219037748) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007368015970476) (lf 1044949469739221019) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891447050372) (lf 13087014928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 117654187327504) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 1144014369366736950) (lf 5973401673) (lf 5973401673)) (node (lf 68727597867061) (lf 127552476479496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1810581) (lf 1144009973803499566) (lf 1810581) (lf 1810581)) (node (lf 4228309039) (lf 9150485872852442087464) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9298276023513268551766) (lf 1876163) (lf 1876163)) (node (lf 136905775554777) (lf 1062946280223637542) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241161) (lf 138551552344128) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 8855401020266358947884) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803303) (lf 882787994900324374) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 135255903092846) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1144008871808172048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 9298059832039456702516) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 16846225512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898505) (lf 107213658521640) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120705079) (lf 6641602578033813061672) (lf 8120705079) (lf 8120705079)) (node (lf 16644776150) (lf 1080976068271767616) (lf 16644776150) (lf 16644776150)) (node (lf 1117027414004498612) (lf 114358605185036) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9298239969427482083368) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 1071971072335528016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8560081976655523119240) (lf 112156629106755) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 7527082325669036064814) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 138000521805862) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359023))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 22541129293829) (lf 22541129293829)) (node (lf 12148170899) (lf 1080962874132037648) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 1144013269855109172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657386792662171728) (lf 81372987424776) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 172051) (lf 1144021519011135528) (lf 172051) (lf 172051)) (node (lf 516139) (lf 9297942731852075089960) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1135043453861691456) (lf 1728715) (lf 1728715)) (node (lf 113039213253971785714155574) (lf 972874286468104212) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 125905692565637) (lf 1135007172595253302) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130485979237498892) (lf 15369543845) (lf 15369543845)) (node (lf 115457101795695841518534718) (lf 8560181070686570725444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 24741897609229) (lf 1144031961552699459) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 900815587818078254) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 138003206242392) (lf 68726792478797) (lf 68726792478797)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 136352529055840) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 1116988373153087534) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 130853695766555) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 8929043885775664726162) (lf 900819985864507408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672228290580) (lf 9372062981116543303732) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 132507192074449) (lf 792723703497785352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 94562496806956) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 7527082322370501181480) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 9298077857433082495048) (lf 794717) (lf 794717)) (node (lf 140204444672215) (lf 129752305074196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526037914533249156) (lf 1144021519950659638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 9150395803058917769260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1130522263121756172) (lf 7047274567) (lf 7047274567)) (node (lf 140204511707326) (lf 8560262135479863541828) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1135043458626453624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 1144009971320225838) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 16845930564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740152582149) (lf 4496818192) (lf 24740152582149) (lf 24740152582149)) (node (lf 1098981675319574676) (lf 963880277192015888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 8855355989767643299894) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 188425) (lf 95668450885678) (lf 188425) (lf 188425)) (node (lf 8389107757) (lf 918826688061112360) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1144026463994642508) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 91270471270436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875298439) (lf 131948912050211) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874311) (lf 1116987273641459756) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 882786895388696596) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 135253889826896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 131404458762415) (lf 783720896249823248) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 963869282075672628) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 16846028880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215980696489771014) (lf 138549404860432) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1107989974220161190) (lf 131948912312336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 9372062982216054931510) (lf 5973401673) (lf 5973401673)) (node (lf 112434676557187077582389300) (lf 8559928838321111941132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237135) (lf 98966985769012) (lf 1237135) (lf 1237135)) (node (lf 17114325175) (lf 9150503887250951602216) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1144046255204073568) (lf 1892515) (lf 1892515)) (node (lf 136905708437720) (lf 129753513033766) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 1116987273641721900) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 1130531059885998102) (lf 128108608430249) (lf 128108608430249)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3228023) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 918829986595848208) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226405969936) (lf 9150503893848021368884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 1130538762373087342) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023080250851336) (lf 918826688060915747) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8120705077) (lf 7895981175048344272936) (lf 8120705077) (lf 8120705077)) (node (lf 761883) (lf 1080981565829988416) (lf 761883) (lf 761883)) (node (lf 69827109511255) (lf 936845489046421518) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274378863047984037892) (lf 107214598045750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947781) (lf 6715398563727063498796) (lf 5167947781) (lf 5167947781)) (node (lf 7852564517) (lf 1130512367248523272) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 1108004267401068632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154485291) (lf 1135019267223158860) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 9297969756748374245422) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 1130531060959739942) (lf 1925227) (lf 1925227)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 139648916504672) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 7896125293534955274286) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930162339885) (lf 1441819) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 900812293645844612) (lf 3506559) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412501) (lf 1116992771199516688) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 963870381587300406) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856689) (lf 7305658325498614562824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838921751) (lf 94568939520044) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 9150395800859894513704) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 1135017065582428232) (lf 1024093) (lf 1024093)) (node (lf 136905775308983) (lf 91269531746326) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88859811084653856798556166) (lf 112155286831139) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 7527091331768779194412) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 16845471756) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 8560226107782356140102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1144052852273938499) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9372062977818008420398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 112161125400592) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 1144024264971190288) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 8855401025763917086774) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972860937) (lf 95668451147822) (lf 5972860937) (lf 5972860937)) (node (lf 1548461) (lf 1116985074618204200) (lf 1548461) (lf 1548461)) (node (lf 876647) (lf 9298276018015710412876) (lf 876647) (lf 876647)) (node (lf 8121147509) (lf 114360215797796) (lf 8121147509) (lf 8121147509))) (node (node (lf 8486322021408760414342) (lf 136347495432227) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 9298059827641410191404) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1130533258775068692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 134154915053656) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 900814488306286608) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855843971214) (lf 1135006070465888308) (lf 130855843971214) (lf 130855843971214)) (node (lf 140203907735787) (lf 1130537661385048152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171595) (lf 139646432993296) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 1117024657037197328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 109957605818432) (lf 794713) (lf 794713)) (node (lf 139104933028069) (lf 8560027917512914272268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1335331) (lf 98962489499700) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 9298122875837170237480) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 9298276037806919712880) (lf 1990851) (lf 1990851)) (node (lf 1024123) (lf 13154779204) (lf 1024123) (lf 1024123))) (node (node (lf 128104984289447) (lf 1117002671837872200) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 9372026947921477763116) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 1130538756467507222) (lf 136904835899593) (lf 136904835899593)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (node (lf 131953275011240) (lf 1116988373152940048) (lf 131953275011240) (lf 131953275011240)) (node (lf 132505178579145) (lf 8855401024664405458996) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 16846340214) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 107213658783784) (lf 12013707411) (lf 12013707411)) (node (lf 991297) (lf 9371720700947792756776) (lf 991297) (lf 991297)) (node (lf 680011) (lf 131948912312384) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 114358739402766) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95119098552453) (lf 100066497658934) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907571875973) (lf 783720899605282860) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1130531058946473992) (lf 15638241477) (lf 15638241477)) (node (lf 1139548160517701820) (lf 15570698344) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11611234443) (lf 1144026468625399884) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 7527091332868290822190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1130538757541249062) (lf 15906726059) (lf 15906726059)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 1117024659922944112) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 9371864819434403758126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 1130517868833275972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 92369915805712) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 112155286831120) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1135007169977516086) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587504) (lf 891809492369981448) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 963882476886474828) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 108861718052886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96218610196615) (lf 117653516058659) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023044231) (lf 9150404810258172526636) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1130522263255973902) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 810740295393411088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040730827) (lf 7527091336166825705524) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368016167116) (lf 1130538759688732742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988677) (lf 117660831105040) (lf 11610988677) (lf 11610988677)) (node (lf 7986405399) (lf 1117004865827602448) (lf 7986405399) (lf 7986405399)) (node (lf 1108003719927611542) (lf 1080963973644025910) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566579) (lf 114358336749576) (lf 8389566579) (lf 8389566579))) (node (node (lf 221203) (lf 1135002774548742190) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 7896107275837910876200) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1144031961552781398) (lf 1892581) (lf 1892581)) (node (lf 8121131113) (lf 936845490657034278) (lf 8121131113) (lf 8121131113))) (node (node (lf 22542605918217) (lf 138546787123235) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 9298077842039919706156) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 16845537300) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391763) (lf 134156257230956) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1080958476085461008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 900818887963639860) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 1130534363923857512) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433743) (lf 783718705078321192) (lf 1433743) (lf 1433743)) (node (lf 8120623157) (lf 1144050653250650128) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 1144024264971190336) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863588) (lf 1062946278478807052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1368227) (lf 1116999922052169780) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1134999473396383784) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130481580922486792) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 972891880533196880) (lf 2056435) (lf 2056435))) (node (node (lf 128104984289417) (lf 963882476215304227) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 6715425586424339398702) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1130531060825522212) (lf 132506789159081) (lf 132506789159081)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 98960341893136) (lf 3691405331) (lf 3691405331)) (node (lf 679955) (lf 1080962874132398132) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 792711608869699592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 14161436819) (lf 14161436819)) (node (lf 499755) (lf 7895990182247599030312) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1117024657037197376) (lf 1810643) (lf 1810643)) (node (lf 113039213253971786519593046) (lf 7674521155976508391444) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 125905424130181) (lf 1080971125167358006) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 9371729710346070769708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1130538755527983112) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529086) (lf 16376004724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15771984011) (lf 1117010368419266646) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 9150404811357684154414) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 138002669371472) (lf 1941613) (lf 1941613)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 1144046257687216240) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 9371909855430677545006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1130533261996294212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 107214463729680) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 136347495432208) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 9150485880549023481910) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 11812274184) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870385950048390) (lf 1144008871808360492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 9150404808059149271080) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 9371909871923351961676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 129752439291926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127004935774343) (lf 6442975267) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964805) (lf 918828887084367916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1130485979774369812) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 118761215164496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221931) (lf 1080956277062172688) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730767) (lf 9297978767246163886132) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 1130531063778312272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 131952334995472) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 1080981565829988368) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 9150666024534118629430) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 130851011411976) (lf 8121131061) (lf 8121131061))) (node (node (lf 1548429) (lf 1144009971319988270) (lf 1548429) (lf 1548429)) (node (lf 8523341879) (lf 9298059825442386935848) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 9372062999808240975958) (lf 1876131) (lf 1876131)) (node (lf 136905775456473) (lf 11812519974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2751766537) (lf 139646432968739) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 9150548925446248644652) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 1130511268676403222) (lf 132506789404873) (lf 132506789404873)) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 810743593928343568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 9371846808334429126708) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 1130534364192292972) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 900812289282998307) (lf 44531361882121) (lf 44531361882121)) (node (lf 450601) (lf 6715389554328785485864) (lf 450601) (lf 450601)) (node (lf 16644776136) (lf 1117004865827602496) (lf 16644776136) (lf 16644776136)) (node (lf 1135041812513980596) (lf 118756651761676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29140078370853) (lf 1144021519816441908) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9298275998224501112872) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 138000521560072) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 13960085584) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1044928033423917192) (lf 112163273048140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 7896017207143898185774) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 1130511269750145062) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408175))) (node (node (node (lf 2751602697) (lf 3473789) (lf 2751602697) (lf 2751602697)) (node (lf 16308936883) (lf 1116991671687872528) (lf 16308936883) (lf 16308936883)) (node (lf 7852466245) (lf 9150666023434607001652) (lf 7852466245) (lf 7852466245)) (node (lf 1657386792662138960) (lf 6124994647185017716744) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 434197) (lf 783720896249823267) (lf 434197) (lf 434197)) (node (lf 516123) (lf 9371729708147047514152) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1144050653250650176) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 11812372500) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229436549) (lf 1135007169977540662) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 7527082324569524437036) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 1130494775330652172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204310388927) (lf 108864805060676) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59926403964941) (lf 1144031966183538774) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 918829986595995694) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 127555160834075) (lf 68726792478765) (lf 68726792478765)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 138549404860512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710789) (lf 1135002771931004974) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 138004682637422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92368171745412) (lf 3408255) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482805) (lf 918834384642424848) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711205908) (lf 9372080995515052818484) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 132507192074417) (lf 9002749773083725561864) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691175955) (lf 107213926957100) (lf 3691175955) (lf 3691175955)) (node (lf 1548459) (lf 7896017203845363302440) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 134150351650836) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113556504708) (lf 109962102112320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 9297969755648862617644) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 1130531059214909452) (lf 7047274535) (lf 7047274535)) (node (lf 1148555360443678910) (lf 118760409858116) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 1144050653250650179) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 9150666020136072118318) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1130517868967493702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42332338626565) (lf 13086752784) (lf 42332338626565) (lf 42332338626565)) (node (lf 1098977826827436180) (lf 1080973869248479248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 9150503894947532996662) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877321) (lf 107214061174830) (lf 5972877321) (lf 5972877321)) (node (lf 12685058221) (lf 963862685005905960) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 9150666036628746534988) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 1044931881579905060) (lf 2039929) (lf 2039929))) (node (node (lf 6715398561535624495238) (lf 131952334995520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 1135001672419377196) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1130511268542185492) (lf 15503777959) (lf 15503777959)) (node (lf 3211535) (lf 127557845188696) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 810742494416699408) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844004038) (lf 98962489475124) (lf 130855844004038) (lf 130855844004038)) (node (lf 69826438324271) (lf 1130531064315183192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448974183116652550) (lf 138546787147792) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1107989974220161174) (lf 136347495694352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 9372080996614564446262) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028083) (lf 5534689831825006821388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564823) (lf 107214463828020) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 9298077839840896450600) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1135043453861691488) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933528) (lf 130853024677926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 92919941079177) (lf 963880284506996808) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 1135001672419639340) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803301) (lf 1130533258909286422) (lf 136905372803301) (lf 136905372803301)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 97318457409704) (lf 963865983540641808) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027432137) (lf 9298077846437966217268) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 16846274670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080250834952) (lf 918826693899681832) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 434217) (lf 774711501327269928) (lf 434217) (lf 434217)) (node (lf 778323) (lf 1117010363385823296) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 972874286065451022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 783720897457799212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130517864806744072) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703836) (lf 14496956504) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3020251147) (lf 1135019269370642508) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443769540) (lf 9371756733043346669614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 139646433230915) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 918829987938271278) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 2056368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109962438189190) (lf 3539327) (lf 109962438189190) (lf 109962438189190)) (node (lf 3557072917) (lf 1135007169977434128) (lf 3557072917) (lf 3557072917)) (node (lf 48934106488855) (lf 100062001102902) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 9002758780282980319240) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159251) (lf 107213927219244) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 9297969753449839362088) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1144024264971386952) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 936845489583292438) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120682653817520134) (lf 112161125400640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 7896026213243641315372) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130494775464869902) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 114362497499206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 9372080992216517935150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1130533262130511942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 112163272884240) (lf 11610988683) (lf 11610988683)) (node (lf 3691405335) (lf 963882476215304208) (lf 3691405335) (lf 3691405335)) (node (lf 972895731106496662) (lf 9150548930943806783542) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 729109) (lf 107214061436974) (lf 729109) (lf 729109)) (node (lf 16980091053) (lf 1134999473396121640) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 9372062994310682837068) (lf 942183) (lf 942183)) (node (lf 66528440295513) (lf 118758262374436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8486322024707295297670) (lf 136350381572160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 7896125292435443646508) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487820872) (lf 1130534358286712852) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 135254426697816) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 918828887084204048) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855441318030) (lf 1144013269854847028) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 1130538760896692312) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 139651063988240) (lf 11745222795) (lf 11745222795)) (node (lf 4362526773) (lf 1135039055815114768) (lf 4362526773) (lf 4362526773)) (node (lf 729161) (lf 1080973869248479296) (lf 729161) (lf 729161)) (node (lf 139104933028021) (lf 792724803277864972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 303139) (lf 107214464090164) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9371909852132142661672) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9372081028500401651824) (lf 1990819) (lf 1990819)) (node (lf 1040507) (lf 936857585956028486) (lf 1040507) (lf 1040507))) (node (node (lf 97318121808009) (lf 1135017070347386952) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 9298276000423524368428) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 10066550806) (lf 136904835899561) (lf 136904835899561)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 1135002771930857488) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 9150548929844295155764) (lf 131955422757064) (lf 131955422757064)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1080956280485314600) (lf 14161191059) (lf 14161191059)) (node (lf 991273) (lf 6715398561528040243240) (lf 991273) (lf 991273)) (node (lf 679963) (lf 136347495694400) (lf 679963) (lf 679963)) (node (lf 69826975162455) (lf 118756785979406) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125905692598437) (lf 107214598307894) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 8855220876281263800364) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 1130533257969762312) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 1071986465498316908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15772000427) (lf 117654187327555) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 7896026214343152943150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 16845684774) (lf 16040943819) (lf 16040943819)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1117024662070427760) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 8855401021365870575662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 972885277557686299) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 94568939094032) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 117653516058640) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1144014369366474806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8892402629997261095088) (lf 936845488643768328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 7527091329569755938856) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 8855401037858544992332) (lf 6510338135) (lf 6510338135)) (node (lf 140204310192311) (lf 114359276273686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005338443943) (lf 117658683621440) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 9297978762848117375020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130531059349127182) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 819747494782369808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415695) (lf 819754094670823476) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007368016167084) (lf 16845946950) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472325) (lf 10939531280) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258023) (lf 1135019264605519888) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1116992771199860790) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 8560262102494514708488) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220749) (lf 1135002771931029550) (lf 1220749) (lf 1220749)) (node (lf 4362592303) (lf 900812290893873192) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9298239994716249522262) (lf 1925349) (lf 1925349)) (node (lf 8121032793) (lf 972874287676063782) (lf 8121032793) (lf 8121032793))) (node (node (lf 2751782921) (lf 138549404860480) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 9371864818334892130348) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487591464) (lf 1130494776001740822) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522835) (lf 135255768875116) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1116987273641295888) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8855337974269622157364) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1130537662458789992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 810740302842593320) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362526761) (lf 1144052852273938448) (lf 4362526761) (lf 4362526761)) (node (lf 136903762043081) (lf 963882476215304256) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618513076) (lf 11812306956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1400995) (lf 1144013269854748707) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1144006672785342504) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130484879457419272) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 1044949474571255888) (lf 2056427) (lf 2056427))) (node (node (lf 792726454291169416) (lf 963882483530252364) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311039013061) (lf 810743594733699118) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835670185) (lf 1130537657895387172) (lf 136904835670185) (lf 136904835670185)) (lf 3506477))) (node (node (node (lf 1140924423) (lf 3391869) (lf 1140924423) (lf 1140924423)) (node (lf 7717937171) (lf 900818886352863248) (lf 7717937171) (lf 7717937171)) (node (lf 16309215443) (lf 1116991671688233012) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 792714907404632072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 945853788350218387) (lf 1135014319756378152) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499739) (lf 783718700582027304) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1135039055815114816) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519461942) (lf 7969669061156398088212) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 99517413499013) (lf 1116992771199623222) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 6715425585324827770924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 16845438984) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 16510222454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8633859947400709554314) (lf 1135024762163740739) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 9297978763947629002798) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930667) (lf 118759067680795) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 1144046255204073539) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1080959575597514798) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1130534361507938372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 909820592747806859) (lf 100066497314832) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322458773) (lf 138546787123216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 9371846809433940754486) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 1543675913) (lf 1144021519279570988) (lf 1543675913) (lf 1543675913)) (node (lf 8389140541) (lf 9297978760649094119464) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 1080976068271931468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 130851950936086) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100617059360903) (lf 10939531328) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 963864884029161516) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130493676355878932) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 127557308317776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 105015240155303) (lf 1116985074618007568) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681671) (lf 9371765743541136310324) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007367613317292) (lf 1130534362313244752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 25839664226315) (lf 131954482479120) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015642742935) (lf 1117010363385823248) (lf 105015642742935) (lf 105015642742935)) (node (lf 729175) (lf 9298239977124063477814) (lf 729175) (lf 729175)) (node (lf 8389566565) (lf 134149546344456) (lf 8389566565) (lf 8389566565))) (node (node (lf 1810573) (lf 1144021519413788718) (lf 1810573) (lf 1810573)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 9372081014206750490710) (lf 1925351) (lf 1925351)) (node (lf 136905641238745) (lf 9002902911963730853926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7046766629) (lf 139648916504640) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 9298122878036193493036) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1130512368188047382) (lf 132506789404841) (lf 132506789404841)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 97318524526761) (lf 819750793317302288) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750363153) (lf 7896125296833490157620) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1130537662727225452) (lf 17114718443) (lf 17114718443))) (node (node (lf 1224988445433233416) (lf 900812295390167080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 991287) (lf 774711499179786280) (lf 991287) (lf 991287)) (node (lf 778333) (lf 1135019264605519936) (lf 778333) (lf 778333)) (node (lf 1135043461982748852) (lf 129751768203276) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29140078338053) (lf 100059853537315) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 882780298318929928) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 1044953872617767000) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1044931881915957384) (lf 1080976071694614604) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668971721) (lf 810743596881182766) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 1130512369261789222) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457327))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 12282388627) (lf 1135006070465789968) (lf 12282388627) (lf 12282388627)) (node (lf 5973254165) (lf 9298239976024551850036) (lf 5973254165) (lf 5973254165)) (node (lf 1657386792527921232) (lf 792716006916276232) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12147925139) (lf 819749701120606252) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 6715425583125804515368) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1144052852273938496) (lf 2056395) (lf 2056395)) (node (lf 136905775538391) (lf 8560226080294565445652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6641602578041397330052) (lf 1135014320695902262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 7896017206044386557996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 138000521592844) (lf 1892455) (lf 1892455)) (node (lf 140204511772910) (lf 7969930296323065118788) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 59926403915789) (lf 131952334995552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 963865983540789294) (lf 1925323) (lf 1925323)) (node (lf 59930564993069) (lf 138004279984232) (lf 59930564993069) (lf 59930564993069)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p37511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164439690e6a0831464820484d90e62132889c3f90a0121464338850a2230e64044510f80720232886c03d01111f8644287e10601442e11e8316a2130c9c15451078d4a1c6a882c2b121bd3fce0aa8ff2a20700e404450e7a1161a8437c90e70f99439638682c89073017441c50d980ba436484548038e1a12ca1bbc35706ed1ea601c8086818f0e0406387a910051fde3fb887300ba4392880c037010d43fe01b8088a1fb0ac40c750fb89f612b241cc83921aa422a87cc3f90895422e0a8908aa16b179c30943d18b320d641e890b4a1ef090481a50f586a20ae486090df21ab435440250f3894a140286cd0d90f9943c62c58380a1df08ec107809b03ed43b637e8552a1d7014c41c50e98d520c5a873c7e510d920ee439883b0a65416e31a86390eca416a0d6c1550359218e4388862a1cb200484343db8ada0f6a871c15100a2422e2c8908aa1c317a431c50c989160ab408e43db86ae0f6a37dd0c90c691bde0f983168a5f1bec29786f687b701141ed50df82a2164c0c750dd90f220b428f43db87b60dda86dc80521aa063286cc7e5100e421a41cc3510b1e12341c1421b800e005c41c420d8436083418b50d787d6137286ac8290f95434e2a3866ca1a3155c2da449d893a1402867c5b5219b0e04865d067108543262a386d486ff0d441bf507386b20f2483950c78d4a15dc2a950c589ba0e1c26d50758aee41d2861c35710710aae15c82aaa183163c24883828f3f20a43cf50bf80c20232165c5a300ca0e5a164c2c906160b2a85ec0370e4500c60a78030a1771b5413e863e8557054415550b98076019404650b7823a002c04447c982a20acc0dc818f20fa16da061c0c30f921ea643387a8a16b12841cb42ab8b0e01640c742a785560c1415350b3870e12b27f9c0711fe542c632c877ea00b0d2480250afa15a31341928b78a15b0c7c18d831d170d42ae01b8087002202ea854c707206d429e17086dea14b054c01f817e8dbf0bbc1758c4a8db30fe4224463f8dbe14e436c463b8c7e14dc31d50a38e9a143c054904f0c1e081c850c87d0fab21743ea47d98fe61f6284fc5850b6942760f28236a1370b040ec50998d4a1b5a84bc3410585425629a85370cd93d6607581028e47025c05d471f8e3e15043914f579eb23d6c3388f56a12705540d7c5a5035d424622d86031f41423e1ab857b06f121864398860a11b055c0f68022a0f7014c83d508b8566063a844c0150aa5421e2c9838186a20e02842c35100ba0e0a841c279062d42060aa85a10aa51e763f8879ca0ff1af435c8a7ea0fb1fc4421507b86a20e0404087ff10e21e7283cc28f1b6141de241886f90f6206643788189f9f1d347e7507586ae0f74839c03d06ed41c62a987550d561402837c5950bb521de16f82ed19111e4e43b879320db20b4290506b8a121d6a1b3c34f06cd0df61a8837ca0d31ef4833c8710ffd41961598b1482cb053c0b2475d8e9a1d72831c061011141860ec81e1032a02223adc74d0eb541663aa9058a0bf0d3c2ad83b106cd41763d287c0a0b7083c18b50598d4e1402018c28f0aba00c40b350578ab60ed42da505586961e1220ec41d0a41414e3a987170f0540be19b902ea0a31d3c3728772a09f0c943078760a09b0c7c284851709c7148c20ec34d106620d43f744198832138c20e504b8a0a132428e50498a1e180c7e7476d8a221db2048c7510ed61db435285710aa5023e0488007011d411e0228372a08b12a428050438ea61bf43c150418a461de481fcfc910551ee643787b8a07b0d243c0503b8ade07242ee50398aba059280fc359203d40de1a28780a06b05542cd81cd035514ae37c852b0b6940ce1408316a06309e4162502f863e0d32816c045020540ae4388842a05303ac08e502786ae0de42338376a04b408c2da44338866129c28050238f7e21123fdc8290ff51efe43987bea0431a94390501f89420f2c1cb501d81da0c5a80dc0eb0f87010c14f81028f231e443e1423f847e08e418b5019853215e435486dca02f05b401150118876404280ac64104b1404e2ba8638a02310e412c47878ea606bc2d085a50f0d403e2d281aca01b05540d7500b83d6097c12c500981aa0962800c3f92001401e4118522a00b1d4c3358784a00705542d381aea003119c2164fff8bea080a3d2c8670f493ff62ad85610cfd213e433884e9ff71a9436a4ff986563fde3a8876c9feb21cc3fb4ff38b4e06b240fc885103d1f4643c87d090473f2c4164821906a208a3cac79510411e063a987809fe31fdc43988449fdf0ce419f8bfa9f8b14cc7e2884a8d771aec191875e9fdb17a431b485790ae19ea7f5c1eb04a9178e29a871c8bc3178429a85e29107167438e485b8cfa215e441888510ad1e5e3cb885a9fd3055c0ac83169fcf07ac1144fe587fa14023d8c751065e18cc3b747998f321ec27f1c16b064e088a5d6c31f063a2eb27f0c35b06ba14027efc473092d3f367e6867e9fbb18141034fdb84f23f660f58327062d3f5e7e587e89fab0c9c1158fd3845205ac13548398aee0dda3f8c8710f891e6e3cd87f08f171e2c41c85328fbf21743ef4fd1846e215c3edc8850fb53f3e33d87611f9b21647e5c87910ed3f2644288829f8f14cc4218fc590e220e27e1c34d1f83220c44287e69f7f0bec103452787f610aa292c52709be14927dec3ff088d) (ReplayFast.packedGroup 6 0x47be1888224a3db143435c875ea3d71bc43bb51e98dce1dda410c8211119479e3f2887e9e1715e40c04e8d90fa203420d417f808605fa740c19304a539f67858e8100ba016c73e4e819e163a3402c8e809e17013c02880531e1547962b7803b0305478e27a8878a3c3164c0c651238db61b5413c9122a3bf03b4142425180d209428eec6850bb9413e034904ea3b7161c39b9056a3b3151c36d51d78fc21f3c10351d5807e060a8e9c6a9050947460218579053e06128e7c04106e547361e38376a39715dc1bc51c983ee0c5a424c5470a6e1b6a026c027009a21228e3c57b238d47162bd91c4a38f0f5c8e2c04706ed470e24c8500a267160489950c3808a430a8e0c4410a0146f614891bca37f159c1b351bd8aca059a8ddc28f160546e61d08380a0f7162c01380dd20f546de1fd85f2a36b16642ee479d84f20b1a2c6c58d00a2036c11880810f3a06328d0c06d234146ce2d381aaa36301641589124a35f0e7c02d90cea35b15e40c25023806a0e7c0b39023213d46568ca8844a35714d40c151a98ade060a3fec7fd0f22059a8d3d1650f79469601d916aa34700ec04451a18b3615bc0d681ab030a3f6c0c1519f8396023a8cec3e1011d466e01e83d9011546662bd8182a32f085c0c151958f7e059a8c9c06507aa022a8c8c03b010d463e3158696a233156c88c90a284a309448c6c5a12019413e128904ea1cf439c851518b86860b1a88ec05b223940862d29020a3131b1c2a95021858240828c3c215230b17b48ba51838a421ed4416518188520de28bfc37b089945f62d281aaa2f707cc2a9517989f6112a867c5850ab6433a8bbc5f122eb02640fb517380ca021a8b8c40d20bd45be1fc842aa2db0d1418b516b80c2021a8b4c5570cee16ba3ffc0590ffd45162ad9144a2670e0433a9132a2cf210c8b2d067210d458e355847aa2c321142da515f8ab61cdc0c7515d8ab21cd42da50a3805e428a8adc65d0899456642185b0a2af0ac4860515584f603da8a9c0630115441e2cb8739220d454613f80f6a29f0fe421645b98396018c82845b78b7214a42db5135908616ba894c57322791f2639887c8a20b0d0c0a550f587fa027a873cff121b7156c2d950d58b3e0e5a863c7290b61430684390b7a1aa437a851c40f20bd423e16c8c36900f201c843505b8b9e1cf439f86b10aa53c9e27d8448900f201c3e6818c9e473c9c0dc8f22a0a3090c827c5a10355030e061819090a3214432550498b4e0e5a81cc599072d3f7627b8448910b15c482d48799fc244a2439c067216d1f262c387c890e31d3482448698b0e44d2433c58b21b5217619290a290a7011c847478782aa1e1a420c3251fb920fe15990e6907b0d5c863483580ba43d2419c351218120a602e9104829f053c81c48278e9a413a3f9c51b20a11d8e3a6876282c7053c0b14169829e05a20b0c14f02c1059e0a78166832305440c8438386a20e0a0c6c15103191dd63a787748ef71d3c3bd47778e9e1dda3b9c74f0ee51aee3a686ba8ebf1d343af438586a20e123b0c74d0ec11de63a7877881d31fcc07447bb8fe61eea3d9c7f30f65203e41a88328fcb20d4407478f8fca1e3a3d5c7e50f551e36414878c900b20a4402480d90ba2032404c85d10111ebe42e87ae8f6b21e43da430190f20c023c4c8790f11202e43c880a89e72214279482590a621a240ac86710291e8e43987a2800b21c40024533908214ca3f1c83f0a651ede41e853289e7209427947b5904e13ca180c7e3060103a63db80e88f131ed407440058f1200123c6c78d00091e3e3c78004a29b151c31b50f180ae43c28a5c0612201437e02e90dea1d70eac87550b18ea642c2843c05d210d1db63a8876c806306fc018504786ae411a80fc06f203d40ee2cd903a8d631d5435841f782ae07da3bfc7530efd1e0e3a987828f0b1d4c3c241ab82aa06aa0d4c1550351061e0a98186830b054c0c2418182a606020c1c1530305069e0aa81a686e70d5c1b9437986ae0de22f9c7570be51dae3a8876a8ed31d443b447678ea21d9a1cbc359072d0a160ac828488f70d7423d417f82a605fa3b7c7510edd0dd61ab837486e30d5c1b8500f80da403a88ac5a3222943be0ab90eea1ef01a487b5053868a414a82ac75320a9400e03890028f6314443d8514986220c34162507d8046150c0d5418f8b0e054483e818e845b018c0aa81cb048206aa113c227060e08b28a3c6710b5d45162c1907d05550b2e1e98359093e0b2a89fc5e90c6940ae031913e8f8b16143e2902b213d43f61358fd904d93f6e1a08fdaa19303c408e47cd8fca1f323ffc1b921f91f160a883510f8a1ffc0c790c90705450e245811ca28300e4831513f8396021a89ec3f9085d44ee01e83dd217d44e62f48fbca26f04740058086a26b06e4398908b20fb41f42da500f82aa0b048075133a19616ca810c73b204144c627d84b4a25f0fe4223512d905a205e43c8816a23b0d4488e512b87fe18d2894d0590a0203cc23d512781de1402892c151031d43f60a8858721f943be2f690eea2470cac18b5121848606ba86dc15121e208c486d484981ae02020d7c06d02aa0b040d7452b8b0e05440c787cd0fca2124436852aa23f033c011511d891e0e0a86ed0dd102d446e2c290cca2333fc484f51178cd640f21e8c06f07a144561ac806f09560e5a873c1b700a2)) (q (ReplayFast.packedGroup 6 0x40bc1a68c2505f60ccc19a8cbb04f24d4408c8d3524ea0bac07c8b570652050c15080a102d621045e4535184f235145088a0d212e0b1c9a487571fb643f45e4934f8c0a3dc29a6c227045607ac135534b8d6614343af53498e021c2c2a953478152081a9a0d34105d62d5a9a2c13705414d0e32786550aa5462e13c918aa68309940b5869d07c20782999ca11141a4cb4999533f82b6078299ec46b0d354cee0b581e0a66f0c9c99b53398152349299bc26102f24cd60f58224a66711ac3495331815249e2997c38709654cb632886570aa5480619f9200a3c713ec8f1532b8736446a820c74f20814bae1cf92eaa2670e9489952cd8b0e4b3291cc5052471408e2b39022a2330e9488c51a183924682873c3b121cd457e1da915ea19f0e7c867528b8aee4a2a90dc33f243544a61fc9128a623145c98851478b02451a971c55925c546e602991b8a4f70c8c93d51db8372476a903c327240d03a609a80e88f1304d43c4532784be4c9a8f5c33d23d54c36195930ca37f00d48df47a3839a1e8a8f0c05d23c14876286921ca46b0c9491a5021894640828e6c045239920ce02d8832a5df15d497752e785364b9a972c57725c946660239198a4ef145493b51e583a64792824c07120914ca63a883310ede18b430d850108ee154a993c3490cce065c7f553258a0e115c29150978326425a8f5c51b23d54c8e380870b255d17fe30385fea5170dc4289928aa6430d1c06a814aa63f111c28085a3094a0e5a98ec5190a4144a6894842ca40709ec9014d859b0a140298dc11922094c667e487790eea13ac15b87e0a62f130c29253158a424c4e81f8776a62312e47ef4e8186823a02987c34b0f054c363678768a617196482a530986220c140b58224a407095412c8097240547be193816b23de481a983c31f23d94c1633287030efd4c0e22d80e2a60301a484952ff808a485297ec6330ed94bee32f8552a5f311a489e50ed8e0643b297bc2a125eb03fc84652f38696052a978c0630396022a977c03f0442061a976c571257d4bae2c2855b25d6134484f52eb9086419c974c4bf25814b9e07691d2a5cb01141bc51478aae451a2efc5970e7a177a8afc1b922bd3b8e03090289dc33b8477181b51ce91bee2b886faa5c7160c39485b4a267017489952e188ce1b6296fc2b1031d108e2118634a5bb0b1c80152db80be1122403c05d100d219e02e8866a5b300d42b38164a113005c84448078b26201a8c0c5730082460296bc55b06cd401e8038760a5ab00fc96a43cd879a112a963c04724a91e8e346859b258d02ae3d180aaa5ab15d41108182a5a71a342b48638a36b1a342b491b4a4ab086492a52d1806e022a967c0bd08914b362ab81bb0b654b2e2d78ff1214546ce03891b2a5931f543f6507b874e41ea963c5690bb94b1638284ac86eb15cc01e83d906e949ee07e927aa587190422352a180864a82063c057018d4b060298382a57f17a484052bd8ae60f5c1bac42306e94aee29f863ca5731e4429952b788260ee41b352b58b3606aa959c49f058d4ac626484cb15514abe30b86230aa54ab61ae8359095d4aae386811909614aa6198851524ee3fdc363929ca2b711ac1c380d522b517be3ab85ef0a014a9e0ab815504a54a96088811700454a8e26e84b2a5430a7c939529f83e2096294ec6210c2a154a94dc6cb0da6154a94cc51923d240fc290527980fa039a2ffc60d0bfe49e294bc5170a3233aa94ac5410a6a1b6a8f4c33d23d14a4e1fc928b08554a4629280e3251f1ecc41b528d8b7a0e341f3528b8aee430c1bb9289816e050a104c4fb0961081610482f5040949f6131927ca50f02f42275285a262113a941c46921f14a061fc84309f1b3e0475983a11f19438634090e0a4ff12dc243527d8326095a93dc50d0d821d8c4379274a4f33f1c2d9527786621daa93ac473097e121a919c515246548de18e9236a4e715e40c352718726113a12dc7050f05095e12d830d04ad42c638290b0a3f71c1488b48278a0e47ec413526f8c4e10aa936c1930591499e32d9266a4d749ac62c82db186549ae17282cf193949a637284bca4cf0d243c24fc19f821dda932c15b0405498e2d281a8a4c3142435d525f83ca217292ec47901ed496e03481a6a4b3445482482c4a45348a443d52578802027a92ac575030547662b891d90c71494e0768102a1a7150486952518a1e1d82927c6ad23bd405605e9014a49b1f843e78202a4973ca47b881818aea0602924c0a90835491e26f8760a48b106c274851ca48719143ba52418b3a19b291fc5050996147291ec5790aea1dba8f4c51923d148ee1bd844ea473132c243523783ca081a91ac60f0a1e1d8a919c3311fed48c62878826a45f03e424244bd88e612f424b522d8d9e1daa915c6410ef148a640c8486a44f067c84b52258f1a1f8a911c6250c32154a904c51b2411488619c8776a43f15c431a521d86461b043af48219042125a8fcc8570cf613a48fc8858a43719143bc521984f20a9290bcfd70ebd48562b98376a427066416152119fae1d828f3d1e70829483e2d081a8a41b20ec400520b9f921de2904c6e50eed481e0b582a2a40b0e442a9520380d2008a900c64510ad47fe22d8870a3fb18a47fb51fb90fe203c28e485790ae1de28fcc80b083547de2ce871aa3eb416436d51f3910e3f2c35d51f18552) (q (ReplayFast.packedGroup 6 0x99a9fac10525e64f6e06993daa6130a8415393090d6617d43ae53f38ba609940b581d8a63f4a0c1fc80d3263d4fc613787e0a7df09ec7ec511f81a2447a9f6cf4105623c5a944c10125114fae0ec806303c14fa60ad82a085b711b498582daa7c302d401153cf864e08449a25377864e18940bc822aa6cf01b40d553618daa0a92929c0ff0202008a65bc2ed05b232da3bec023020205f415042dba4a611b49e7936120aa0c7c98793e127260d343f48fcb26ee21043be82690ffa0b6a3bec7530efa4ddc18f9393069a1fa47e593e904d64d9c9f1d34b240d4d9e3be859d26ee09f43a983271fd20c7c9c9834d0fd23f2c42087531a424d9c28985e90c624f8a690d3071a414fa618f9393069a1fa47e58841064e4f5428980b91fc2050c07f810127ca0c5c846838b01a64b829f2c32706220a5c1115377863e4e4c1a687e91f964dda9f0d30f0efa1d4c388926527c209a49f288810f3640bc5b693410c0a1ff47b853e5863e21049e287fd873218ec7f685550aea0da42b487fca7c309e418f83271fd20c5c0f793e104d6481c9f3934aa7c316741cc831f27ca4f849f3c8810f3640bc610c2ed18414f9619382a3054a05e409d93e39fc2154a9f0c8410d6620f43ae875f0c02140c7f0855302f215ac3fe52659a82307c932902ea6c311b49b09054a7bf03fc23d53dd88f614029edc0cd00451e1e0d7878700d24bca9ecc4d7265d4d869e7925326c211b29ebc2510f0e4f4e036814aa6c30e649e985550b9a1b449d6870726c209a49de93bf268218149ea8f7106d215d43fe5361a7260c7c0bc93bd069a1fa47e5884127aa18c49b053d585b2328a9e9d3d31fda09a41a5930f208616749ea8f710c0a197c8df53d58cbe4eea9e9c3270ea60d2c9878fe920861674383865f0aa64f4616c896ea79f401423653cd86220c1c8bd53cb832a020c0ee53c986220c1c15153c781a2065412e4fe58ea6052c09d8fe4a78b3dc430282ed17893f9695284a91fc90b6e7b8860517220b6c5e253c384fa1ac29e0c2a3054a010c0c151bf921a243c2a947fd9e523d347b691bf006a06fc3fe53bf85b22e429dec2d919694eee4ff8a010aa5347e68f934117854ee621883d7085d4ede1a4877f276b07ac06a93212016403c12e53b38e0a40f29d8c3ff0be54ebe13d8022a75b1b443a153ab864e3f647f4827d0aa54ea628981428d570ca42898fe91fc2154c13e86ab274f0c5c9ce8500a74b02840a153718e2a4dc29d1c1f100454e860ca80d104ad4e7e27d8446a7330ca413c9398a73b0fec1fe81f6a73707c412e539986921d4c38a871122f73fa48bd8316a72f00fc8d45393866e4e4a9cac10d092d499693287e8a7270cd45f8539184fa0c5a9c7d35105514e3618b8fe903de154a9c5cfe121194e26421906721e14e1e00c811ca70b1aac2a95383817a04140a5538180be4bca9bfc063034d4df606c8ed6a5eb040497a537b8bea4d6a9bcc09b03ed4dde18f91ed1a8134ce0868d32a4a711b49299375988e4dce1768c76a6e31c442a9536fa00a09a2929cc79188e494c9b78bdf0bea311c18f935d205d4dbe88b8707211d494e9859252a68f183c9a3536d8e0e4c3a929cc4724a62f7c81787e91f964dc46238c7524a64db45ef51b783de46da9b6c31f26da40ba929cc4718ea0c7c929936f26e331d45c08605188e0c7c9ad5253a6e231840f583490ea6144c19680b9062e08ac0a1804324a54dc618f884126df22043cd834d066a30dc3839116a6db1fa47e5884118c24d9e28980b926bf119c89e5355865a02e4114533397023b7e302935a88db33cc63d846d05da3522236cd4b08da140c27c8cf3063e3b7c2fa876110fa22043ea879b266617441758b57205e0d3461282fb066a4d9c1318cbb1792064c101815b03b14cce76f8d4b08da33cc9ac93550a2618ea76fcd4b08da33cc76f933317924db49a0c31f2462217444082fb26731e6c1a6533399e64ccc9af934116ad3b7e6798d4b1a8a4dbc5e48605027e144c99c8edea6df13e418f9367069a1fa47e5884126db144c692536b86860c5a9b4c26502d64c241505367866e0cd46128fdb197511b62369364a4cb0c7c9325197807e465a9b2d3651a913f36301845b1f9a21029b2c2ed19e549967e591eca4a313ec21548418c064942236cd4b19e60c7c42085d108da17d49ac850d0ec221f444087d50f360bac5ab902f069a309417d833504c632ec13c8193240e07649328bc8a6c7028489e535f84ca47ba9a0c2eb19e511b6679935f0ba24ccc3a1870104f21d2c1758b5726822f245088a0d06520a8c0b9934926c630940f2864f10ba1a4c2368d24a6c7098c9968694a667174418f86d10d924d2c440879b205e4ccc612536186d215f2420cd4b19e621049ac935526be0ca42fa8d4b063e09e415185750a1a18dc3b087570bda220418b879b06660d329afc2d919754d763f48fcb26b714343b05359863e284450686d10d924d2c440879b205e0d346128333066a32ec13c93570eae17b41948316a6af154c9a481a1058921066a28a11141a33cc4209355179218147b88e6105b209b41348cbb0bae0d0419482790e860c5c151870b0e0207cc0b98552a6ab33cc16c82eb19762d5c9a9c279240d4d46188822a9a6b1ad441d48419a8a33cc18f86b30da24d2c43d887d1102143440c87d50f36) (ReplayFast.packedGroup 6 0x399c97a83168bcb33b46008cf30c8a26844ce832703f20a1c647900318163ccc3a485e500fe333426b8ce30de20434790806d289d179675d8ebd1d123abc760855d0b4219b42c286ed02c6179495c4f33835e4c040a54c0b991e217e16f8cee90b7072c4cf89a30f0e4634677930f20aa414c8908ce309b6131c78c81251d71131613c87070589062e3f5899f134605ac193818b04f246341619213054233bc087811919c6136c2638e5118160c5a0c5c7eb02d651f4677885f04ca13143f58ced18021914a3e8cef191e0cec0b5818b0f67077474885ab0bae0acc666877508c2216a0c5c265098a1fac6768c010c8a51f46778c8f03aa062c3a493ad0f663eec1598f468f67323c676899f134605ac19387b3289a0184a40940f09ae440ca1993a9227d1ece193814b087a4fb422d947f19b203fc9d4418b99da30043228c8f02d606c419381f9050e1ecc7998f471f6615740b182b103161efc78f8845289a520425184ab0b6a3eac1d48f968f6733b460086450ee2267c4d1816b064e167433681ef281617a413d8fd50f66503c030814a898b51f4262485f80ea01fc0ee85d719991ece676899f134605ac05e805f28fe03943d9885f0cf617d47ea940f816a503aa3fc99f13461184666808527b513163f58cf3180233bc987870519c6323c1328ced02d60434a3f81dd098a175ca42c07f199951fe0b581b1064e07e414381d528fe520ea269480a8ff3c340c5947ea903018408e547fa0aa4bcc78d8f090aba058c3df88450b6a118421e93ec898b07742eb873d199a131475c547d8fd651ee16f8c8ea8f31fac6785477806e088aa3ac0d504a551ce0369050a8e30184a2e513780c244daa37c00b023951b60d08254a8d3018c0d653ab8eaa4eaaa07c327026e02bc9d782a0a7c33f8c05793e09da73b4c74c80d71dcd463613c9207064e502436493fa9a8f018c8c6492f81f20aa23f5c7eb125e282c503832705b20bb465c8d4704f2481ca0486c906864feea05855326924dee0cd82c4a4270454909492fa8c61fae49783390fd60c7c9fd937b281b4ce4440537b84be05ac0f5832726f54fee3f58b53163223b4a1d920385d623aa497c28705b61fac0f5892f064e4fec0b5825f044a3f8c05c80b520c215a431a87570a92152c29f85e90bb2480c7ec920706924d629fdc7eb16a62c644768fdb28761d4c50653f580fa503a9f1c35f090940de28d921a8fd70c7c3f5892f06720d343f48fcb18424f8c497831f0fd60ce41a687e91f9630840b587e71f924ef416c884117e24f5490d80b909be51a2610c32704d6383c5a98b1911da0d0c13c8fe9062e50240f79349058e045408793fb1817040484647eb864e0a1c16d903702d61fac13c9207054203e418f934b10f622043dc879b205e0d346128c0b18420ccc03f84cf0e0e503409947eb850e0b6c497831f064e4e4c9de834d0fd21fac7e587b910824f5416c93a912de25b465d8c9901f2040407f807f099e4fd4099546b8c3e154aa34c7610ebe17d435993c91fa940de14382db011e24bc1358b5316320bac5a88b57166e1184383807f099e3a5c81b8e99087a4c6c26c5465868e3f6299bc625266d23b617588ec925f24bca1cc26103d640229bdd37b044940261a39008a7cf02d4111492f864e24bc5038a0b27ce51940b582650ba64fcc0f0806305b250e465c5467897e3f7a083c10701f61e22a32c92f28c70bac5aa54618e1a516608c82c6a7cf24bc984c2ed1a8d24be193831f28b205ac13293e70ba64fcc0f0815500c64c24440879b205e24bc16c8bf1287309e40cd920705421b2408080ff24464234112530982aa09949f19309201a040407f854300464234a1c545f816a00e47f1831105414f9ea2c8cb7063e4f9c9f1c27927c5517602f814aa8b30baca2c545b868a507aa2ccb1904f20c7c19388ed11d62bdc19b834d0fd23f2c1a1850d0ebe1acc15182a502ee03fc9ed814b022a04dc011908d24ad44d63c5913483d307a43238234a8af02e4289913c9e4f3c9c2575455a4c6400c0d3806d0965514e03e807f166d50ee13c94091fb61d54a1d545180720a82a27d44d02392c6617582d916311e1e1a58786a89b09ec07582a0a89711ac0475449863e1d7aa23c7170f012d4e17682eb16a551163679276a79f4f3c18b50098cba4022a03c7d708aa501aa21c62926194d8e2349362a8833b5c06b8ee8a4871b9c921543f88b6191433d543d88d60fc2a1dc2791fb60d043ab9356a87302bc7f1543780ea07829f4d3e9040150d62ce8724a8670c9c9a882a0a07b17441f746678cce40f2a18c2f5069950be3688173054d50b63158226a8570fe4218935f2389505691b831d0fa250529f8d3f1054150a62f89378a84f3f84048542582e20a82a11c171054d50860ad82a2a7af0d247f08553223e199c12e47878f0e4f5c3bf541f8cb21e12a0ec6270ed9506e2eb874aa8330e1c226520386160c4490154138cba504aa0bc4f509f610c2a0ac7e90699504e06a9282a82305649d7540f96a221045a0540d820a0b1a9dbc66b276d502e3ab81ef062d502619381790da20a8aa03c3610fca106298cd319046950169ed9282a807190434b540180be022a984c32704ca05ac98453ff8c0a079410153a981724ea29fec16b04554fee1938317054205dc84653f981c61e643eb53f78ba6)))) (q (q (ReplayFast.packedGroup 6 0x50f2a60c5751fd952b6a568760a6330cfc3ed9318a8b30ce41a64bb997862f2419f8645206e1dd4a2c8bb8a84309bca108200a97f017c04354598dc25162a5ec32523d952ee38382c6a97309bc13c87e10676323a9fbd36d17891a6634c93f70d2552de9ed94aaa96b09e4a2c54b380fa2bdaa58c46101cd52be13c8cb8a95b137c3bc54aba50652a636886c9268548d6192923521424d1aa53c119029552962d1871ca9370e442235499831208caa3cc4690ba61a729f5c1bf1e7140f6235903ca64f11a422586550aa64abc42cc5770855062e0c5885924ed3086057821d27d6008a42cc18b064e30840b58859287e18cc30e86290ea23f6c36986cb0d9e32dc12f89a3133e33bc66c8ced191e154c22d9327032e33cc0ec86e70b8a165c2378fa490b3062c19392fd10b14dee3d780e690b3062c36986cb0d9e30840b58751064e21649bd827905423c8407f8a050686484c8469122940b0bb4502537b831621643678cb690b351e40c586cf0d6630840b583271346267c6778c0119b233b4268850b08b6526413c82a101f24dec6799233067e19142fa867b10ae21642738817090d4dee13c832726f60d14a05549983161b3c60552f58b2a4bd2a3cc18b28bf18a4919528790161ebc20d80e307e64a1a9bdc34504f21b4c94d937126f550fe0f5825f044947e622d833f0c8a47e2a07c5ab03b94e2e7f9844e9e8f2bdc5a88b41287e2d5a799c0bd01c53af608a810f27153086610818b1e8e3ccc1308ebca79f495c33480231fb3068c12e4f3383160c9c28a8f3318413d1e0c5851518420c9c1a38f33a3fa09aa610cc2103161d441938f331fb23fa428a945f05360a640a18fe10ea214549e7861d03d6490c9f7911f281e4a6c0d182529e670d1c610d47903161d4428a945f279e18a4610947929363ccc7a353cf864e52649e7831105320892a4cc327044e0a7c0a1545f8a2a1d44193876f294a0c44a2f9499054d517e193829728bd5296193831704260a8aa4dc85b031648cc3148c20a92b1d4498790550b3a509a5a9cb5316520bbc6775479861a0c2c0c583270a2a49dc919947729320a82a3bc327053e517e1108142a8bb07640eb85c5011151462ce84b4a78745aca2e8086a68b3a7479e81b51e5149fe0829320a4870c9c0bb93e69fab0c9c0bb94769d7b0c9c97e87511d793c7e0a2844e9d7b145493b92330c3a0874442829b0285217e2d0866c8bcb166c2ed43cd879a113a0c5c18b068e17923f5c0af013d17960c5834b0bc91ece3738f768bcb1ecc3f5818b0bca217c1a18c0a90bf0c9c185816b0542481c6798c0113460c34a0486c9028e04dc7f1822b04ca072c95f8ced0c8a3af40928f1e8f671fac0c58343191e217c2f2816b0fd651e40c5830d066633cc9a2832706160a8413292070d6630046768343191e3f540ee86450bae52143d94fd598020994676864501f2075409b8fd50bea14343ad887510f63f2440c92430eea1de467786e109ce49fc3a445e58fd6062c59483430bc94ec635982a2a7570e2422653458fd6062c1a18c8f061a0c2c193949302d64d147f152f788ee1bfc36493c29f67488c9d8855283171faca2f899f1346062c7d982790342064c7ed949b165205e4a28944e9f671fac647885f1f66062c0f587eb191e525412c945f292616844cf89a303d60c9c0b58195044a17a497b940927553ece3f5818b04be2ca4a2f899f134651e419394a504f206847ed940b0eaa154c7d994512759529612f8ff304c233b459482410486267c4d1932100da113ca4481ad09fe10041ff8cd90a6a166c9f786030c6a008c7d88177037e3cc2a51c66b04b9527e8b58d76a8bf062ca2f87eb1e8e527aa50c27d0e39527e3f58c8f0316097ca49549d81aa0972a4dcfdb0eaa1d5c2a95499826e088a9d5d3ab2101525e0369320a92b03540c54ea9873e3aa2a3ac445096551c613c82c2a8bf07aca3a53e189ea050a9c0c06127014bde188827b27c13e5e74e8efd023e3c4a772c1231e250666a208e9c8317062c3f583271346267ca388f3302d63b9413c81990542040497b4ee58fd6062ca388f3302d6517c7724f339f2e01a413c899f134606ac2d28f33058d51c63f59471191e3d1e13c82c3133e268c7a35471831652540b581d728bf517c3f5899f134651c497bc16b064e4bdaa4ac7eb29270b745945491a7b6052a97bd40f1fc60c4497b4ee583c2166c034900c9ceb39d476180dd1dc9523e0a1948d89ee113aa28c32728a14f4e6ae81c31bfd01a603493d2a91739d473880d91d2d52261fc844ea90f13fc227512b88921b64895547f870e111aa2fc16b064e517aa3ec4db1f5d51460bc856b0545513e72d81bf1bb14eb672d81c31aed4c0618b84ff013d4bee2d2806903554bd62cb8780a573165c38e525ba60a4bec3c2518d867e482289fc297062d448623080e49f77119c5a04f259d2206f47924ec184f603dc27e831683171fac0c5899f13463b047cb82791f760b1c2d281ab00d2052a7ddc2791e8d3ece193902b02ee51427cbc1a724b64f4a760c7eb133e268c760827905863d1e08a8f33821e0c9c790908d00460c5c05784ff028a027a790c32702ee04041504ec18fd6062c42dcb290bcb0b74647418b8316072c0e687eb04ca33b460089a302d606c4193885b19e619142f282790332066c150940b0cda) (ReplayFast.packedGroup 6 0x1f3c09b94b90549139698581e983d249dc367936503d249dc36586cf246615c428a875103160ca4272879904d22d4c5028cb704f20d0c5f891231fd246142f681f72536050c004819b254251723ccc32903d2139493b92330a2a062c30a86cb0d9e15c43a88b53140a32dc1a191231fd207dc94e809b013a066ca53887928e1139693b86cb0d9e48cc0c589a3133e300467784e504d233b43228f7325da17a494d82df0b3a323c13c8343058913960c592770d9648cc2b889a3133e4d0c94e86150d9e1d446778b5305be323c13c83430336448c162947103ee168c0a2846d8802113a0f4c18b06520a1c5b684e503d233cc5e4846d066e07943cc8cf31a960c7c3a68bc904d235147068e0f069a18143f387e905b21f843e88cbb04de0d0c42c479985da352417582d916ae32ec2e987430e961c3426c41e996da0cfc3a784e503160ca40f482691c1a1e643e981e5063a0d343f387e90fc21f44a10826f1fae02a415182a502b604ec10185f50fae50ac69147d7863a07940ad82030bea4ffca158d1e8fa72f1c9df902f04f20d0c3f38fc917711e666788ba119da13ae3228c23212a3dca0f4cb6d09ca062c3cc81e909d64c2418e81e528b24d043f487d11f961f4c13c8cb68fa70c743eb8d2089d7062c3cc84eb1416281c19482eb05b22d5465c85d304f21d0c3a582a3054a1c343858701008605cc07f84d90aa64d0c9ed846b07fe112a275c1e5067e4d0418e94590fd21f443f38fc905d60b643e985130fae056418982791fc213ac58c47d78a260ca41518fd702b63ffc97c47d39682328c2e987430dc21c343bb851b1a2907a65b6818b09ca1e640f28cf103d233bc42e8cd90fa609e4a3d47d388d2144c4cf89a306520a8c152804301fe04dc35c84d127b64be48a787d31f5907a6678818b0f32267c4d18329031607a466c851308d213ac59482dd191e09e415293c1026e44a2275c4690a260ca42e9874b09d6040407f813727b64be48a787d38db20f1c90a44eb854e0a94a17817104fa09ec9a1940483d30c940f2833f0e9e02a428793470c1e1f3c40f81e904de09e4a5c84f1191e13ac277845505ba3334594941b0ba2135c25b874319c61b849ca41e983ca0c949a387d30f721f3c40f860f246a02a44cf89a306520a8c152804301f203fc09b86bf0d6a4f6c0f48c8f06864c6ca488ce3020a045428d84bf08e61254099802306f65214200846b089107a60ad872705ba2ca42e987430e961b8425b81e9039e07143eb9485024a135c671851b1fbd1f96037811c8faf04cc1588e6e83d326844ce866f067e1d3c76181e901b652142358ed08f332e845e3831f28b21fa47e58799260e2f123cccba1121a243c19493bf05d61e6413c8ae727920a942e98bf1008605cc07f8743004607d49a44799921a243c19493bf05d609e457382a3054a2fc402180ff026e4f6c92b802289cb2db40c58c0f09ca352c67993650f3209a46a29359269d1e66359818b16da303c0f284e5249a144c5088a0d0652307c2728b6d0316303c35981e5249a284450687d689cb2db40c58c0f03ca0ca419f84e519e20c743cc82691a86383c1a6864505b21f9c65c8fc90fb609e41a18775046a0c5c370818922911e662728cf1261213945058a0716da062c60783290f32144c60f87991416281c0c587d7816e04dc289832929561f94a5b8149028a461476047998da233c45058a070d66062c1948d23015252a46128d410d3217d431e92370eae17b41ff87d708961e6405e8149028a037c18b812b024a0a6c7634d419a4602a43688cf11416281c359818b065252a46128699230a18f43ab83ff0896052418b82d9295d3096285845108d6343403f84cf06c2039c3d6880b102e105c276848289cb062c5b68c0f09ca309413490a119da0bb46a050a18c0a308c2b88f70984b1acc0f29235064a45646124fd78652028409b93e8984b268c4cf8cd90a2611a41fc9059184a3f5c89486d49faf144c1fc9059065204dc05b93db04f60a846fec5790da930961fc84690896193c99344e583162db460783250da213941348c2319da4d2c7eb9458984718143228f711fda3dca272c6b303ca48d419284e522b20ca44d1899f19b2144c60fc143020203fca5b44e5864a0cfc3a781e50d660ca4050813f026e307ca2c87e70fd21f447e582010ebe056c27293f0983f1acc0f292351346267c66c850d0ec617d43f24763864a081c8508762981f1acc5d08bc7063e37f48174b6d9846309490b8b6c97e30d0c9094b6d9802062c5b6831d28b21fa47e58bf11dbe307a5f8cc0103162db49a08c0f0a260c74a2c87e91f961f449ad8bf1014214343b094cd8bea4be25f8c18b16da300418e8bf10402056c9e4535b83162db4600831d28b21fa47e581e317e207f49ad4bf198020ca4a668137054a09e416c8bf0a99b363416c8bf126d709e49b5521783161acc90b54218fa25084180524d9a9648d469252179802308c5b68c25063a4566a2c8dfd8a1a485a42cc2a3062e056c0f18202855f0fe442c41e983ca080c3e987b90f9e1f6c09982b1055e08d40f4924d0c921e2c8ac8dfca9970a8c2ba93c0a99302a43078204a98f01f45aa54c5899e0d8424184ed0829530e0ec81e100c64032949d39d062d1f9619494a908d21a4c2e8929289e3081c8eb87d709e21f9420d543d8baa)) (q (ReplayFast.packedGroup 6 0xca437b8a0b140e092c3fe82db0ea608fc18b9471058a07c4087877d26e10b6e0f4807904f21ff41a081e706521bdc5058a0705b6064c84b8c25058a051408c810f19721f5c09b912905490b6e0f3946319e1079e19481e900f209e43fe81e70682092c3308193212e309416281450232043c16d87d78fae153c2a2871a8faf1e9c38d854d27463f7a3d3c5430b3a4e6c011466196a6079e194807903d209e4125818b0cc2425c1318145068209e40c982c50e021c2c37b81e705460a948ea815302e6475c09d8553237e3f84381c6051cc1079e1a08279058a1c0438586f7055a4024368873b0e72079c8df86051cc23ec47a28fa91de23fa402a915f107a3e2a330c7030cc223b44d14703a406267a330c1e904f21ff41a0818b0dee44a49e0817d054a03fc09b8cb885b71d4c885905483cf0d0450089ff26ad01e603c8cb68193116c05480e680f3302c12581e903160a1c65182630e0601e4647807f19321f5c16d40798496328c38182d903d2098c0d8822f03160a1c5d08ced00f201dc064866119b1032619288411f9a217443e81e70f5e1f545b694c9019215740b387bf0f4d1c0e1258ca30e06323c0c581e904c61f5c8028cba8faf32d45c88605063e4d74a2c470384961c0c651466b81aa4c841fc866b222e112ca44846722291c0e0f482630316347c16c866183d20d1c19489a3133e1f5c67987532086096c98790550e06090c123823d0cc24bcc18b855304f6173c0b9948103b91f5e0f4899f1346352406a93211daa4a943eb4d1f9e760c7c68f8335069a1fa47e5884127a93cee5d08ced19b20c94054884108b64dec43e4ed583e202c487a4ca383d2062c125826d28263b546478b912682328a76acb192925308e2fa86412959109606a842494233d743b1d45300fa3eea212c65d04ad092e0f4818b049610945038a0b18461d8a212c24b03d2062c2128763200a28423b1c76304f21ff41a08329054a040407f813b026e32e429d93c1212e051474083151fc132e6011911f03e24c02508c763063e1acc5088c2384f21ff419483410dee44a4707831716a607c484b8c2521291d8e1a08155254e0514a384425849607a40c5842504f21ff44cf89a306520d0437b9129054a0a8c08080ff223e008c0f887628ffb0454913476386820c5c7408253165246a40cf808727a510964cf89a3068209e41948e0f062e2d4c0f89097184a2fc484a424b996e485c212824b1846062c0f48ed506220a1c3b193410c762c646a48cb904b253047f687fd0ad24182611c18b18453b5613d831102b22e846478ced0c0a268c1438f7105be0b7431d8cef165210146a4911f04b253047f687fd0b9e4182125c425242e0ca40f4818b0dee092c76a82a31846475c3b14ed5831607a419486f72012308c3b1cf710c0a4ef2125c3291742323c67686050ec6092c15282a3027604dca608ed5015250ac66c424b991e268c37b90091c060b7c18b8cef04961b443648f3b249a0acc2ce8fb68ec7267c4d183290ec60a9408080ff223e4a7c01193a129251d8e5d08ced0c0a267c4d183290dee1acc8048e0305ba0c5c59481e303e230949d092350046336407f850d0a264e943b150098ae218da212c425062240240f44cb984f60c4c0ac84051a921aac88f417d820205f41534cb799720b646784425884a302e65b8c0a884b485c0f484250cba48b419482a302a60a9407f810103d2447c94f8257292e008a212c1e90652485c36886c9084a195c8ac524d8dee154c4cf82d912d945669168e0f22f510960f48329242e1bdc0c584249423456450841a3a42604040d14425884a48b69e889a2884b484c36486d10652154c2dd86950d3618f421384251a92050c0d1c0ff223e4a7c12b81a30045485e1a381e8a427055c0aa8254a40b15d470151f985421f4c0c151d78aea18da8eac6f7054605cc9dd5185832e095a894c2790da21b249ab46f78eae1bda331c6630cd2154a850c115212b043c0114fff81aa4c847ebcfd700da094a7f2c1c727913f7e3aa93909faf096412985a103593b46195922c9d8f01f45944ec384de475a760cfe91cdd39d6a458e7501ae036c7684e6f8a2a48cca4a85e920a938069c080889a93144c19492889a8b1dfc3a9931e9a83175499e4d218f5244040a145e38d4a178c36a4d1588f21402612c32902025092611d3bf1741307e18e834c981f470ca444bc98152181c28591f89773175c0444b6d81524c0a502c6b301f249d24ecc44b089a0ffc902499d86865182486c9d913ba008a3ebcce30a361bc48f584bf08e60434410479988d21b62355cfe10a262772272c7d323aa0a820f4c32903d21d4c272851524660d2c82a8fe90bd25252272c1e90f321394355936d26111aae3cc84e505b232e2272c7d70a2607a40c59055261e16741a587530652197c35583f90a721404272827920a64f7c3e944e583d21e640c584e504d24154987859d163205cc65b85cf29851f5e0f4818b0f321394134863b0fae4db49e292648faf062c0f487990fae4d049ea47d785da4fdc9df47d3854215e4152479983d2062c60084e504d21e6482a930f069609a45d0899f13461d4c28987d31fda14e42b8857507f20a9c280810101fe11ec9ed8fe48fa733c49a78cec8f332e846788ced0c0a0c940f2874d065218ec66c8e01015248d49a38ed50d66) (q (ReplayFast.packedGroup 6 0x347c92c831f28b21f9c3f48fc91f962104171894f12962f7c63090370686144c9d480b907f231ac2188119133a01149804617863e1d82137c26f0c2d1f3e37f847709591eee37f870924451e563eb90fe8c33128c392461780f21eea277c47901ee0c4c28044258b4641c2137c26f1c090bfe0c9826308490abe3728fae84df13ac4cf89a300f2311c67985d304de0cc493b92332552507436685f50c521c2c0cd8cd90a562e841578749059202a43418321180212dc08285a903ca0dec250820719c61f3c28d8473103e1252137c4eb0ba6267c4d1807904de098c0c9834103be076401d82af03d63fac0b782530ca2032c9a542af8ba6098c0c981df03b200ec0c3857527a109be275826f19e201e41578cd905fe0cb467885d3133e268c62384ef0bea186431293490e8649cc44444ef8686174c34a869d09de502c4ce86170e9211ac26c461786864d240b7909b24c913be1888281044a05bc9a142ff98022e840f28794855f267c4d18079188e51e431586170c4614ac2a98281246909be1378cf1060a01e4623923509d60c144ce8ce319e630041328ba103ca174c3ca8cd908d2144c1818fcd00f2311c34c864105fe0abc28d81e50e9e1d0c3a586e1096e13ba17fc4eb04ca33cc6008ba103ca1e5466c84690d321904182899d19c6146c1818fcd00f2311c19182ff0fa2144c5d08c4726c60a22137c4eb0ba633c41328ba1180207943ca8cd9133e268c03c8c4704de4c8c311874324e648d62fa8889933a49ea3cac079188e1b0491a477b88aa039a137c4eb04ca33cc6008ba103ca11a434c86410a260d0c7e68079188e0c8c2e9874f04de0abc3a1874b0dc21c3425b8ce30a3613be3bd88871112222c9e287950fbe13bc11b9383092d0abe4cf89a3055d1f7607e927484df0d0c5d08c0104de2674671851b05fe1f4414480a1085e13ec27f93a6855f0abc1fc905926850bfe44387dd0ef61b8417f53d18cba1a529e2c1e506420c0290bc62b26a9095e12b844a9f73002400c81029d8704ac93a44eb80f213ac3ddcef1188d1dd626b846e89d713ac3ba8079188e48cc93b85710d6614543dd8e04903b02d40a147bba5fa336430e899f13464e8c9a485530a16170c0cd8749059212dc082811919c603f493a881d0f7604cc03a81df043207723bac4eb00f2311c77887751c0b01e48df8c468eeb267c3a8923324ee15c428a86c7066201e41a1877d188e2e841908cf30e9e33b44cf89a30bea1d44600826903ca3f34322852b20c2154c66c85e90bda02a47028ec3062d14ae2e1819b03be076401d818685171f44180828b0405118632290370eea08d411b867b0cf20304230852a89d701e462384eb1f72097c0f59216a77f4d2465c521781aa3a047784fb999e2311c1918ced19e6300432291ff19b246fc6238ef107f20cb49d48513017233b46798c010c8a267c4d183431f72434c90b831304fe1404816847b229e10f4a534fb987f20cb49d48513017233c46238e670a0203bc81686c108623ee431893bda0b21b72275c4eb00f2311c778932119e233b45d0860500f2311c08c927ba4f6338a275cba119e233b46798c0104d213aa97ec32f25f94e8e19786c70ed54e6e3208feaa7330cbc18b539582de07629c8c5750c694e2e3838780a6f7136c2519264a6cb154c9b886650f014d76357847905094d5e14082c4849f093c0ca935700453fae12f819306823faa953c34701aa4a9a5dccbb903ad4d6e7078fe8a6b31b743a153578eaa0a0c18b534f8a9a0084142534ba6924284936533d88de1122993c25f03d60354740531f8d3a10f434a5309826e3b5a981c32310814c0613f9490a4b3496463c528982a605540ec527385021b72932c43d029549661718cf09a3f462463a42ff85fe09bc68f5217a1a6502c90b524d8a6a19b2916c27f058d485e336853527f5480e03a815b281d1d9e2888766a3ab0b3c65a4ed983b23b640ef51bf85c60ba467751ad85c633ca8d4c64104b946261718ceca2b3068412e47678c5a1b343b35095868a511a830c5110eda1dac30d862d2311410e0cd82c89fff16642a94fed8a22189c97c4fcd866e0cfc6794fbb8d4a4a5438e4fb18336077279dce810622425a778c2d305c6323a775c24d28513b6601d92729a3f0b1465dc18904690a2617f8289040132e60c9914924da051474042398472452265bced7214a3ca2651c0392785326608a925897230d1c7ff49dd8b361d0a36bc56b0dad216e1148225007e46b2333c31d040507a63eb946f0175068e007885a83171d4428a8fe106560d1c13c86f71fd21b4c94d93990ccd01e60c581e900f22e440d1832b0ea20d1c7f492772466145436586d30ef9243e2ae81668efb03549908fe10cc61df431c85eb089621e412bc44f070e11ba0d1d2770da61b2c195923304c650740d1801d001e243c4ee80bb01523b5a0d1c26306561d441a38fe90a2a4a7499681970b7e068c12b8143217a1c8c0b881da98170c741034b9180f249dc3678b5296db17ac2274b198656532c3b749ff87f218e2476ceeb1db2035c758485d854a010c151485b9fc2447a330cfe901aa3f84330917a89cb04dc27247d78022001c05d477da6420fe42278501094e21e2330c66323090b6e01b92f0849711ac2de838907d508fe58c885a83cf4e2c12e407983d201e413c834103ce) (ReplayFast.packedGroup 6 0x7ec07a8f13041a10f42218f5d0a02116c28982bc8be30d2c3a983311d8114ae0a2820b01920d2c9b6825b0a5604f409c8ee928823b5c77e8e9d01b24e04a408f5d001602241f083d91ece11fc7a6452b819214ac1a58079261e07f482a8753062e17c480281f68a57004400c828a841703241a59055261e1d4c105826b04da07ac123832d062e052c03c81fc86031aac5058a011f62268a145c34b26da096c08e420b80f2082c230420d9a6632d2105c0c90602097c9b6878700f20cb4295820d041607742e780c925e64c3c37e936d0ea60d2c7f490550b3a197c21e925b27761aac4b7845b27d9082e98786fd26da1d4c1a58fe902de082c18b934f24b50836064852b25e60c0412f936d0f0e4c3c37e834b00f21d4c1968fe91cde07e40d890550b3a073c0ea843d088a110c10692591a3e198433c820f062e0a2c0fd82bd01da116c0908f008cf3515c84882bc8cc33c6c7868f171d923c54784802d074a469c0a7420d827e083428080f503f514ae064830104be4db43c3930f0dfa0d2c12d80790ea60cb47f490550b3a07f418b940b041614ac0ee85cf21da4224010811c8a570324180905506960cb403c875326da096c7f48e6f0c823b8c9d492591a3e0af48ff8323063e311a15ecef118c107f615e81fc88c346fc9ba4301a6de032214ac6fd21da422400f811c851b3f849c2850085173fa418b822b269e18c4a35426f8c5e1b343b441fd81e207ee3568284834713d485941818ae21b720bfc5c107d9057619693a88193032403c8c7b19e6068c1708b56819301e406481a316120bac62340c981920cb403c815d0ea2145493b92330ae218740bf81eb068e0c5c7f486a9068e4c8406a8fe101e2154c3319159050905fe0ae92330bea068c06492770a2a4bf43a8826b1fc2462411f834302fe3a7476394b306720c6c1a686450fda3dcc3cb90d325da3d1c33c81bb1e7905fe19693c3194620720aed1890346032403c815d02fe060476394c706720c6c1a687e91f964fd20c0c23f01aa4c841a381eb065a06046bb83170576097492c82e70c820c8c8ff8b4083034c8406a834703d60cb49e18ca32296003c006803b028608ac27c831705020af415d825d0cc615c42b48743237d05fe0ae81a3019210140bf8ec7298e0ce418d834d0fce1fa47e48fcb01aa0fe43b194571846112a0bfc0c902ba068c03c8513065a4ea4202834703d64c8406a83f9194603ac6bb83171fd214ac35585010d5e18c41428663057609720aed189034603240ae8343047d0576135815d02fe3a7476394c729660c6c32291ff00fa2d020bfc32d2786328c05a803b1dfa089c7948223052a17b490f8f7482bb0cb420280b927523b5c6518e9d01ba2842064c1a300f21df419c826d02ba31d45848b81183e1fb43d7817f18f21454198927724660604794866100f2252c4a781bd037e06cc0648f6d1e7a31842cd906082ff0ce403c8b81183e1fa47e5831d1dbd05760d1877d00f205740bf851524ee1984919417f86360ce41a687e91f9609b43a780791a8605fc5e291ed178d05763be831b03460ce41a687ed0f2e1f9c136807903f6145419892772466060436686c71e5205741708ae682bb07f42fa872704da383c0ae828b04de2bda145c7db1f921d3c32281e5263211820fecb5102ba2f0a0fdc31b06720d343f48fcb04da1d3c03c8d4302fe48745e3417f9c1a07ec5aa815d1e52492c65b8f0b02fe07f47ba8efd051a0c020fdcfcb1c1a1814925875d052a0a2c77e81fb26111df603c877d188d19862b886608efb068c03c8b2904da33b45d0815d249617d4302923319e1060678581810ed1198636d854713fe4162275c2311e79068e27581a300f246fc9b9452b865a02e49d483f90a0210c4077902c834701e40d191ad18f5093e65c87e8834701e429581a3049e1d4428a833124ee1b34363877d04be0d1c990866101e2474a3bed23324ee1b1c36683310a2a1d44137c3471fd21df2127c1a30a5609bc03c8ed904be383c12f81eb065a38149538347062e49649a7831f28b21fa47e5932101aa2104078825304b24f5414280b927523b5412790378086088a76cc339215a0d343f48fcb1c0a0b8c9998c7899733f2c90e41a38a5601e41a090370ea21454198927724663fa476c81eb04be3a0418b827f0ea2068c65c51d586360c745c0509b84fe425a76cd23324ee1b1c36683410ea20cc47f485150ef932e6366819319724efc38691070c3a3b6281bc52b04de01e484d8c79063e51643f393211f920464635851b244240dc3708cb8a1370b8c137508f82324c8281bc34103260ce491087790dc219049368239028a0972295c26f0a5640da838c2e3186d40de03c82e3211d3f3610e82689f630c7c8ff4e05a3aa31d26a1d21d1a85222608b839300e514ae137852b11112f2618d834c88c30794230452ba46649dc36386cd066201e468f8e0506864d6c29592fd0c3a0b8c4a78c610aa64d2422d85c303363d743a481df07c211ba295c52b05c6253c5ef8b8120c22f246304e05a4ee1b1c3668331246614543a882690432083c10e861d02860d0c7f4831704fe040c00780390aa6170c7d8488984de22242fa80791a3e496418f945905c61f9c3f48bdf1f923f2c923921a911309bc7028f71111201e468f92590c0a0b8c5c04e0584de09a4444c32d00f2))))) (q (q (q (ReplayFast.packedGroup 6 0xb442e785690ade173439c873d091e2d2c6298e8716060b5c6194e8798a61cf439c85cd0ade15a42e782d1091e2d2c17082cf1629314e168873d0e7217342b785690b9e123c5a586e10e1a1c1c6298e8705c22cfa743c6e10e7217342b785690b9e0b4439e848f16961c343838c531d0e0b8459a4e878e7a1ce42e6856f0ad2173c168848f16961b8425d4c5398ba12ec6294b4b98820b9c591448f9696123c64482dd1645123e591870d04f2332ca0482a317364f743028fa91f2a3cc4247900f1e392d2e16c82eb0dc22c543868707166a2cfc25dc3390a363f048d342d18b9e171c2e682d116720bac66742d18e7a15b49d4856f0e720b4415385cd0ada173c25d8b4b073a0edc23e8f2b1d5a3a1c9e381b30e1a3fcc7474f2ba21e018c0328f3f03663caa5a5c4bb05a21cf439c856f0b8e173c2cb8b4b04f20a8c18492a721fa3d9a5a5cf2f277606cca348f4289771cf42e684cf09764ebc75c44bb8b9e171c59587390ade0b4495382a70b9a00e416c84bb1695315e031910e96970bac58d44bb811a0184031947085a3171c2e782d11616312439e85cd0ade15b45a58c5705ae30e43868c6d09763e1c79793b5090206cc75c8f031ece3d0c01c92f09697171c2e682d118ae173c5858c490e7a1ce416b8c390e1a4f7c63642d18b9a171c2e782d116720b846674b418a322d0491042d18e7a1ce42e385690b9e48cc9ea82d116561b045a582cf16352d2e38693df16950b4639e87390b8e15a491993d505c21b041688c910e1a33949efc4bb1f594f761818305222a412416153d58b9e171c67b82eb16b54f4620981ff16f94f1e9e38e8983663a229e3cf251d4e41241ce8eae95674f1c553845315654f1e22f84591a014f0e2e6808ea613146498453bf9f0611f47d14f4588ba118c5514f319e6206cc7a253bb9e5e06f475c53b5837a3cba9d7c3a1024a3e4488a8f189f6b3ea47c5847d1f694ea62678f86a74f180c7d4539f89aa149286ec5050a2e437493a538f864e05ac9c7538d8a320c7c291882b105a3f247e592210ebe1b843598746a7134c7478a882d1f961cb4a24538789961ae4287874d08e6145c91f882b105a205c7e584830ebe1d6c17b840709e54e1618f86052422307a989c6cf26254e0e33d879710614e0635687eea5f740fc29244c18a2e13042905229a43a1b049145105a5f644129bac33f1e2939be1988e6ea6e70d1c9e3536f868e4ed2137c32f04dd1f1602e87c4a6531454994505b8b86416a803c509200d4d86194925328220aa286bd0c521ad4d6e19e8be8a69f1c3425652ed8a324bb4290439789420e5a75bc339066e0cd45fc4ea39d460ec475b534b864a1d7a999c5a30e4941f60aa907ca64720ac7e491e8a63348c45254f5189fe112a1cbc06f072d3d2e2d385529e93134c2618aa483eb07d42f94e939d263d2c1d683b91e913d2e7a583a11ea1451e9c491469f671b447d94cb7996e0dca7d9c1790af93a6e2a981ef1f653a5628c84e29d273a6c749839f1d294c5629a8396a6270cac3b74b4196822232984d3130a454c060a39284a5db482c41552bb8a324882882d00f220a498a953c30b06060a8a93dd20f03560d0c08a814aa4e7400c98d9048a4b7146419c831d09c5496628c833909c5492e00c800b017547c60a991f0a48f0ce4820523589fe111a876c3890b512aa65548ef121da45b2554caa9155a4a64542521f87723dfa455c8af08a622aa8d6d3d3235947fe28c8522a3e3055c11251bf99a2322494c8cd4a35b37cc6ae8dff22b237c28d3c31f28b146262ba863ca2db2ae42298aaca2b3014c86747d38652494ca0887d2a2974e7c25a50ed88a64a6454350d388b2117c848c4d51a0541c62b5856f05453bc67788aa8a0c31b9c3788ce69eeb14647a3c33908393ce619c8a109e37208c3af4cb7808e32da78ac51926293c3613d831304fa4f72785c32928220a94151815324a53c26289842a9c1b054c7064ef188a62ad276fc53525753b662848507156d3b265498ec788b23322760c327271938360aa81d69c0b0c9c8f84d438ae60dc2699c3450e224d5a68fc4131755341601d940099e71d4c13c916c99db051407b4cb7864e0104022938e994716042d94c7589b60fc2611cc231e72070c7454c23836e06e474d4bc7872e150423d44a5894a47025e2c31d063e245a5e1c50928912d5e284850719bd2d5622f8d0496a70ca45a8cfe9275e0c5a5a0c80f0a452bde315846928ad2b9e27b844694230c7ca0694489403132c2648cd093ff02a4948496f8a8e07da3e9c143004613d407b477d89f6113a3b1c2eb05b228da3aec2a50d4a19e2357cf111d32047c77d46ad901e1492355c31d063e2962354c4d300fe117c1e146798fa64d82330c4c309aa339a295cb67064a301a008c011270d11862b88638860315a42b88742857b1454a1342958bea515a128c1372501082e0c991491d0103d606b8eda8193032407a8b5326da08fa07ac07901ea11820fec16d27cd03d6105807901924db482a80f525e6094479e8f13056241c464740f581920d2c12d936d01ea0cb403c85f104164c3c82a859d0c821d4c0fe940b062e07ac0d78301052a05bc2e781d881eb01e407a8460841b136c7b340f5841614ac07a81391e26048477e40f581924db482a852b25e63bac987834b04b61d4c1058079062e) (ReplayFast.packedGroup 6 0x4946e486891b81124641a85990922155c41fc1251b8d124639885830b62210c3f8883f077e438c2488de8907f1f2c0288868906b20d43e5449187720eb42488dde906b19bc2cc87310b06014484587f1108604946e48dc721a219dc1dc83ad092236fa2ccc7570ea220fa248c59f221e4ea21d4ce2b1c32392c2cf910e80b307440e981b11ada356c6ac87310b3201644e38d710b3e3594248883480b306c415587f110860164398858703a61f242d883990ab60ea24e3c7570ea219bc3388d6f107f08648eb459983620aac3f888430b0e074c3ab875502a6443c6b0855b228a3cfc2d883b11aca359c1ac85530aea35bc33884391ae10dd612a81d106260c3c16181d303621d543a983750b3235b46ad8d591aea161c3ff85a30fe2443c392871d1086358424f872720ae35aa2ccc7cb107e168c2cc483f80a20d643ab87550ea6054c88785530aaa15e441f896b17d61c9424f89c697d73734734873525bd271e02887550ea613f4258871d0e4e4b7c6de8dcb08fa370a4b5c1251b8920fe3aa8753107e396470d8725076e127c723483f8eaa1d4c1e083b91c4638641c1c49f0e490dd612a81d106260c3c16181d303620dd488783831c5a20fc1d683b91c2520fe0e984911ac90e0e73e87550ea60e0c41f8d6d1ab635d46b082b10e3a156c393818e907f04941c1c7550ea637146e68dbf1b7a4214392871d09161c9c1c190cb1e7d0dd60e983751ab61f2e0928db686eb074c1ba859d1aea16660928dcc86eb074c73e825503a20c4c18782c30b520dd41588dd086eb15fc0e881d3036244943e5880506ea122c2cc8dbf024a35922ccc1d307060e6424883ad238a38b2248c39903a635b41cf83a9a38a35821bac1b10afe44943f888430a6a07440e987570ea21d4c38f87271c6e37441ba825f04c618dc0928d6d1ae235bc1cec5570ce216c21bac7530e3e1c9c0d8857f224a1fc442181d103a637441ba866f092204946b68f3f07520e942d88d61073a359c2ab8047257a35ba248c1d3036216dc0928d6c86eb0dd41cc915686eb12441ba81251ae10dd63a9859906ea327a2ccc64506ea326a248c37517d50e7672383ad1ad50dd672d83ad1aed0956189830f0586074c0d884fd02a6077c2b78375073a15fc2e185bf0b2a166425a8e6d1cfa0c3c18982c31be60c5418782550ea620fc6db8de9056a124441c8cb30c8a32b241fd08b0f9620147958db890732fd45f786e517f10eae71283a11aed0e760a98313061e0b0c0e981df0ade0dd43ab875509fa443c2a98359096a0e7441c873f0bae0eac4e38d911c6e25ac1d08dbd1c42124441f496b9ab20acc248896a9b2335d471a83a11c45271e6ad8ddf0742377241cc313061e0b0c6f784fd06b212d43a98e6d056626144b586e512f10e761ac8313061e0b0c0d8839d0756175c27e8359096a20e46db8ddf1bc637b424682b512d520e61ac839d09fa12d44e38dcd1b8620e46df49c78ea60ac44c2896b12f21b946ba81271c9d0eae27e8359096a0c4c18782c30ea6259c4e389d30de237b41588dcc873b0e746b58e2b074238621cec39d1ac20eac709439d873a0edc6b243758eae1d543a985970e4a1c742a9873d2559074e0e7837503a6364496893890b46443c6fd83b51be14e269688df3075237ea968c399059647146f9839f1be1364696881d306ea13f46c884b527120e6426c5389873247149c451cd8af647329d7c7311cd94ea621c8e14a5a34b441ba5397873247129c4d389073e0ea470c53899c560ed470952d1873200ec83141d383a6073c6ff4d9180ca0dd41cc91a286eb073c0e98dff06ea073c0e381b11b21476e26b84ac9b231fc418783131bb61ffc6dc91db058a382c159908b21be01546f98d9125a221ce1e984a110e54b466fd92d11be215ec83952d1807611fc23e8da31c120a7c7ac51dba0ce1d5c27f84f902a6476c6fd90871be60d642d18425221e15e46f8847d1c11476e83382cb210e37ca1bac1cf038e074c0d8875102a6210c6ff8ddb0b0e4574704857925a2382c1ba8dfb0e763fea1bac58722ba38243ab91db0e6e37c42db90d1107a380c2ce83751c0e19d46fa52d18b0e457470487310b6e16d4868855b1c0637c4887907506ea37ec6fa88390cea37cc8ccc59f1c0d443e3ab875502a60d5c2bd8552a10b16142c38dde9c5b38b470d83a11ad93f062ad85591c413ed6031803b038e022a7cac4570c06401a79fc55b073e427a14bc29723bd3cc62c385b49e57016c248838480030e6c2068561070200041b34f25867214249c44f1d866e3c1e1a682f5046d3c0e32290408bc30c94302900685a3178416885970bb93ab61f092d09d1f3a3c7568eae9cf73c0c75c812f1cf53c0e098812b1e053a2679281b71d113afe14782911e0d3ab67be83b71f213a3e7478eb907423e1a747c39d07563a9a0b4c02d052205a2743c2172331314e10b939698a3164c8424b4b8b9e4f0c2b6873d16963e1c39e8b4b1d721cf42e682d1275e2d2e39c8131169611f475f4b4b8ada04c4753476786c21212247cf871f5a120478142d7806a05a2168c5690b9a0b5c168923319a50b4616b82d10b9e15b42b485cd0e721cf45a58b3d04de1d9c570848f16652d2e39e87390b9a15a42b685cf05a20b5c1708b4b261a0bac59e4b4b98b609bc3b38b7b18a2123e3038fb485af)) (q (ReplayFast.packedGroup 6 0x1f2c013901f0b611f2e33884391c0d009e39a85b7108a3fd42408027024a367409b8d7a8b633d642d846118c2214a41ba829f009a384c70a85a7024a04c46de901f1c3118462948375053e01340a9857b0a5a389c8e387ca8a530dd4026829f02a614a42bc852d024a36fc095901b1b5114a61ba804d038a07240d881530a5218446e485a70a5a443c2aa817502e637346ff86770b6621147fa884d024a36f26e6cf591be238242408da29b930a7c6d8c04d038a37ca426c02b22e1184602681c5240a0a7c02681c502a637cc296c7570eaa0d647a54529809a07240e2829f06ea15fc8878529053e01340e2875709fe13e40a9852d0b0637cc7058e0306b215d4212452d809a07140e48dfe8a5314a433b8dfe8a5306c42948e1b1c26160c71181251b7a12ac6e645298a5214b4015840d06ce1fe47fa884f108a18446ff85830b6e1c9c35c8e331cd236c439b849f1c9912364268d350c210a7e02681c503a60a7c6ae437d891a0df23e4c5092719108e2518dcc853f01340e281c91bfe01340e281b10eae1d542c283ad053e0d5c2bd910f210216943e493af21a216dc3378dc90eae1d4470184231be9372633a8e06853f3724029804d0362377c975829f1c9a04946e590cf0e4e1cc473484a31b610a7e02681b11bc20a7c6f4d2eb00a604ac0928dab1b3a40846d98731219d37862bc87550ea21b726efcdc91c4204ac0928da7203636f26e6c7550ea6169416087249b9306c41d6858500a643346e44db18eaa1d4c6d84dc98b0a45726d8c5a50e35364e3aa8753294921de71087331c3120d61cc91151c5901663aa87530e361c7424582ad1b6101360268e5b03a60c3c18980590b86165c2e282c5106a21dc64e82d919a1259e9358c8918820b54668483582a615bc6c881d1a38a0eac71b405982a615bc6c881d11b2601643ab8755221e154c6f9830f062638941d08835058a382c6e485d712ce0acc6f74dc986260c3c16281b10ea637bc159898512f21b946d848359c4a20d439c873d1b83394423e8e6a906b38941d081b10eaa1d4c38d871d0916128c15688351b6342dc6284d93809a074c6b681d11ab936463ab875506b23ffa026c04d06e904be01f82170e45013602681d30b56077c0d88d93025e014c86783ad0b0a1f246d885b68f930eb4029911a825f364c02681d30b56077c02c81b102a604bc6ee8e1300a2161c6c890e30fe2210c3e483bf1c2a10e470f839d1c3a166634785988f93161c3e48db1a1a219bc2cc8e1c9b23384c3aa87531c460ea425585a3222a15543928399055a063a097cd9303a616ac0ef81b10ab60ee40978ff5108a16dc2da8f310cde160484285991bd2379c21c86771bc104be0d880591b2604bc6d88dc11b2237246f584811b4137261dc855b0eaa1d4c028818f055a04ac2d88da909464cca6e0c55b00560ee41b38405036201646c9812f1b621d5c3a88153008603ac6e080510262063c156810302e605ac31e8dc91c5e04dc0138d809b931d5c27f84f906b21f9421284a11c9d370607580430eae13fc27c81531bbe37b41ac842502e6040a6d8c3b90ab60c3c18986e10b060b142da88430fe2438c6ef8deb00de11f42408de31b421284814412f8772156c0d887550ea215e46d885830b6a210c3f890e30dba0a7c0974db18af21d5c27f875509f21d440a98db106b210946c8829f0db936c63aa87511c6a04c44b98e2a9b271d543a887270e6a37f47354d91825636ca1d4c75709fe13e47118e1306b21092097c12b1b4101361ba83a91b22013439b87351c99013609783750752364402c85b101d606c441a8d93009a15640988e4c809b0eb4798884702621e7c3e2804d00ce36526c9c1d30b56077c6c9910f0ea2155c2ac8d8b1cbe085c2148ede9b2706c40978375075220d41d691671e6136462bd87550ea21b7414f85b1826204ac6d543a99bde0dd4097910f0af601643aa8751075216742d889738e761b522d8d10f0afe06c44b983ad0b6204ac6d84973875a443c2bf857b008e03ac1bc91c507ae25cc71f8e4110ce156439a8d9300ce1f124b9c3ad22ca210c8ae8e630cea41ec9668d8b0852397a1d4c12f06ea0ea473645b1a2ce45721d4c3ad036243621bac1d31aed04be887857f0af60d5c0e985ab03be06c43ab84ff061e13e43a9831302a60ea46ad8d6502a210942cf82c51aea35c439882b3138e0dd46b585b1025e166466089731ade155c2f3839d108a20ec3758391195904be0e98265254204bc6ab45b19aea16ac0d887531ae61d1c2ac86a1197a25dc66285b104c621145fa864710750ea671b81d30b56077c1d4857b06ae1d5c27f830f09f20c4c0a98425058a0dd49d787491bde39b402882b30f9201fc54648358262378a3e5c1311c550ea6887866f0b320ea46ef8e2f00a2155c3388e310b3a38d49cb88688753443c2bd83570eae13fc27c8153084a167c1d48e650ce23eda1d4d10f0b3e0d7c3e58e5d1bd2155c028886907820ea48e6812b1b5d1f2e33881311c924734248c12b1b590dd61e391c4804f009c2ab92b684ab104c1b3405984aa07441ba805912d609541ba805909221f2c41a85990e62160c02c81b121c61fc4421839d107d20d63988059036219bc41a85b707320ee45f5d1c51c4920d642187f121c61f2a248c37504aa01640d88def092220d402887c9077e) (q (ReplayFast.packedGroup 6 0x2bcc19e849110aa2c540218d770ffa022221ec15100f61d543a8843d1c8e395c72c857912e510f621e855b1c4910f6013880710861fc48338e5110a238843e588551ae616c46e58829087a37aa42ac585237121460a885790eaa1d4436a873b1cd9162e01384ff09f213f42cc858a900f39442c281750eaa1d447358579100e16d439386d4900f054401381c30372201c01391d1106a35d46ab90210242356241ac02708791f2e0e181b91ae61f2c6f54807a33a356a398cb3d0d822c0a325d2c1091613622c5ce49232e162a0a8c1510cde163c03d837b02ea009c712864b1c8e1cc42ad86010b5e378c42190671066370c403883503863ed46b548359c8e1cc437087491675201e01391a507d9192e1ba8e2502a2201c2ad866f0b1e05d43988601038616bc42190671066192c6bb480782ea163c33790db1086419c419855b0c02192c8dc8d768c97009c2d8864a8f970f847da464b887a36da300c05d10d1176e3ab87530486217a2d8c03b07c242fa0a8c15100f6396c7288e671c4a16c470785db1cc205d401387570ea6180429a866d045e090c6f78807037646746bb46018ab605d40138601232e363420992d70fea3fd483388451066427c6e8864b0f9651cc6f747cb8376527a325c7570eaa003c01d90811aee06ec6f74601804e009401781830bcb085c6c645db8b32383a0a8c37502a219c42aac5db1c1d054603d83751ca205d401381510b6234445ac83e12759054603d86e102a21d0a248ce6b1c4a12046da41518e4e0dec03d81510a6a0dd472886e10c8216a42c78175004e1d5c3a891d11c4a36d42ad80330b5e21144218ff520ce0d9c41984051ba218d40368e610826363475693ad1bd235da21ec03b07c2454a1bac07b1cb5054603d87570eaa054c1ba85550aa6422421e8e5b0b1e0d440ba87530b6212442ab81508b631b849d74491804e474403d837b0b6246b43008599092116c600785b0887b009c0a987550eae154c00790890b1e01ec1bd835102ea1d4c21e8e5b1f8205442f285b10c0335bc2cc91ac8bcb1d4c0ba83510b1e01ec21e8fc10bca05463388151142e135c4e445e586f601ec21e8075235a176e2cc8e608b630f84046455580f615d42aa8e610ce2396a2aac07b0af210f42ba85550b1e05d42d88e530b5e210c833883321e2371c0a28d988b63179c03d8579087a15542c7835102ea1b843a187511426353472d8e6b0d6a44d221ece5b0e5239aa1bac58f0dc201ec1bd835102ea13f47238e19095a156c1ba85750af2392472686710bce1a8439485af108a20ec3a38a1286eb156c0ba87570eaa1d4c0a9855302a239242cc8dfa82a319c42f38893144227cc37286eb226901ee1ba83df00f6009c6f88dfb08fe11f46d191d11c11031e0988dfa80f70dd41ef856f0b3201ec0e880c71cbe387423e8e48818f0dd41ef856f03a216c4013869120de176c2cb80c70afe17941a885e71b82388470c8ddd1c46157c0a890eb0d4248320dbc1b721c507463aa87510da9031e0138e1f1c9611f423f8e6323a236ba03dc1d10d2216641ba83df0b6215bc0ba80270eae1d543a881530b82154c844800f0306085c300864b00f6031c21e87cb00fa23a23e5c7510c0601f447b443d9192180c45740c78eae1d4c72e8d8920a210f43368de71b3208bc2c9809501ae031a325c0270ea21d4c4f68a2f0c063874724847f08fa36b48e88e5e8c0322fc03e88f08b17104c6c2407b8b1619041ef80530c8a0e044008ff500f61ce41e6cdc11c4901ee1ef837b09fa12b41ef84ff0ea20f3487b807b13f2282c25c8e5080f70084007801d0c223984300860313ae22bc48684b900f60d9c70c46118c9623a21bac5b102ea009c3a8875306ea383c2cc869103a240ec3088b3f167a2ce459986450c97180c4038de68c231d4403e8aab154e2a8c3018e6086eb009c2b783751c0e1a440e8846e8b63009c6bb83e31a0a0dec013856f06ea521a294c5c10aa50dd62ca91dc83a30e0c01384ff09f21664629843082eb0dd40ba839903a10e0e01384ff09f210b496a842a86eb0e6414fc027011d074e01384ff09f24b1c743842e82eb05d41cc8bea83231be42f3885110c906361598b1c82eb054c3aa875706b206442a9859f0afe14b40ba83b107720e640e98d671ab635c421d8d55046201546ae89c70b3235bc2f3864b10aa1f340dc818c83a7009c85c419182ea0ec41da83b90732009c0c890b91acd06462bc85750ab60d3c18783130876074c025806f00e201946ac8d5b1ad635bc6b98d550b0e10e46b885e7046206446ba82c302e506460a886a1057214cc3e6819083a715e40e9803b008635cc2408d5683a735dc0e4c027011905d601381c502ea35b41cc90b8838b054c2b78d9082eb0edc1d9835f1c7a391c03a8399004e0c54187831312d620d4037901f0942396486a85a7193210ec72a8de504ba365c0db82b304622bba0b9c7550ea6168c1c1404d9fe64acc8244027862a0c3c18981d3009a07240e28027073237242d39049221e05d414f8d6d07660edc71e81731c8d0a7e1cc90490b4e0c54187831307720ed41d88d6b02e6359a0bac3992092169c18a830f0626358470d83bf0782385470c8173a0220e5c24f92dc804f0a7c6d88153009a14b40b981750af215d42d386110a520dd40e281c9036237fc7048e031bea) (ReplayFast.packedGroup 6 0xa7c1be8df11aba4f4c1a78375024a36e406387530796128459f88dd222a2cd441d86eb1c150df6722829f039216042aa86710aae05d401387511aee0dd47fa837d07520f2c0e18b3d17d600ac0a892d70c1e179457043a98aaa155c000817502a6070c2d988430fe20f3471085790a5a0ea40db8ddc879b05d401592d7026239342bc858a86fb0df435983cc86fb39142aa829f0b0207246bb83750bce155c0ba80270ea20f2c0e18b3d11ba238469a43758b0219c42ab8175108a070c2d9429f839215540008e131be635942c086710aae05d401383090626070c86d88451fea05446c0821709ca42920e4c0011c6e00ec03283cf039101ee3ab8751231100ce0198ae311a217ec3c540338bfa183c472878a80030df403d837b0eae13fc3a9849100021654019866d04ab035422440338d0e383a000ce25004e0954206840f0002394c96a8d8680030a7c2488e2504aa1034000807b07060dec01384ff043200cc2cc8e5284ab1244712807b0706095421e8dff0a52394c2b081750bb637941ba812f0b7a361a21ec25500f60e0c1bd8175004e16c468083eb007652fc21e45b18922095414f85db00f60e0c29480010cee16660dc8de6853f01ec2d8849084ab124403d8383004e166412a92d50432361c2fb829f1af116c61bd84ff08920a7e013904f1bb6000401381bb053d09562cc8491000201ec1c1837b004e13fc34e80330b6217dc12a812f037235f212ac0271b1e35e40dd82551aa917de1bd84ff259d16c61bd84ff1b0e00fc10b87230891166633784911c4a01ec1bd8175004e13fc2cc80330b62394c6f285610b7b1fdc0a845b189fe009c1bd807b092200cc7128175214616c43fa90670e4e05d43aa87531bde314424591f7275d16c62c2855b2595166603d83830432383a14fc29f1ab914a63ab87512721091e2ca866d048e1122248c37b00f648d221ec07b06eb0dec27f844886cf104406c846484331d5c3a88575043218f214fc05f232100ce82784488003389403d838306a205d401387570eaa1d443a98153000200cc14f856106ea15bc1be840d16662d1c47488e516920d9c2a987f50afe17042ca85970b7a2d145a186730bee3994371878a86fb01ec7224375853e0004019807b02ea0df42bc843d06ea12047204375a2e23fc41ba443d8902395a1bec29f0ac20004019807b07060d440ba80270eae1d543a8875302a610f41be8e3d081a2d1c47488e516920d9c5a185f70aa61fd4339857f0fe239543c590810b3a379472c86ed21bd0df621e829f00f60e0c013837d081a19dc5a1437d8b0a0a7c2b08001006601ec1c1835102ea009c3ab87550ea21d4c0a98491232e0df46c186710826054471f8b4711d223945a487f51fea17dc2a988450f16167479f86e31c85124603d8df4887b0a7c2fa8001006601ec0ba80270cde10f41be91970d3910f6337829f0ac20004019807b07060dec0ba80270eaa054c71e840d166623a41b383eb0ff200ec427818303f242d49a18e5486fb15842c285b3108a3fd48b881511b050a7e03d8e45000201ec1c18175004e054c1be829f0af20744393843d08fe1d5c3aa87511c92391c31a85bb0ba2238c2a9443d804e13fc27c84fd08fe446472492d51b090a7e14f800086fb00041be829f853e03e418484f927490a7e240829e86fb1d543a885790daa1c9c39f8e5b2232398401392d51b190dd62c2867721b50a7e0138e5f25aa362a000c07b0002391212ac217215505460178254800336d4000840d081e054402180270ade0a7c96a91971c050a7e0138d8924aa35fa0a8c40f004e47440a8829f026e362c6c38d530e6a014c9958f3e82a301ec1bd83eb081e009c8e88043010e012c09b8d8b1b0e1cd48674129a2023622000cdb500f60e0c01388e90ea22d1c0ba8b3300860dec3ab875502a6000435c8b4502520fac2b78528825313fc96d8086800336d4013807b07061d440ba91d10eae04a472b85850002397c96a85750c6a362c33790e68003156c2c286770b6621144218ff520ce0002094c02711d21d5c3aa830f0626054c2b785530b36165c1628deb1cd20acc58b407b82ea009c0a8807b06ea161409491d103a21c9c21e905708fe210c833911d1b3a0df46d9900f210e36821bec58506f910f60948151004e47446d3843d024636f221ec12902a2009c8e88da7234a04b46b0412986ea161403d8151096e05d47e0812910ee16d44219067223a36f421e92e91ac104a61ba807b02a24bac2c2817508fa35cc39b843d20ae372c4219067223901ee03d81291cb507462bc81d0845b11f472f412982a204a401381c31ac208b48e8847f1aad08b66b0847d1ae504a60a8807b045a04a421e8dc4845b08b40948150845b08b401d802722d606e46db443d8076009c8b5422d80c600ec013808682a305d40138151087a0dd42488e191c9e1cd42d881c3037235ac6f18dfb0b4a16642dc822d1c92392c8a38d948b631cd472785590b0a457442187f120ce120442a8dab1ad616c46f1900f235e370a2d8c05d0ffe063c6288dc3055a122c771449186ea10f40ba849107c216c46bb858522ba210c83388551c4916c624883e100f64eb2248c37500f612440dc93ad106a37ba248c375087a1cd471285590b0a1acc0a88175004e1d443a983130b6a2cf459f8b37108614249ba8f1520ce)))) (q (q (ReplayFast.packedGroup 6 0x20c43d784d905161f2a3fac5170aae11cc98884950c021fd419b943104691fd6494860312711f2e3a985bd0ac20d2c1ac8357029602f4294926507d601d4391c0e5115e232439188408a53115c294479f8696096c9b6930b13e626ac06d850312ea0cd426185171356158450d8733863e1072397c5170e53130c20e4723863e0c6c464944511391b8e4f08459117d06ee0dd85248d5b101c8c1469d9566115c7a24687875a3a8231ec73d261d16ce1cc85b28bef0d2c12d45e58baa02222edc5090a0e279a2dec5131fc116de31392328b330cbc8fe43cf8a220f3a0e1c599038516ce26e83748b63040c0a1459985c6268a2cac6292669163619881428b171b3c2bdc32b054915be13c8345297515863a885151fc1156e09d8f048aab3e0c2098eda8a6305ac153452988c622ba262cfe106ae389400083090626008400784811b6a0a8c08144ad863e3d1a248c3391e2912361cc83591c6e0d5c00b800f01120eaa23ec1031b6910f61ad835d1cd61402211ccb91059103e1a284c487e31164291429f820a047c0a580bd01c104a609485151375074e81f851c8253268c28983f10252130c4cd4129934604a44d5851307e2103c4d989930c06152429d87590c6a0d641ab835d03a612b414f89c30dc225947c58519067a1ddc4438fcb08fa41aa207c4d513450fc609489ab0eb2152429d89930c6a4e9a094c9a30a26264c453845913460dd44c5850306b20d6c094846b088e270c32083e98cba410419f8926879f0d6c1ab926e879b27b4918891e87970f2c4f0860f12250f2e301860512110ea61b0899286eb003c1cc801701120dd21c1c6ad10fd0df6896848486eb0d5c1ac8e8e86cf275c4f9860313f10a7e1ac835d269d091e1dc8ea8845b005c0078088843340bc4e1412f87d204bc1f341d386b20d74962412986b20d6c235812883a3135446141c989d2148a0e2c80d082906ee0dd8520838722ec03c894e8377146428b845106b20d6c4fe84470cb227cc23188b482eb135426189f482a31334290412f8baa021a094c659088d036e3a98fe0818f17a42f68258811b14d429f863881034604972814280f70c9430285090ec101c62b08150806717a49268634804f14142904001804e00cc000885303a637d2023c709095900ce00080470af6409a013c4510002009c707402b88b2349a013c1d310a5000601380c708a2072401991b300e20d9c0e481c51bfe054c0e480330a5a15e401581c5000201d406381750cee37c44268ff5108a38249e987350b6d014626a8f24806707240e28e5b1c4a05d4000802b018e19dc4268ff5108a4b346f7402b839207141ac8001018e11441c181750eae1d540a9803300f63874729802b081e36240468e5d0b3e154c2bc8e5f0252379c2c381bb00a2380c0978d9901b602043cf884722b904a603d81c9011a3974013807120a2380a046c07b1c0601ec06381c90252379c01391b30c821144046412980f6031c0198e1d081e36240e481c51ca600040158451070605d40dd858d1b3204bc701407b8066031c2288383004e4b5410c807b081e35fa03dc0c708a20e0c0944033818e11441c181d103920714063845107060a7c000802b00ea07240e280c708a200cc1f8838302ea009c3a9855b20be1fd47fa87f1108a01ec5a481c30a520ea43378ca28387156c03d81c9000205d40e18de70b0e01447989125055a1b9c0b98fb6838701ec0e4800102ea054c29685791cbe4b8c7db8423107d01ee0e18000806707240e28001018e11441c18175004e13fc59980330432394c0dd8de7236601c48288241089500ce0e481c50002054c6ff8e03037615d42968dda800719cc85a40018002000c0e28df3000600040e28d6523ca07e4709856f018e11441c18175004e1d5c27f875302a608648cb8e2f1b02158420681510ff2213c019866f0ce6091c71840338eae1d5485a8e310b2a1a1c4f085528007000401380031aca00ec04380c708a213fc96d4003818e11441c1800306ea00cc6b782191ab900ce03d837d00660ea472481530eaa1d5c1ac8e5d0b3e154c2bc822c87530d64063845107061d5c3aa81530aea08648cc855286fb0d643ab875502a6387470f85750b3e154a03dc0c708a20e0c03d81d19c3a04a610c8df080f705d42c080c70cea156c019807b0b5e21147fa90a300ca11441c1802702524b5410c8d7e80f70d64063845107061d540a9872703a20df4399872f1cbe39a4294807b0b46488a1bec3590eae13fc27c81531c9239342ba8729084a393a019c0650076009c01943758006031c2288383053f394c10c8dfe8007009c14f800286cf4144046c2411ea100ce1e9808c80070d9c2fa8359018e11441c18175004e1d5c3aa81531ada35c46b085570cee167c1a7840d0aa615e46b9873506fa354c1d49169108a210c7fa886122e2000c246853106ea356c6ae8217214a0a1c36281b900650ea66b685871ab601c482893d30d3a2d0a1bec6770aae428c7fa88450b5e161c6ad837580e241446ae4367818e05d4013867306ea35b46b085811aba0df46a990e721461fe440a83671aaa06e46ad824123650d9e339836686fb031c3208451070604bc7a84375804e0a7e01d9172818f072406381c51cb5031e06381c9800238da063c0c71c8a10e473340c79c8a15542ab85ab02ea009c2f385810392) (ReplayFast.packedGroup 6 0x398472280011bb20c5427f830909f210bc6c6822b082207fc5d541c38cb235120ddc46309c5025e0078229044a025c80b414187224a12097c311060e0a82094c12905d20b8c596412996020bb458640db899a12fc67140218636107200ec339183d005e3729220801f070c2668549003a003c39380170aa20b7c17785550652259413c80210546481c000936b03ee3f8484b81410251008600b80210ac226ea010c00f0e4e14ec2a687590da9005e176800f802e003c1ab82191366229c0dd89c30a3215844dd8685105620b47e48fcb0042036c27c81290a26264c90e8827128e241c11684d70112262c097807f1d4d08b64e1899b09b247ac4b28fdb124e486c24689aa804300841ac835b0c21036e7f0821913660d641ab800101b6394471b8e451c4a08b439f8d771cb6513c8ac42198ac216cc10c855b145108660dd8a2f063e1a144158837103e1e6c10c82d9069a24fc4c282e305d60ccc4ae88fb04f2064c84b899d206204144fe86e126211cce22c93808b670ce428c85b30e661f2e18e879f8a0a1072399c5610e4624622d9c5b30e661584391893900420b64175897f1fd623da399c5610a0a0ce428c8359002e003c1ab92ed083a191418f8a1b05d6123447b8089139e174c1328e928b6714643918a250ea216cc4e68505263a20ac7e4873306360c744aa891505b225e47ed89332436123450b47338a0a3dd2391c3390a321b8e28487328d0b00841ac835b0a4a184622884468bb7118c29245bd8e1a49b22adc02120a9155646d82ed11e515462a889b305c625522a8c2ed05d2251a2a1c07d01c914a628c921a8a07118c275c33f1e05131677484eb1ee5123e265929887e314641f8448d80420d641ad846b088d1206235947e88ff074c8f4443da51e147a1f4c4cd0a490f3e2669290879b181c7b043cb8a124d2a1d4cf2303664faa1bad03f247d08b61f0822c86bb1e4c3b041c1862a070212dc3a5077e3a7a0bac50d08e603f491440218042070a06dc4c5087900860ba80210a0e0d744c9402181b6008428c825b0a450d7606d80210c821414923412f8752262a06dc64100420f2c06d8175115e197444d833f0a0e0dd4976835d06b2005c0078357096e04ba1e5c0210a320dd40ba80db0c820d641ad84590cba24a419f87791116223c3ef879b089202f4783899286bb22ac22c845f1389008606d930b02ea27b40108459119d00861ba8f5d06ba036c985817513da141c291882d1f960dd40108017001e0d5c00e86831f420f342aa826104ca085c47d907d010e3a221aec0db261605d44f6837506b20d6c1ab835d0a2e27f422480bd119e11647c18f5d028a1a0c2578fa1096e104c948437581b64c2c1ac83570d0a1a241e5846b06ea274a1e6c3cd246628ba12dc0db0c8220ac7e4825a879705d406d868107961144320924707d10f2e91985da86cf0cf4820417582ea036c1ad835706ce3c243418f5c86eb08b4749436788d2036a145cea705163aba0bac35b06ae1144784845106ae0d6c06d83cf0bea18ac289842d01424c2c1b38175145e246432e893913760ce4a0a41758a1205d43b0436788a20d5c1ad80db0bea18ac289842d01424c2c43a887d1f921f541b3891f138648dca09893e86cf036c320851904b71de419c833f0cba249a0bac31f064a241a06dc0db02ea1d4c2de40db8386096c06d428b873e3aea0a0c11909b5036e06d8175038606ec0a0930f06964dea06dc175038606ec1ab8f830aa214ec2a680db1cde1b547d1813b09023c0212ac337069905d62a485430cda05d412a4245a70614920e0c001044905d60ba81c10b7a11ba0e0c4670381074617888408383070c2288141096e1904292882b106220dc7e487970f3615840e1850508a2123c0e085190ef2469c17889ab1f2a264a0e0ca2113da0616301867a82eb070c22885430a9219b411781410c8214ec1ac80170ea20c2418a80011c6e3764246836708de141431a83e107be123c7308d771cb60f2c0e08225287e23c48288610828305d40e885031fc2070c2b0864106ea15241b385db0a7618d42288357091e05041e58fa90ab611fc7c541418c82070c0ba81d10ac20dd42a485430cda0d9c2818fe1028204fc09d853b0c6a003c0f5822b0452091412f8317030a0a6414584cd0385140e0e1817503a2158432083750a920d9c2ed853b0c6a11441ab8309062a00047308e511c4a123c1e5822b026e11fc6da448f9376491c51743678ac2114423389cf13a61424820833913150a2e1ab848e83a3070c0dd87530c8214ec2a683571fc216f42b0813b02521b5424781d109aa285c4f18fb1144905d60e1836706b20d741ad8449028a12bc0ba85430a92095433687530b7a0a2c7ce4367838615242a181bb0cda09561ac835b04a90a2e0e1825b8a521b8a0ddc34b03760a2c12d899a85171e7c0dd90550c82145c06d8129096e1d4c2b085bd1376264c01385290c064e0a0ddc5f70f3e036c281834b0ea60a2c3e585bd0a520d9c0a5813b017a06ec3918131024a04ac77b41bb899a06ea391c82d10623f2c3d7872286cf1e7c14583750ea616f429480db0f9617dc281930b0042005c082811d0e0e40143bf8641099a06ec4158831106e1f6c40f87970f3619ec33e87f506cd1f2e2a88e6e8517008400b879f0c7a415406d85030bee12dc0dd882d1f96)) (q (ReplayFast.packedGroup 6 0x1c143bf418d8b061564863417392620bb449241318a12146478a852105e23c6a08dc5090a320d72034c50d2451019e8be82c7034d01862868f3880b301640308b7d0c062e0a030c60f0c0a318a02ccc67170e181c63f404d800201346eb82931b3d01361489078809700e40a14031809a35dc03380690236396c018804b1c6e445410d404b800237642ae81bd00520eb484f8131108a39443df8060806300046ec811b1cb615740338069009601346bb81bd1cda160c01881731c6e0eb484f81250256210c6e88db520ce03ac8a192c08063046c73680590e86396c0008dd9009a35dc0de8def03ba06dc1ac87c707721efc7128031218636d20b9c11b1cda01643a480670b4e400c1cb932080b3046c72d806700d201346bb80011bb201640e68e37031a05540b9852d1fe6400c728857103c2090c13183c11cc2399c3388d10831b01a40008dd91aee06f46f781dd031907362ae81bd00520eb484f8c9d05a646520b9c15500b2046c72d806700d201346bb85a70a5a0e5c2bb8dd11c4a0ad41dc8c9c80b3046c72d806700d200046ec804d1aee06f418483131cd60a8c1488c5918762c341d683c1056a077471b8e5100b2374208dc04d1aee046c0988e508237019c08d8e6d0e7a072a08dc00f00ce012c0008dd9009a35dc0de80290eae0c4c27e811b0e7e39ac8de87bd0fe206dc6f781550b36416c0d6411b801e07fc0338069009a00043ab875506120c4c0ea82a318b230ec4a882b3056a37bc6e8859b072e154c71b856d075501a63938069039639b439681d51cd501a639387510ea6396c39a93af0bc639aa033c06700d238dc2d3804d1aee04940988dd1072e3942034c00f00ce05543ab875500d2396c2cd855302e607347074069809a35dc034821a80c301840b340698b0a00046ec855d009a35dc1d68067037a0b049d7909f0262210c72890670c95019e15680011bb201346bb81bd00520c3c3a983131bde0b1416191151c6e437c3e387bf237a04c47358e5100c2128c0b391070aba396a025c0011bb201346bb81bd00520c3c3a9831300960ab403380691bde0b0c08d806f1c6e437c3e387bf237a04c47358e51220e01844878e5a80d30c3c0344173800237640268d77037a0c24189856b0ada41c473583ab05222c0a033c30f06260b1403682c6809701346bb804b00da086a025c00f009600543ab84ff09f237bc10c8e6d00ce38dc03781731b2610946e88e5116961d2c2bb82b11cb6457c712422d8d121122033cdef0b26086473680011bb201346bb81bd00521d543a981311ca208b473591bd0f7a1fc48f091b11ba2019c2518d9b0e4a08c42ce8e66845b1d443a9873b0bc508666f7804b000237640268d77037a00a4159908b0f8e1efc8de8e6b045a01bc71b8219218108b60268d77043704946e8421984360eaa026c04d1c1d07563aa875103a907fe0008dd90eaa1d4414382911cd61cfc36b41d58ad61b520e5c7550ea64ae2030c0011bb21d4414382911cd61cec31f40598b4e0e5a026c059011e075472d804d00c239441da910d1c490186026808f03aa396c8cf8def00b200046ec830f0626440c6da80310f7a1fc43ff8dd120c6002c01e8e25073e38dc16584a1058a0472026c08f03aa396c8cf8def009a01640008dd906120c4c009800700ca018471b8dd1073e20a471287c704361efc151803108f9013602680011bb20c5427f830909f20c4c0d8822d289e06cc6da82a11bde0a3c16d80630f4636348cd8e61045610c49e88e2480b301340008dd900b206c4a2781b31bde0b6c03187a3233607fa02cc0011bb20c2418980591bde072c97880391b6a0a848dd4059809a062402c8e5b03aa1a441ac82d11cd901660008dd90aba161c02c8e510e6e16d442288430f7e1fc401887ff1b6a45046e840598b0e00046ec855d0eaa0c243a88753062601646da82a100621ef43df87f1108a1ffc8ae8f311ba239ac39393af0946426429a871a80b300e4881906300ca37448ab8e36809b00046ec830f062601341ab944f1cb6157402c8e6d275e160c2da88430fe2467c6f782c50c020acc43482ab1c6e327402a8dd10e9221cc6cd4059801e39143ab875500b237bc0aa82db0b7216942a98d8d0432399c2b985810cea439c7124059800237642ae858700b2394439b85b5108a210c3df87f100621ffc6da8dd101d6018488a87c51c6d01660008dd90aba1d543a982cb1c6e01748998e670b3a0164393818f25be0ab430c8dd086af003c02680011bb21d5c3aa83090ea20c4c0ea83571bde06cc46f83591cda165c2a9856b20e21cc47354359861e0c4c37082c520c90d5e16d87a30431013672280011bb213fc18784f9062601346f781b306ae07541ac8e25075e0e6c7288e3707a20b2c8da8dd1058e39b4730842b056a103458b43599c8a01341ab81d5000237646f781b3007a0d6472883a3232638da1acc56d00023764184830f06260f6c83a913b0bbe0a8475f8dd1058e39b415a8afe86af37bc0008dd906120c3c1898e5b074a0eec1d88e371ca2389416590751cda1d0c9d782c51cd60a8c159829118750136722830f062616e40e583571cb60e941dd83b11c6e3944712913b00990d5e27f90f7089508b60d880011bb206f40d98d7718ae37ba0ffce251cc200046ec831509fe0c2427c8d8d045610c40ff8d1e8433) (q (ReplayFast.packedGroup 6 0x7a600881e887b70d041ed41c388d2070a45dcd43196d22ae2d0927a8a930e8c2a44411868a1042144c2f30511224e19293469113034c44442d1862a0b42403c3310f6218cc05c815d23a24d323e9c1eb242d165619785948edb135408d47658ea24e622cac62923e1022e1978594803f1d4400f832f1fd2022c00f832f0a9615140ab8153068e0d0c0a487650eda19b444987d3045617d440389bf124a269c41fc5192401201e0458807107e0b644c0483f8a324804455480785b2248a3e9c3470686051c0a4876d0116201c28a8ed10fa5201e2a585450cda153c38e92331f9a13160aa8f3d1e263ddc26282b912451db6a2f801e8ecb007ca2f80c8884f141c18d81ba8117007c19783d4803f007c006801b0176022c09e941c81171e141a3800d0036007c05d83f90f0a04fc09e87510a9615141ea81490cda14048bc84270ed9007e3a888070a220fe47f6801f085a119c198854b0a8a00340ab801502b20f5418b8347029209a433683cd011622ea00fc53d001a409c4038511227a49dc288875107f2140429e800d02ae007c2a781590eca0c5c23d837702921e8a403c8bf107e201c2a5815502a607749699232917f201c13383470f0920fe03a88bf107e01e44a582e3133d20fe28384591186039c3d787ed10621e141998343069620fc60f91ff137d230e0548785068620fa45fc785131e0d0c16c8968900f003400a83cd010e0f340aa81530f0a0ccc1a581491cea114445f88071dc2035c74581b31d0922fe47588d911a6239c47c831d0a0e3a5245dc15502a613149a288d4916b021c9a248af86720cdc49d48ab8f0a0d0c16c8970914f118c781489d8fde226e40783e89127114487c845908c6277a447d4750efd222e0ac81532211221e39d82a690ef118c1f4487590461302439d1e9119521a65e488658fde215640784c690a70dec428c1050929213e2658026909b1424290484784623cd2422c7ef101e20d628c84c7899a009a1f1c5f524650f563a9834b1fd10f363fb8e0d251220d41f189af130e17541f283d505be25844d389030a9614f40aa815906860b0c0a2811925c2265c31c898f098e0f321f1c8350fee383494481b102aa0b6417689cb0baa0f541f188c1142a211c86088451e69211e7a7884588c6280a41ace0d001a0054888458d8a2a16323e9c7d3106920fe48182d911fd20d64a082e312c120a632084c4902b1de43398522900f05540a98ecf1ce206d476546358c6a08aa3ffc63523e11fe6488923113bd1fde0aa800d002a054c5dc92888feb0ce43efc7df24391fc61a389348fbf22043cd8bc88fa70b4c16c89448b2b09842ca47858ea20cc47f445f38c2a1e14181830d1fee13dc2f947c7832640c23e2c7c51d0604ac77a47c58242049473c47bb81ca4a3c29147b584b2484c1ab47a3870e4b8230cc279244d184631993548b671d3428687b4843b2a2c6488cb50c2232fc10e8ca5268211645c985b3067218622d9ccb519220c7c1a687ef101e16cc292421d996a184465f850919220c7c10e85130f460d3432587ef0bea203c89e935f08a2326c26485248f470ce419b8cc10cd62fca308c61119211e4e2e181dc8b17117c292421d996a13342c58a8b027e028465a8c910a4a20b441888370fa23f2c3d7879b01ce01d403f807d05da0b8c64d8b1b197a30e42eb8793183e0d345c9831f267632fc10e93128f2704dc0508cb519220bec1789445197e1424a2486b3054e056c0b582011725162e2c58145151604dc09f8cb5192225c4282845908be329464d815d016e02c41fc92e11726086c3f2831d195a03cc28b84c30a0210743a983391981162e5458137014232d4648897126422fcc19b858b0a0a1164652815d016e02c45c9831d183e07943f487ef0fa23f2c407820102b618442668cbf263a284490e8cc10d6630e497980d30aa1162e54580a1196a162c05e85b32521162e648932117e60cdc09b8cb502960c2c1f488370f3640bc5e482ed197e30e42c58cbc8e6f183c32547358a165312398d21d104648fa396d28f01c91c8626185208daf135c85946d58a2e009a348c6bd090d1a1623c8111096119c600c8013001d198e389870f036d192e18f92110699186619b8cc1276e2fca308c2ed05c632f4a228c388c03146428287932439177e1c384ae8b7344b424345b586722f22067c1eb015e033c92b45b3899a32d22d3c515246649dc2c384608b2f199432f81b6843f084c10f83168b27032445b4587865e4e8c1378ff70c3a06da2c2c59d1fee17a4048456d8bd2167c0db45618ba61a6a2adc36b016e10b2159cfaf05663d0a2acc4730a2e12522aac3130ea20c2400082a10db9154e3908cf30e350106020918106f215dc3b7400f801e3c2a2a8c00f26c115360078ec08a93003c74d453b801e5042296c00f0fa512360078b5088fb003c5a9442b801e494a212c00f214110460079364881b003c3dd43db801e44a21e8c00f0cc50eae00793ce874b003c4ec43a3801e4d0a1aec00f29210d6e0078c2086b3003c9ed4357801e447a16dc00f22f50b4600793cc8597003ca1d42c5801e4dc2160c00f257d0ac600792228557003c9944293801e4cb2121c00f2691086e00792a48433003c95441ff801e4a720eac00f255d0736007929a837b003c8464091801e02420dbc00f0aa5008e0078022834f) (ReplayFast.packedGroup 6 0x152e2b885eb02a5003600688e08a9300342b24545801a15b229ec00d0b2d14b60068662898b00342c2442b801a161a212c00d0b4d025e0068096882300342a8440d801a15221edc00d0a590a36006828c87ab003421542bd801a0af21e8c00d08490f360068410874b003420643a3801a16921aec00d07b50d6e00683d086b300341d24357801a0e8a1a4c00d06b90c66006835a859700341ac42c5801a0d5a158c00d05950aae00682c4852700349eb4243801a0ac211bc00d0555086e00682928433003412141ff801a086a0eac00d0431073600681fe836f00340ea4159801a07320aac00d10790246006809082a700340db4023801a008a00fc21f0305006e874876a802b17d4a01400d803e06c400d8155001a00540a988b4825b048c0968e7e803f006c0ac87f7003d06ce28381578636496200fc01b02b20f340a98157065a088c00f81b3017247c42a281550a9e0f547078f3d0e560d0c0a38149068e1c7478984c51eee1a0415c8f5d12da227c22c8968803f006c0a9815702b20f3419682230172007c2ca8785116e230445688bd08ae1354292882b1f9221ca0d9c01b0a9614f419680b90ffd056646c815911f20f5419482e311ad05660ac88d911d623d40b9c4cd0e45056600f8894827b135420e404d8f36469a00dc04d003619740aa8157068e527200dc04d045e23a42c9801b02b2097c47a813d145606cc3f88172836705540d94173936e3fa418c817282b326dc1178bc50fe205cc51580d502b105ce0aa81570a320ce41a687e701aa3f24915825c82b305540ab83492945006e00d88a3134e164c09e801b02b201341a3801b02aa23640b98fe903671e9c0d98dee82e70cb41364159809a097c48189bf0a3223ea00dc31f0b26142402688e902aa003400a8347027a006c12f872b010e1e9c6f78d77036a225447c823711dd006e1a3854b0a7a00340ab8015003618dc0b991a702b2287448d870308f905ce18f85090fd23f2c30b81730c0a225c48d823788c649620b9c7e91f961f9c7e4831f0a121fe450e8519067249643bc84510c82035487c4159a34e0b8c4ac414d863e142423186051f9d04f6802804d809a04f40a688e902b225844c0897b124625c481787e712da3f242944159829a164c16c814d009a26fc11b89a71146249419f8509114d0136026832d07a904f602683430e56152c2a2814d065a1f84336815502b209ac6f78e67111604f40a282c2827b04f41188172911700c41cc87a702aa37bc0d882ad02b21c9c2eb82c3028a396c09e855d00aa063a3f0c753068a3fa20a6d30b02991cae1968fe8829b0134474814d137e24ec51588af205e1fa47e5872b13d2143c508864b0d6617d4479813711161f820a6c8e9009a09940aa800d002a053445189b7124a236419f872b131e143c4cf808708b20fc403e904110621ebc07282311d210536474804d04ca053417588f4829b0134457814d0e5702e431588f2829b053402682650e560bac473472b865a469c3f7880f0fd23f2c0ac81530a1e3ce432586b30bea23cc09b82a907e248744a5414d809a19bc0fc88e9029a23144488899205e1f9c3f487ef1f923f2c40788b70a32142439192bb17861de43258523096e1cac37085890d66157c350864711821e2c425861308a622a42e88746919717d4349413d9b363fa2026c04d133e013411b813d124908de47489b6827b01344518509009a09a4481832524be263c289813d046e0524a0f92f9137e17d415bc4cd023508de97c8683250504f609b813d07aa26fc19f823725061904127c4cd25d908de0a481451fd237440908db4809b0134127826904ce23a45e28935261622bc49d834d0a32232c3f3864124150136127826904ce23a45e28337069a1f9c7e4804d122e4c2c48d85192456232a026c8e9178a0cdc1a687e91f96093c134826702b2054c0268237056e14245e192310c961acc2fa930b13d211a4289913d026e04f415487e1a43a256215bd30b145508de19b834d0fce3f2428c87790c82232c462928311fd01360f288e9178a0cdc1a687e70fb63f24127826904ce05540ac80bd0292051411982370c8201343a792bb0dc20b34465897b056e0ae46e787e091970d343f38fc925761fa47e5850917861c8c32592590e5617d422886930ba61754460845f13950136134941f11d2232c0268a2a849f23a450388b7125a01e4817824f129523fe4f2850708b24962026d3412616003400a801b115e27a450685130a12284432586b30bea003c4ac92f9027a04dc0268fe891f7118c2f048f7864e33ca479c15702a60cb411548f18a12192a439c343069621cc44f48e9803e1e14451834305b2227a472c5d10061238e288876e91c303440658023084a426a46fc5d304c6077c01d81d8857f0afc15d831691bb054c01181f1037a46ac0d548db84fe497246ac70105020b1a469c4f5070e3f740a284ae91a309847f348cf86621da2464c00b000e04722b2c4252641156e1c388028aab1d542aa45598972156210fc001043d0ec6289855a802f146400b42478762091a1cec581073905a62b281689157413c45546718002513a2b3c00123410c26005867085af159c16b42d1861a0b420e0c3090381230e30f91b6917f00046ea47a7800237621adc0b506b50af63a882bc8b4b16943d343ab8a8a0eaa272c32909c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0ca2f8812913f49f408e81e901d61632409ca970672294415bc31d10ca0d3214ac2b715862b042848a97063e4c2c55e8f95155e19ac5338337112e4e144788451052a294215bcac1056e2a5c409887b157915462a8902e90272a5c0288abf0a122bdca1c8aaf14ce11942298aa50ba23ce481787230d661f9c25b8fc924421b843a34465863e142492c42b7958214245288325152e0ce49c28abd08ca299ca098aaf0c1e0ada232c0270a120ce49c2832511623ce492c902f11e21c8c2af87e70bfa183c7e492210ef21624350883b1026134c2324899a3da208c4274897866e138a44ac06d023922462e89038900f090c20685c70d2518460f5880704be184243dc551234d1ffe38486ff02a519360f883d08be719342f9476f8c5e1dba3fcc38707f2119c22347f78fce15ce7e48354823f028407c858c804f009c08f456988ce0fe43d18501076210a623c82ca884307fc0a5437d83fe0d221b4c88f25e50d561c387790eee190437087fe86a716dc2e8846b00820f9a1a8c33106fa4a2c3fc858c869f02c405b8022838b15ac2b488ce804f133401340658f9e0f9c1b48356804f01940e2811f004e1d3c28484210a320d3c1aa835106a6460c290882d1062205c40487f70e4626c445286a91312135c1c38e2888431d3c28c850906aa0d4c8c182f70ae62662013c065004e047c0e285190e9e0d541a9850523060bf417b841d1331009e0e2811f004e26e419c85190e9e0d541a98505098e460c41b82f726710df602290c3242a233a013c37d01f2071408f8519004d0df608f81c506fa163428a87510a321d3c1a7835506a614142909183105a205c21088cf0d66120a210c34f06a210a42108e17238638421bec1c5023e14643a7834f06aa0d441a985050082460c70b8e111b4a12840908dba804f0d3c1aa850506fa009a40dc393250920660cd81528ff346044674495a38212d20e2c065038a12543fc8a230be2289a3fcc065038a12543fc82ed13711fe617685f11381125624a8999116627ec40d89ee892b125451387f91381125624a89b120a60b7c4b1449585da206424a895290330b644bb881586961c5ca5a41c580ca071440a8819137226844cc887b216226a243dc7050efe19041a58753114a118c12285f50c0618144c8887b1209206640c8a0913ee1c148588a19118e176c41588370fb61e6c3bf8641222e24dc78e80bd26360b644be4819903217dc459487b81720574196851307f2515ca158501086249941158479008a045c0de4819903217dc40dc81b261627c240dc5db105a20dc7e5879b00f640bc48593b71255206603c84951299205603281c5069e0d4c5168a0f0a1220644f588cd08b2270440a85252682287c4168837123a202c3cd832d082a105c81785f50142234449e481980ca27ec0e28a2d10321b044ad89c11a9221d440d88cc90eb11e408880ff22a9206e507834f06a2206c3f687ef1012203c354852513a211441c382cb0db1206e81782d9127a260c162931a9033283c284834f06aa120c40c887b17862702285d381179107160e2834f06aa48cc93b86b30be2283c4f585050c4e120c50f8817105a283c2ed88cc838b21d491992770bea1acc2f884050a160d3c1aa8353141e287c2418457038a206a43ac405069e0d541a9923324ee07542fa80410a161acc241881b101a105444889ef10ea283a448c45108a6224498289fa912321d44e884d7251921d632981a68a17141428589da8ae714243a6835506a6460c17e841c892b143444843c98a1221d435d406580ca047e45189a105c62532020c3310a2a01042c6804525ca0de42b988ce80cb225428d848b069e0d44282889700ca385c70884d907a6047c6af4065912a225c282851b09160d441e484d91c52019408f8d688793225444b85050a360d441e4811f8a420d3c1aa8351105620b440f8817092a047c24243c9879238a41ee8d6287930f1c1e48d6880cb019498a9072912f141428d874f06aa0d4c8c14895912e22642868891069e0d5444a8485102e20b436a88a312992256286889106aa0d4444a894d0a2e227a44ac895114701e445c48958a2e009c1aa8351112922661aa8351141228b428b80271056207c24986e1261d225e1a7835506a2225c28b85051132121444fc027112b20ac40f88949133205c83648978be2283a3fbc34f06aa1fda44ac121092922461a78355243a1b0483b488b80fe3ac2439d28b1f0d205618f850f102920f613c899c902b0d3c1a9845b0c06479c42045278a4e054a3ffd0fb28fd1fe61a783550d72143483b93068fef1ae428684828fe3064c1a0820b047209723f0c137206e040a3c2c26502de172c0f0472b8d663f2c5e1471d858a052a381c0791531198e292928f24f10ee613c8c2517e2008a182c1eb060a09fc11288d1007e008a1d6c3ad1f120e847c943ad87720eb47be463796aa348a2f5d0a7025115ee13c857a883f107c893902c8bd3090c11445a78a1e0fc2034c4cd243a01a443f84e710a9169616982d91895165e12f8e808b2b1b240a945938a1247cc8f4458787f2144c3a88501066203549908ff724ee18b430d905906b6054ca44839123c506d60da81668b0b141c1f8456d88360fcc2274565815207949fc889285733d0c15c8f188aa31fbc40787e71f920ce428c8509102a23c22a7c5e916d9) (ReplayFast.packedGroup 6 0x1fa43f787d1102e3f2c4078313106a3072189c5130a12185c2fa916f06be4be40508bc30d660fe418f81e50402056c41a85130a12133490e84c7062631ca3ead02f234e3072333c29508b211d60b98d1c80074c2c0018af702e62f02001c02708b214246068d1d13aa0cdc81785191e7223c43f3855f1f921de43bb86490c8e000c3508fc487630a5428484752682496c1d8855da826197482a8d1c8763142492d930b076111d623a831f0a1250e492c9267178111d6985831f0a1249641d8c16318390a4e1a1814b119a0f4427f83150fd507262ca8135052a0724228846308b2117c68b8d0907f20ec41498bbb08ea305c06a93211daa0f44273c2d9043911d61fc8513063e142419b902f03ca284447887e90fde1acc2fa87d1102e3f2c407913d22de02841af8201099a4874263815b18da0c4e27383291e1a24bc2424293863e1424a2b815d0bea03e430b84cd00d2220408d8c6d0f3634e4149902f182d07262ca813508ea0a54284925b029a34e49a08d170cd607220a6c2ed0a124e140a6807b0c0a0bec17582e310fa21fc3ea8797101e302c333867f0bb602942ae81670b02134c81241c9852a0bb4284925b039214249c2814d066e0cd432083131839203617582e3160d11d609a859508ea226c463880d177621ec5e0480d863e1424406887b05da347469e815d01f2235c0348c7291af0ac416c8cb2918f4edc3358bae913703541a3831f0a124014406831f10f621c45e0864120160bac5a74475863e0a5428484751136203443d87b51839226e44d88c7182e235c63648c79136231c14a48d7866e1f7a463c7b505c62f7244dc1c906961d4c44d8b6b181a05742898d4901fe0b2c1a488cd114f0b645f7489b852a1ed643b902e88eb0c7c28484750f6a203692c8d388f6b1424301887b0c961e4619b8c1c88eb072418f85090c060bb47e7864b0c820cdc19a83138efe30643838bee8393305c0b1c89d205d04d614a85950a1204d40b194132872335c5cf84592462183c054887d10fe203440781c90835058e2848ce508c6058c5cf88fb00f61814274929710fa19ac406924919ad058e67284630a124edc94b8523105a3f2c0b193b719d64a5c0678463264203541a3831319ae11d4351c03108ce3912189c5090a4620b47e581eb065a180c7ca875b05e21acc820864104ba01b445b83d50626000415441358b2a0a54284813519ca22d42318791188a0c8c3518b9f0c0a169c7e746a38f22311414a85950a1204d445a86a319ae057407c80688d47339423186a28f230a5409a8ce508c616543c8807b113621fa3c8c2950b2a142409a88b506961d4c6728463173e11d466b86a399ca180c26682450b4f190482a447582ba144c6a480f901fe133416583490a4a0414466882f0fca1ee4970813300fe332a09ad30b17fe165414a929719d60cfc09a832524be335c289847508be332c2348509098e226467385d1114d11d62848523208220b441886411f961ebc9418761017a17d49b180e2826b33ac5cf8af719ae169c4168fcb026a058e90e8c44826b009c675833f252e2e7c57b8cd70b4e20ac7e487770a12116482086490c8e190441887af105a3f2c40b8995026a0bcc0b180e501ce02fc06080a7099a041c83586090826120c35184752449041e01386a10d7e1ae43db87e3104a1e3437c8475020d058e03e8b2704ca01fc6a08cca826b009c675833f1f921ddc5cf8af719ae26543a687610ebe182435087e30a661e440b180e501ce02fc06080a708161e3409a847509e5058e1438b9f00fa2c9c0b1826502d63ca2149c3470ea64fbc0f5832d1fbe23dc18b80b902ba144c6a482971e1a0b1411583fd07f64bcc318848d00da0a4a13dc26103d60cb41a393371fbe490c10d82590f6a03fc9f7827b09fa33b2462cd49065209e490c87fd06120f541628ed4914702e4a164595852a33a42ca8d37114634fc802829519d2165469b88a31a7e0bb469d8c1b066e231443b88c6919b0f4475e88cb88021faa463c34b05b22f2465882eb18e223dc383879d169a09e40f68c2507a123166748c1b066e0a542ca8d37177e230660f88778fde203c43b48a388c6230460d834701aa228c5df8505248e190480582eb1699228e19c851908c6307c92d87e70fde141c7e4880f1a361de42ed83f90c82134c451844a91831414275459599d216549858d3e917b141c92d45958b2a22e45df4595867214641968af71a361164283858505da138c4158d3b06363f24638922105b21b8465882eb068609e4a049031169a481ca05819b0b2922e619c8519056d22de9f78fdb023922d66758bff0a063392459c82d07d1154e7ef855291630c9444c48af88c6116468b48ad86463e52454c8a508c62eea453c82b105a3f247e587790ec2190446548a597822dac2758bba9147119c685469184860c1214ac8a30be20a5226fc0fd0d210a5655d8ac109be0a5453344dfa00a228a14ac295152e228c9858abd09be0cdc817938511e21fbc52885f50c06203c55785130172515c9af84511e921492451c2951586146455d4295852a2aea409c2bf04b90aee19c8fc324350a5614a8813114629444528a97157a0ce497e8aaf0a0e115c9238f030c82299c1a381eb264203543b2825d0576225607888949147228c452cac30be20a52451ca9706720ada409c2950be2)) (q (ReplayFast.packedGroup 6 0x20b441b85891f961e6c44f8be50bfe2f6a44fd02f05b230f22ffc31f0ebe1d8416c86bf0d6a17ec49085fe912b1c2404841518a3205421aac4d706a92206169821c87e3487441183f09077114c825465b8cb64eca409ca9105a62a021aac46b06a9204616581170e6307fc1bac1bd11950b561ba8c9705aa313a1bac51906ea322c6188c9508b21cc21bac51905aa47a41ba8c4288b7310c6248c4d08b62f5a3ecc5190a0a2a3452f8a8b150e132c294845703a51e465308aa115361464294845d207e412a380c013000e040a32ec641048916560f587e101da1d9226fc01901da47220d9c3d527ca07b43b2405f8d9605641ab824b27560e2485e805f088e163420083d4826b2254129406f826a000c03785b70365105e0cd840c8367137c20b85950a3206cc2638339106e1e6c60f82ed177906ce26f84170b2a0ce428c8003052a14140d98459175e0c74266841c836751142b68baf03662dfa2cac417000617c41768d3d288a0b8c63945878d8e0d5a20bc00300de16dc14a8cd708b2137c5cf888119d6161441887af26622c9c0378003082e197413193a101aa227c9904417852a116426f8b9f110233ac2c288310f5e4cc4593882d101602a4283806f00062ffc18980e701c60cfc6658075017a410423585d50c82112c9d583f303aa105c1af8c748af7086c7f544df8006517c03744d1816a008a037c06f0b29109e26884de841703f4243406f8416220414a842700de118c5dd88b91a7101be213820b110201bc5dd8d390adb141492d406f852a000c213820b110215b42bd85150ea24c841fc80d50a0203cc43c88cf0bea161c28c833910ae1904a44844b00de119c5e3458785c60b6463988c5196515ee14a80030af61e44460457b978215ec28a875126420fe443c850524b20c6c16c8b7f118a2e3a2bdc505114915b6457856d177634e445e8d168adb15b418e82390a0a20ea2b6c8af175e2f04283858511524964415834706363f245bf92bb05b21b841758b8f0f8e2b9217dced507a108e618e84630a0e02a430382fb264a13a420d88110f361f6411c42fb863a20b441b87d10f3608e640682fb183d082e14a80031102109c672846319d622d41a3820b19ce198493b9233273e17d42b8882b048a3f24177864123d22c9c646819301aa161c12e81f30c71082e14a80031102109c5cf929719ca33ac45a856d188a1d44198832105a632342bd8cd7068e1454198875101aa4c841fc810f0a0211ec17387010f1a2c9c11c820a8af70d1c23186070b0a20b441887d10f2e0354990880d0cf6078c32088128adb000c28a83310ea21b3c98985f50ada4dac13c857b0ffa07c41ea456d80060a5423185150ea2323419e88570c820354990856d07f22336a44850101e61f922b6cb9f00060a5466b81e90a0e02a42c2858d105a03fc40587e50ad922d628288b4918f0cc43a8936b031609e4449c1f10ffa003a406c0a90c0e081a213c4270b2b032414a44278006109c3088295119a224c46b880d0b2a231c18d82ed1a7a346428392588b2b1d447ed8594901b145446c880d0a930cbc1a381eb0f1a1d4406780d52642152415f80b504ba01042c6835b00860714366862f0af920360f583470eca035499080f1023a01b4129825f101923661a381eb065e1d449898fdf0c5e18740a9834703d60354990835b1fb222da46bc8930ea2339466b8ceb252e141c291882b10623f243cb88d719ce48cc8f482ef0bea3234593939b0cf5235e28388d7188a0b4c64681eb01aa165c1738b2691af0d1c0f582b1191a0d9c32080d52642097403688b6919b4edc213483f8c5e18740a94427852a0324213883f041b1334106483f9102233414a800311261454197883f11b2239c1a182790d9e087c989483f800620fc60e88d717ba0c6c92c850725fa303246bc2d917de0bac4708af4907f000c41f92fd11ad20fe0018515065e1b3c98985f5107e0b64659834304f2087e10f82a2919b0a5400185f11199229e20980e6884f0a54064888104d6000c1978751052a224c46688a70c86109c473c791112634e463685190636138c28392fd1a2d109e97e84268c8705ac13c864326d5109e3c888d7183a30345ee8519084d235e1718c7311ae317a470c6cf26a5229e44082950006233445388d985b232b2453c00325fa0a5400188cd114e0a5400188cd11260b646598ca111af141c27548cd916a141c97e8cd6918f0bb4637489b82d609e46798643825e2fc479081ed01fe008a2fcc6430bf219ea449d2fd115d22062f880028d2b090c34a437588b20dd243ec53922991e4619c8790907722bc92c8d1c904b1dec3e947eb8a12148c41192308fc709949ca47d58ba61d0a3c6c75520650a5e19680b902ba0c5c14b822a8bff1be4412878c84530c9c9c7826b0451037606e8d76804f009c2ff478f804e1e3a002c02700091f4e01387e28f6f009c41d4533804e14ca3c6c0270f6d1e2e013878a8ef7009c3c6466783da0f422cac2ed05b232ba2c1c07f2241116e322860308b621c433d82f505e23f422aec1e511250ec636486d106ad0c4e03f877a8393009c0e486a101ce19f403e85831f8e4b8a0e4c07f2961000e0018135852a338c03c82e318d5000e2ca8295026a07241d884590626000a23ac2610fa50c4ea0984750ee21572001c2950006114498586670faa) (q (ReplayFast.packedGroup 6 0x82c141815107e220ac4168831067e3f243ed8fcb0f5e14a4113835500161a7c13280e500fa01fc591422788b6487467b400ba6420fc419f85190eee1b843bc864106aa1a7c01880b5017a002c1c8843b0ac2023c3e2813b0086470411384770485002e05a800b065a12d427a84fb08ee050c22380430fc2089c0f182430d1652642d4428385aa021c10580b501a60524990832d091617fc38682830bd609ac0b690e511aa267481a83110e86060411545eb8e1a02d419682650bd612dc258880309ea11dc1c891b30286090c166804326a117ae19c85190e46107418d85e985d62c3a141c48b2642021c2ff833905aa082c0a482830bd20e1c21d869d1eb917a63868803096a12dc26b84fb0c210a0e38680b526420cb414183910bd646cc1668311050217a22f5c8e711aa090a141c70d016a002c19684b509ea050c3f083111339082e05e93210a320b2c23c820b02a20fc4415833f1f921de43bb85290c821b8434284b509ae0e44220843b0062140409d80f704fe0a0c40385ea8d3f117c76345eb9102116a105c479091623d42ff8387088209fc0188501027603da0bfc111065a07fc08180af028613dc04f416183d6097c0fe408785aa0cb43a885150082517c0b080870232044408b8147028a1ea405a88550b1a010c9a6862f0c3a082c1358e75086611bc3b384d702fd082e28a81eb0eca4e8c8ef4087a8be4c84135820b02960c2c1998595070e021c237808f016a39d22cac51902a220ac7e4877911821dda043c393070e1ea4043846f08f239d409b80f68417517c990826b0a2a0cb4105847708f20b2c05a858d0fc2010c18881ef269a18bc0a986bb06720cfc19e899d17d1082e3a88501092a0ffc44a416185aa517c28a875102c20544416881704164c6c2f58111022e051c3d480b502da21542c688eb0b2a233c317861d0df21a7c3b3c66d0eea054a37cc4a1070e10cc266869d11d917aea2f851502960ccc452420ba8be14543a8814501aa082c467862f0c3a1ffc24a847108ee11e40a982cb07221aec05a84b3067e163425b84d717fa2fec07c876684170354a2f85150d6610ac38483910d7612d4259833f08e212dc1058bd682c317ac98d88d70222045c0a387a9016a05b442a858d11d6233c2ca81610d3f15042e182850eca083c0f04161919e18bc30e816d004a06c4a2f85150ea21c9c28c81f90916054c336869f0eea0e1c219869d248e148c796925910560c6c7e4816125761ef42c4886305b21be23bac7cf0eea11322cac32d04be1652475d45f0ea20cb436386cd23a6502c0a985c3246622140f048e9a1f60fb499e48d78672517c28a88a588561aee384839122621aea42ac0b5103700e42c647a98206008c057858c8bd70ce4a2f85150ea205142f584fb08561aee3848391096612dc26b8611a5da11bc96145eba38223d22dfc1ef04550b562f58151099a20ac4168fc91f96184416a8119263602f42df932107e20cfc294937525da1aec3708641059246cc25a92a3090313ec24045bf85aa4c6c05e81190c7e05444168fcb10563f24266932107e214a49ba86e10d7616fc165847910a91aee22d8cf70d7633d22dfc26503fa239c18881ef0c4a16fa16ac4cd05aa18044524611899a49dc46c881b11d24c6c7dd87a911ae18423d4c0070f5123a693b929511b214543a88149028a034c0d587a9059611e48e084b51f7609fc16147a9a4ee4a540d580b50b1a1ea40218e890251206e93b809126363eec40d88d788f2044442ac8d70d09206e93b809126363eec424929511b21d448e98611000e02d40b688e9201a163433688ee8c23040c40d858d0c8202bc9768333084117ae245861111d617fc98d88f910aa17aa47cd31b023211e413f88f501ee43141c3844102761a1401890f28bff0b8c2ff84d525323c9461e48558c7e0ce428c81450596215447c86e12576223440785850a46118c69487df18c523e631f80b5065a23e425b84b1096613d41c3843b0286411c86993be91f30ce428c841d0e460c6c1768c8290ab146413281fd11ce0c440f786250b7e1b8495d86b190aa22322dfc6b102a60d5c2df83910d3611ac95146b188ee1ac2475c5eb24ee14543a888eb08f2044428088f5218a1104342931b1f7523d625784b5096e23ce370849091d749dc42492950c220ce4479845101224c6c7dd88eb11d21a74336941891d7040c40d858d0c8202bc976802303fe12dc1c98f26812349dc42492950a2a0cb404888ea91e749dc42492950ea2146492385230c8220ac7e492bb0dc223ac98d91d31036001c05a816d11d240342c688ef807248cc0ee81d70c5e176444283872601206e081858d015e008c0ff881a91d749dc28a8751028a48cc31786db08ee1252474c62904ca239e05a816d044d18462f581eb04be07f43088347058a033c21041fd865a07f246cc1eb068e49dc46c876523a61846088932088eb11d430844d1815e134246cc32d03d60d043c69277246618bc36d48d7a18a12d2465c27f0ec923063708641250922f697b88b90e1219540a048b9848610342e38fb28323162418f8bc30c2e06ec3508190916b310c942838706f63104457c3610d510fc62828c0717ae0fc45fe48a999be48746214733990a34bc5e484cd0e650b5616a8c4a914b33ec2829299192917fe28283390a321334263849125da) (ReplayFast.packedGroup 6 0xcb40a2805b009612841bf84dd02fa050c27b817f02ee3f741d8c3e107ae01221bfc04b0942016c0a2800b10ea0cb426b837f028613dc0bf81770ac2112423783b10d121a0470240d99f1a091c3438f788097016c0a28147022e002c43a832d01ba012c1bf814309ee05fc0bb80d903d609ec115845b8df60a9a06cc00b10ea051402d832d06fe050c27b817f02ee009408b814701ba0a1c0fc84cd1dba3bbc797809501b2035c7ce8eb91ece00f47c382d70f821e9405684131f521a3c3ef442b899a3d9a1bfc00b02fb05140a8404b801621d408b8147028a016c06e8119065a4bdc0a8814309ee05fc02581eb02c2079c1ad86d102f9012e43a814500b60cb40a184f702fe05dc27a92f7028e0dfc2b0804707da0ec445c804b11750fb633680330b7d0f7e19c81da86ff05dc196814309f213dc97b838707220dfc18882a90da215321bfc177065a490c11585cd048600cc2254301865a016c0a184f70ac2112432084512081076e19f935a82ff045c0ff81bd013d054608082b481bb16340809277037a0a6c3b2405b815e116a005c00b00b6144c05c815d25fa18440bf81512642076c26e84670ad2453c7228d8d07ba03720edc3f9096e135c018850108ee11e424d902d2502453c318861f08a2054c36e8525106e1e6c29789dd21c905fe02d815d0172144c146815180b6002c08c81510855016e005817f03b6016c1808611264213341bf8459075b0b8c6344301a18a49dc18084b501223eea180d277252a0c0202dc17f001613340ed9321075a1844345931b00b617041bfc525105a3f2c399871c80b7394478c832d03f2122c1cc83870bbe3e4427a847900b60dfc3d48801016a1efc0a1902d0072010c7c38eb91e5e01f496c43ad82fe002c0ed83ad0123024498d43ada4ee4a547dd84b1060311dc41f923283b704640a38145056a0c042158145056a137405a8119028e045c088851511b249dc42a858d252a4b9c3e1900d0eca16649198e89075a083c09483df03b50c06266842b016a49dc42a858d25ce3b4c3b2820f24650ad608b81110e6105fe005832d056a18441f684b709ae00c42e08525106e1e6c0bf93210a5e1c3498d820b059602d4180814309ea12d421d85eb9e02048478b4301a636135c018870d04160b2c05a80d326420cb409d8043092a11dc4ce82c906221f84115903506024d622e6c68f08dd082e23c827f092a04ec92e417f865a04640888147028a128c0bf852f03d650e40b0820a8a5f3adc5e4889f17cd0fb600582b50c220cb429793210b9a02d43e287750b820fb40a184f5095e10ec091cf9d1e02048c78b43eda08e00e41f68803087617aa1f6ceb70bd610ec1f647c580160ad43e286108fbf00cc12b45cd8a5e002c15a86110b9a04fc3ba80310f521f1698d868a8f530b2c23c91c1095d1dd61c388030d15173600582b50c220cb42d892ab0d15170622f84591a0d16c627a84790b6114be15a8119001610ae345861087db3a3c68987df18b903d6237869d01e90e7e816803907d90e362e085cd02a5012e1c3846b11a6012c81e42b58e4e002c245851528be01041c684d7246611bc34e85f50c5e18743ff877524ee10ac78b8f831f4a1cfc1c882b50a5e3e7c7c7886b073e20144194775896e04640a284a1089a1904122868b19f10e3628a838d08561d9e1c8870909650e36020945f0a2a044408b81450f522154215838d07221c2423785c111d11cce19b82ed0e651c766169307185d0b0e0f5832d062e0004111824105851be61a3871c8d170b641718c3e8c23313c67f85ff81fa01a22f7c525251e039a1c6d2330c3a18bc93b85150b3210ac3ff8685075a12cc1ca838d0f521a7442a85eb9f3a3c5c0938eb4875b18743a88119022e051c0a291d30f52221405a88551ce9002e00585130172057497e83f915ee15ac990828d075a11e416a850100621fe41c394510cd90eb625b83f9020640b401c8043229e10c422884670bea18c430f85250062137441688310a021ffc7e5879708ee1b740a987430b56170c2cd8e890a0a0eb4597921d16010eb630b867f16b50a2e1d6828a851b0fe414684790a02177c018428d8bba0fe4165902d0072453c2188467087618c430f803109663a3c3ff828d0e32259a2eec3f90f4600c4280847708f240b421886310c3e054c1c894890b3a12ca2b5c3f902220514081902d0f4600e48a78431006211442198631093a1404a448e8f08ee19041ad8fef0a0a410207aceb501ea3bb216ac5ef11850a0e08b814503fe089e0de90f482a3057431980b90a260444816928080171414005408789f651fa005c48b05aa021c0058119028e051411385ff02a20fc4415882f1f921ee4294828311023122141c519067e1de43208119020a0d54266828301f2158425090030ad6023c73d456b84ca20a20fec26503f905fe08b8111037a05fa2b0c32d089e5234200814308b702d40ff4283826601fc620806919a5089e08881190a320cb40f5943902fe058410586e126de19040a8903f0ee5082e10584a1070e0e443a287490ad61772105c20b062e0a148e985390a821f3c3a184d70bb9082e27e91db0061002e043851909164c84005931b029617fc199815107e21654415883120063f2440487790eee14a432086e1116a20a4440826505ce0b4c589400ba642021c16a8519017a)))) (q (q (ReplayFast.packedGroup 6 0x12dc370849b044e12441629151029d050601980b5037100ce0058505065a0504019814309ea051403488f5153e17fc53a4069950203f4034424ba0fe2b4c3008a7c80670514990803280d32b5c0348a80806705240a281410016012c28284b7065a089c37084b508e213ec23b84790b6240b401c8043006611ac12590d70b921032019c505044e1b841b583950bea00cc22384510a4a20b440b8fcb073e185c569842714fd0e7e5508a9b153e29d454a851911590e561158311058d0dae40987d905ab0b7c2d241418016012c28284b7065a0b0c0a184f5028a21d425a8141059b1b8411342c381fe0b0608082ca8573491c0ed424184f20b32113c1cb042f2a841768ad4839712449ba8a6082fb18c430f815281eb089c011404b82fa085c025815d0172144c0e5803104820fe42ee843301e909060e58031042e144c1fc91c2846318fc7d6907f0b4a2a320bec21700964c6c0ae80b90a26002c6a480ff05061be40a59003061a0ccc87a83d5072a0e3c11892f702fa0ddc1d8815284631334282819d09ba3bbc78a92ed1e860ae41188a5e842f057410b804b263602e4289800b0a0a1334409856b02960ccc97686412911085e025931b02ba02e40058d4901fe1414141814b06665224266864125da06720e5c04b0f450676550806785b22a42025d2fd0096019c0ae81450172144c146406780ce0e1c01881450a26127c24c849481db1e340a9406781da00c40ae804b0172144c1968067008616c4889414f95422a7c54e8a830b2629d2033c1452642002c076815d028a053c266804b0e02052401880b90a260cb41fc8af7051a03d4280910308a2107c932847708f2126c2929281118620dc318879b02a61b740ce826b0fc20c440e580671d11072e5218a350b6a28e20cec5c30e85053e076815d028a012c05c851309ba0a32076c1450096144c0a4814f01da00042b4414f82ba02e419684d70966200c25787cf249e11e42d8940b071a0e7a076c14500960e640ae80b90a26122c0a4819d08f203b416a84b5029e2bdc10b414f865a07e40f582c304460c5c0e582410ce2053a0cec15d0172144c0ce8102842f49043fc419d86d64002039c2651145012e0ae8d4901fe0b2a005c32d001621d402580b902ba3524141821702960c3487a83d5033a0e4c039419d8c661ec43e1822a80e7012c0ae800b0172085c43a8d490506052c18690f507aa4c6c16086f9065a06740b5842d09ba023ca2a8072885b012c10b87a287db4df47ae419d82960c3411582230c5618c430f826b033a01cc04192a31ff64a9a0cec19d21124a9c23b86a50969053e3d38d8d1bde38dc72d802d18a241a40a742c1809602e400588751a920a0c0ae851325ee085c0a5830d02fa43d41ea82c1071e0e541bb90890763187c1fd84308583012c0ae800b0172085c43a8d490506052c18690f507aa05f4187931b02464bdc28983f915ee1e8ca4486d90a020ddc3208451282e17d430f82c10ffe2224259808f096e05ac29292a7105a1acc1228fcb20d633dc114c2d9197d085e005804b1a9206e643a82ca82471b3c3d840f5885a4bfc217404b801621d4196804b01ea04dc05780b500460b2c1a4830b0666048c0dc82a102d64b5491941b9872619e43ae84770969048e1c985050b2a048c22885c109ae3c9a091c1230542085c7b38ee51df9048e26b91cf024622f4237415584f21c642a6412382960c2c15082171eb903d6025800b10ea0cb407a81230b1a050c28284f5028206e405e8149059603340bb81a9096e137486283b1096a2b9c2ce83ed0c9e08a418882a902aa012403a83d708b216fc25a86e111ea4dd45fe43d78e5a1492114c32d1fbe4ddc20641a982ee0cb40a184f510ea12bc25885df07220e94024808f077252840d441b990ea0504196814309ea163498d814b06160c3492b81a909ba43147ee948d096a11ac01985e3045106a6196814309ea163425784b10726178c1ed817705510506196858d04f61be40b0817708b64d32091c0f50096002c43a832d02021be409184dd059643141a4931b06160c34199925707aa0f5c28285950b7e11640dc83e108d622242e6816b220a06a490781408b9b088c115826b0df6481a0dcceed1db6035c75a83e501064dfc0dc45bf99c214be1768d2e83734fb47a08f9f03722c821ebc87502020b2c92b83d5065a49dc3e186cb044608ac314883f04d6020c0ce888886f31ae42434123801621d408082cb0096002c07a931b02960c3492b83d5072612cc257877d08ee220a07ac04b001621d4196944506f2050c27a812309ae03d41d283d7059603340bb8049110e023c25a83b9200610ec9f9869d0bd50f5e37c816102ee023c02443a5865a4a2c45d40f589ae13dc0a5834702fa0dc445e846f01ea095c7ee808f0b3e05ac1f64123865a0de40a184f50016012c43a84af09620f5c1658387087605dc790831104560e9434e812287af0cb40a184f5095e13dc0a5830b061a027c790839307b50de6005887502020b2c1bc84d7208e012c0058101288a0cb40a5830d02fa495c45e83db08de03d41c9912b27fa023a1bcc00b10ea0404165837886ff000489f43798096002c43a81010df25114196814b061a05f41bc837f07b622f41c984b3095e1df438480331fa60fb21bfc09f0412100c3ff417d86165022025c00b10ea) (ReplayFast.packedGroup 6 0x134404f42278a12141c60942238b961f8a10bcf332635082e1e083b51d41082626a8cfc837328048df41af88ae13aa0bdc4f524a105a619a833714bd05562fa832726d104a65428453150d03d622c845f0b8218dc7928d0281d719643fc40d7800a1e82059c3f908d2111a032c4d708d20e1c2e880650ff1021682a834b24c9012e75c80d71db90096165802480570cbc366876e804b03d4059802280170554025800b0ea600ac26e80250067144c2b4402580160094025930f0e2e4bcc069803309a221d40a040499536115c54a403380160094025930f0e2e4bcc06680d300660f6c0a0403380160094025802b261e1c5c97980d3276e424c24d870f0ea600cc09d850108864152019c4dd276e0cb42c690550a7a05ec1b6804907ca0214135934d04460ea437d93c9025100ae012800b25e6034c02584cd006603ac01584af08f21342015c00b06d21c5c19680eb095e13d423c802b028503ae1c38216815741740b4402b869600aa012c0250096002c075834b023200ae0dc810102810096005802509464c3a012c00b041213d410590b30e2e0e1c1cc85150056012c26681f9200a3e4411881af027e051443a8f43069606e476e8eef210e009404a80ab1001082e10484f702ba012c266800b09ba082c25582170cb23c7a10bc46f0d3a3e72105d30f00150826196805b028500ae015804b8bee002a015c04b0412085c005802b096e092c9db85150ea605143d480b510aa163410580430f0e223ca2f832d0e1e1c4c296883f038a07749a6402b8096517c97e822701220bb401542278412089c125d31b0281089e29288310f5e012c97e80410016082410b85150ea602f40698145044e028405a813709a203843d4847909de01d424a843721ae07142964227801608240258141041716340a2834b0a2a1d4c19690950e2e082c3328495037211dc021883f0729085e30e8849119d0826025800b069621d497e8041037202d40bb810110aa01220dcc811069105060a082d502a305446494155a616002a025c4cd009500ae231802a80674c3c1a587530a2602e40ae8033051a0fe4822414185aa0502035c2df17d1012e005834b009601ac16a87830e2e050617682e3187501ae025800b069621d40aa93b70f061c3c82a853d028205e428282ed033a06b419b8a1100d623c2019c875006506b616c8cc2833b0b645fa406b8d6617d4035415586960cb484a87172636226c08c80dda09e0902025c00b0696012c06e87830e2e0b540a8c2e91861037662585ff19f5012e005834b00961e0ca0f871720aa1904048852510621e5c06e82df192232540c28c8a828302bc05a837c81bb33ec66e818519e90246231845919b501ae19693c90455012e43a800b069602e4019cd4905060d22005c04b001600cc550819d00d30b8c540404b8066002c10b4033899a002c025803300d201ac19c850525da4c7441b879b01221904a2f833901ba19140a081eb264203541a38111022e402c12e87650a920a142a081ac82830ce45e48a5c81bb2f2453d409180d2012c282803300d6517c28a931325ee20fc19c832d0d76016c0a28151028501ae034800b006601ac16a8091151a0b94539406b80d2002c019887505b201ac98d83430596034c05a80dc80d70bb45464069801601a453a804b152a141c019806b28be2a6c22b84eb14c20b4c2a48a8280d7002c0348a7500962a542838519006614543a88a9d11b2132c94c884f03962a0c41686e12636046440b849508e2109a034c00b00962a5428385190066145426684c710563f24034945f26264bdc41e8a9b107e2a0c294833d14c21aec06a80cf0722045c1ea830080d31d4493b8a9d0d961b4c94c8a83068604640aa879c8067002c019806902820ce428c803300d6002c02581b9156e2aac41d88370f3606a20dcc1730283002c019851900963b6454a806b1526114c291882d1f96068a019c03300160504550819d907a019a0a0c141001600cc266883d0e46053e16c8a8e828300cc41e806b00960e940058a93152a0d842648f870016012c0358033074a2a54549845309923b64541814106ce1b84320814f0942051415a81010ac1053e43a92f7065a4c843c888b9117a0e4406682cb01a612d41ea80b527c101ae266800b00d64c6c0ce806b263600cc005804b1db214640a085210dc220b441b8fcb0f36053c0d18339234e06a65e48a7e83472a7c90e8a74829f135c0a7805b065a05440d18142829f1a14196814b096608240a7830d071e13440a1809f07a901ae01984d700d604642ad406b801601ac034803309ae012c76c81410dc20514997406b8066002c0258ed900d61b843868141033901ae019887509ae0cb40a481450966053c258806b09fa13440a18101037a0c5c14d874482833c54248833d150500ce019800b009605020a7c4f50961050676c931b099a06740a08a9d05b22a320a0d299150601445474033801613340a084dd029e012c0a084dd028a00cc035887509a20b2c00481010351053e31f806904963eb20a0c387006700cc005832d028206e2019c4dd029e00cc00581b98a0a133431f806904623eb408c907f096623cc54e414f80660cb40a0c141016a002c28284cd00b612cc43a82c5059905060a28875095e13d416081428067002c01980b500b6050409b8505029e10a425a414f80d2)) (q (ReplayFast.packedGroup 6 0x17c419d8a5b113a11fa097c00b067604bc28c82172636033406984df08061fbc40785050a45100e19b847f17920bb45c242178016029410b85070851085e28c8337080504be00585f10676126c23f852f0fda1fbc3d7880f0a4a085c097433b8be20cec5fe8c090a0e146429188310f5e002c5b38a61042f085c052433b8be21d44005833b0686046498d83a50a0a0104240883d0e1a4f642668525105a20c43e887af0996075432a83910b7616a4145819b15262e6c59193311991132e1c2840d09660c8426584eb1536333c278c0a90625132e0f28cf9101a2a82240c4cb0a2a02f43a884f119c22a5428c833f20824c243dd86410dc201fc24a8481199113c628a80bd0ea213c43a78519067e410498486410dc2125426680410a5a11ac21d92a28a5b11dc27d8471088e0e4424c81cd1c723dfc3568f9a89e308245d489ff1541137e198875126d60ea48c3923289971d4491992770ae218e42a385ed22450cee0528a83152a2a8419d923324ee141c28c84eb261217d4359852315361b9c415882d153a3f24405881706aa1cd454942178152085a1c2c385189d12ce67084eb19b512c664884eb192d12a628c87ea8947183c478447f866e307a232ca9f0fd6292a206cba309d62ea21c2c4eb18910a0e67a84eb19f909d619586d30ed1076e303867a83730c94438415789aa146423f40a580160a0c0ab80a504ea0e14054840d03b606e220fc4d3083e0c4a0dcc7710a0e161482088310c821ebc07180bd062606e42359418883f141c3d687af101620c4922440d80160a0c0ab80a504ea0e14054930b04120ec433185ef166201d403f8cd5070e11ac2ea804107d50e1605281570506337464584d526163384991852484eb2e945c58b9d09aa141c94c930b1751041e41692871061029614190b102ae002c1c2841f0e9e14640ed80a504e2141c0548585105620c47e487af06aa0c4c5fd8c8903ca51149198107188109c6645944505a6310a083c5f504e102960ed8519070a2d5c20693092082148c41588311f921ebc1aa80a501521fac1898cd2814b14645ab852310621ebc4168fcb0dda1624245898d17fa337c6648647064a0f2c3b0807f0abe1eec07387d3012a0304052877b04ea041a20fcc97076251141698c4e870b42c4245890117162e745b38ba90a0e0cec28c858526124104415882d1062162437686410c8e3f24405880906aa2e6c03f84d30f7602f40608361115e0f141bd8385089e20041f987b70aae10520abc00b02ae107c75b842507db0bb416c8b9487cf0fb41f3925b0a5e4d041768d5087cf0f9c232849b85da2f4220fd30b05050ad685882d9198d055e14190b11d6e002c15a90b1083e141c21685190b0a496c0ab882b105a3f24405881706aa116ea22923324ee2dec2fa86b30e6910b621283ee883f42c420f856d05b22e3220fc425176d0ad614190b100160ad4283841f08ca496c16c8b96883f42c475b841f084b227460f441fa1620f9600583ee856b002c15a83d985b232aa15ac4650ada2ed2141c00b056a0f9415a800b050609a45ab840d1eba0f641d881db261241043738c050c8a33d21ecd30f010a128c21542b5801607ec15a427184e20c8427841fb8ea209a47ae846f246649dc1988515070e023436786c7084a152c2a785ed1a2a05240fd8316856b002c14185f704d22d5c2068f5d07620d9c23781db261219041c384d70dc243ec259814504ad0a0e005826905060ad41ec83e58ea209a47ae846f246649dc1c385710c72153c42480cd01a605140a483d5074a3e5a1ecc63b07da3dc422d841f0a5e21ec1f242b58be2002c134863b1eba3dc42378085261e41543c38399070e051425484351e7a3d4c15a9087027e20040cc8ed71fea0f640388f4c8507002c2fb8eb704d2383c7ae846f070e135c3e7842d246649dc1988515011a1b3c366854b084a438412b85010bda0524141442d8c763dc4216850708b7116c11c934124b6353a22dc50708b64964923831f179619145b9445b979a180c5e9442d885a307c3f48fcb0ada10be695807b1a6110b65d88bb7176a15445b4442985da2ad2213cb6701522ff220fc2ed1a4d10365c58c951916497c5f4440389c60c741768a5687ff0cdc8178c1f07cd0fbe16c8b9887db142428383e487cf0bb45e743e585da34b21e0d2f70da2054a0fac40303e90ec667f8c091752497c67043a987aa16321d2c515066200dc85e82cb0b1a34541ff84de807f061c021803f0b1900de01b881a838b4bd40e2439f964a2cbc92f8af0872b0b6452442b98a320ae43bc438f99a617fc620437d83b2468c0ef436da15a49620cfc1eb033d0dae9588aa8825f135456a403b807604ba146c16b267604bc0ec8063001e02bc146412f807204bc7ea43698c8a4bb2180c145226106be51e8a331476290c28381ae85cb1a7423784dd1f390b56268813724b90b3638485a8838b07142ec42c195a2115c55c428189ba10aa0d0c3ed1dd1067e0cf83170502068434842b58ea614020bfc07d07ad04460a58111084210040bf41fb828a0a0c0fd429b8a4a4a3c0704097848609fc04b41fb83f612d204fc1ed013d044e08988da807b1d2c1f3803d07dd0a163a482850e9500f601e91ca851b05ac9e48fe282433bec0908f10850b15e43ff428389fa4d7418b424b89fe51fc01842318046) (q (ReplayFast.packedGroup 6 0x55c52b454ba11e006a29ed15b193d04f628c8339027914b65d48ba502ae2e2a285c31f1f29137e416883110161ebc3cb84de89e3098c32b918489d3181c26fc41b01c619ec1f980bd0c82095a262d331165d12fe98c8a9e89670d0484144a9998e1fac5cc449ba45e1632046c51524660234240444d8fd62e8c4568b78887b0c745e9442b990648c45c2438385ce1b7a189c457104d074e28c81d30ee50c06269843d06250b3e7758fbd26f1093e231838300f50906322849a83b7141c1204113985648c45b8403d88d600f207acad72462296a043cc2f24622dd202fc5a126cd013e08c8113069101260a2877c8037133402781db00be006c254851900920b3c005844c8037006c0278451007a135c00582690855006e02481db00be006c027808709520c0407a8ef11e4a2ada043c04f03b6012402f82cf08a20e1c25981190a0a16fc12788f50c82021a259c1db058201221acc31d063e2ed2180c4d32121017e2fb804903b6414c160401b80be013c228801b24ee075436386cd0e120e4432a83590602111a254c5c122d908c60de823088cb0cb4321437f864e226a0a6c4630299007e2ba801e83b710140ed429d853a0dfa230c4b90da905d625f817488b7002c03743ab83d6165a1a9c3410f8d0c6626190dc862b0b141d5422184420c6215ec3151d79017e02783530d39006e00d81db009e017c681845f1569017e027804903b6006c02f930b059e135400582bd0a321136226845f0f96293a226c7cb17550af62e08ab880bf013c34e801b86a60cc428a805f00160e1c3a8927724664a544248621039a0af48fa86a7080212d40fb814700350d4e1c3804f08a2002c93b923322721182160c2ed05b2329a0edc2c1089a013c22c84530092116c1a9800b1556298c0ed8a4c86a71164229845106a60b8c53b445b85821a7402742c1889a013c02484d708a200f42fb845708b211440058a6b14aa128c160847f0a321fda226c04f08b2012422682ed1de11136226930b0a0e013c22c804908a2002c251846514da2b5452b8519063a11fc20e845b0fcd128e19b833914e11196176804880bf013c228805e889b013c22b8459009211340058acf14d6076c52a444d8a0e013c22b8459009217c400582c1159a295419c85190899116e25b8572876314241d8444d863a04f21d8c31f02790b3e19b83391829012602780490d3e2a54027804908a63b22024c049009e114401e809108ca116c54a40498092013c226800b059e14641d88459153e292c54e83250c1e1db201ec4d7070e174401e445b88b24c2c22d405fa466185431085150b3249dc020805e86a74bdc9868ed10c42073427b835729350126024804f094612a454a83530d3d12a622684a319c201243a8804f08a233740058a950d3e145419892772466188430a84a902924de400d804100be1b6a254d31b2832322c26286830f65128e024804f08a611642518a9306a70e1c26b83528947013c228844d08a611642838a61153a2a84549833f09aa4a641c3849b03962a0c32086e10232452a24dc4d525d9120619581590ed51196027809108b62ff46708cdb0a321ac4294445b88ae2a6a226d30b0093013c04880488853180c30b41b9801606e21b1c36506c620921d2cbf70ade2f92113c0bd089a400c4238f5a83b70cdc25141b988ca2a520b1ccf703b62e9a052cc9524622e2a027c04f091606e40058163044e0d5405283a5055a10a422d83390a32491c5a082ed0a46208c0c8445b982a4d045ba4429948a29942548a70814b414c0b181b9014a17dc0df4355844e304c5378b730472496c614930b185d058e0dc816303720cdc005804f0852116c05283e7107a14141b6835488b72b5c76c86ab24b110a682981b9009e02942fb82ed15a50d5664384cd0a1506e60278b5703722ff4603800b14c22d9c21382418fd648c430784e91d1906e60278b570372002c12082cf0a320cfc2758523067620ac41688311f923f2c3d78355080610a43f5934b152a1b04052883d188510a6027800b16ae090416785190a4620c43d7833f037213ac19d882b1f920d542018a4b014a17fc41e8b788807337c54f8ba709e2334a120c5f70371085e67f84eb19ed06e60278b57001606e410b82cf0a320cfc98484eb0a461b844168fcb067609041d8ccdf19ba22c45ce4241a63602f4005824119f62a742b28ba484834c6c05e82410fd62a7c05483ce84834c6c06980cd02320d0c0058ba724c21ae45bc906b10ea0ee412085f504ce4ad498f433b96ae10342598a9b24be33da167c3b11541085e0528a831542055c54e41b98016013c82980a520aa4c2c54a8a9f149619040dc8a9a809f013c19d821700160b3c19c8519074a20f42828523106e1e6c5e4925b16c50e9605282d914bd0b3e2f8804f001629c460a8b75014a02a498d80bd079d085e02785f1067604bc19c8519037e029498d80cd01a6137c2828523106e1e6c5e481fb85da2f8a0dfc2ed14d904be1768c2c809f1d44005812f0e4e07ec1a18119263620f438683a50a2a010424a84fb042e075491985350caa0e442dd803f088e1a3c7898e9d1e9a3d4c7b68f29009e06fc8674217a7b209a42378f0f024a3a5a0fdc12f00160cec19b80a5042e14640fd85050a4620ac41688371f92202c40b879b06aa11fc5248a4f059e116a10bc0a50016) (ReplayFast.packedGroup 6 0x20ac7e491eb08b2141c1419277246618bc1c1815103d61d4419683430f1a448a1c1c4e9023d0a0e045801b00de074c2c2882b1f9247ac4168fcb08b2141c94b8283085a1fcc904864105e20e0c6488f9519290e0e00d929707063fac5958f95165d10b667a8c4b260633ea141c11f231a10b45eb411f85063012045c1d30b0a20c43d7882b1f92116400d806f0986141c045827b09be123c3a8927708ca1acc08f918d05de2bc208fcb2d00fa0c6408f80e6891f141c03784c304f6123c26fc27107be3c52247c58510563f2413d845900de130c26d8e5108ca123c8c69387180d123e22c8f9d165a01f4a258eb88117006c03781d30b0a20ac7e491eb091e49dc0a886b30c52006c196806f0686137c0f5826101161e3442d816f0af5137e2c2882d102e20ac7e484df09d346341748bd689bf141c3ee8c4a891f074c2c2882b1f9250e400d806f091e12ae625918d17ad123e00d806f085a05d467d442da31a0f2460341d38a0e006c03784c3153a1b942168a9b08ae074c320864514c24dbca3e442d953a1b942618a9d039609ec1748a74883f0d0c13c9409064e502c10c879d021e04540829031036201f409980f924320a842aa817711ba4daa20acd4101110fbe5b0882715d90fb696c82e705ad0f9e378882087cb08742948a5e819b03341e843e3a7620c621ecc4eb14dd0ec65b7923118510e561908fbf24110d66367940910ba08641e8879c84e341843728c92802b20ac4168fc91f961de400a876081c310248c1401b803609c48fd80e082af2a1c5c68ca9029a0872070c0e102ae09c42a58359288a0ad21acc0e10016055c1ac854b072a1414266841d0a320f621cac339066a32aa1b5c45d0a490d9e17582e316090ad617182b4858307c414e427181c2055c2a582c084af0c7418d8b7c82ff2ecc1d88bb482af038400d825702ae423c138415781c2002c5ce8a950036095c66f815719b623ec8fd851919c1055e0708a950036055c8ad869e82af038400d8257211e322c32d8ce10a322d5c66f800b173a2a542918367105a19047e5934b0d6622a4266887502ae02f406580d1058a0f540bf94231649055e16e81571649095e0708cdd09aa006c54a8257012214944158fc90a96322c8f4900519c1095e070801b211e0dac2f88ce10a0a095a1b5c0e10036423c5ab825724ce338215ac2d91869095e66e848f1915064625584a10e81055e131856881c3006c80280e0825330f42148c3881c3006c070815708ae1164094908f05b22a2a094c0e10036055c22c908f06d600f416c812882af038400d81570322423c1f2825704720b646604257a11e019a0c8c0e10a0e146419c8523106e1e6c60f854b01c2141c005801b07da0b6400585190a4620dc3cd8257091608bc9238b41105a3f2c39381910a2a16d47688b7683230ce428c819084af002c1ca415781c2002c00d815704ae0ad42a583e3015248cc21685f5066a107c29e43e381c2152c00583ef056b095c0ab80e10016141c2c288370f3616d492d854b056a51141c3c2d916ed0ad62a5850701c2496c00583ec84af055c070800b0036423c12b838726820ad41f3438784ae006c00580e1211e0fba12bc0e10a0e496c0ab80e10b0a20b47e585071682491c19c85190036002c847822f09160fb4393819185b206445cb415781c2002c283801b02ae152c03385190a4620dc3cd85b504ae0c7409e82d9151a511453942578a9a511452341b9863a0c6c52341578016423c03385070a32148c4168fcb072a48c40a740e181c2055c22b84591535055e070801b02ae06e420a80a904ae33e430383e919f2141c26f4257803603840ab81b9082a02a42838585105a20c440587af0f2e4cc41c384e90a0e006c595845319220d9c32080d504ae0fcc1f14453823216f21c3c00b003649dc91985710c721334172838701aa153a20ac1b90a0e2a8454d85190c0e148c416880b211e15845418367067a190498486e101aa095c1f984fb082a0d8436b8a928373002c2838a4b17521614416880b211e2e2c1b386412642035408b825707e610040dc80a107c70f8c20d41b98752156a0abc0e1001618ec0ab81b909e202a40ed8cf70c0e114a278c0e102ae002c31d8ba3174e180c229cfa108de133426b8fa882af141c00d8453037202a40ed8cff19f6055c8478c9483732a8428c81b888a7002c283908f0a590386070845308b20dac01e8a9286d71164283801b211e456c1b540e18036152c27880e103aa48cca2286570bea1594459850710161624054841b07e6164e06a8391089d162654182d314e915960058b8b0ab70b4c5bc40e18ab6159428385190a461fac0dc8831192a02a43d7836724f2190459785d304c603842b5c2d31899038643a8569017a0b140708171286d156e0058ba717162ea4005850706ce19042ff8b7905ba2b7c131856a89e3152c2788c9705be33f2278c5070016152c00d855b0a5a146429188310f5e158499881410b12055c58980d504c6145427885690ca212022c4c01b0a96141c005852d0ac2146429188310f5e4cc40a08c93165a0d9c13186410ad703542b4c34704b24a7c1888c250841158654e81571505156e005855b0ac2159667f8aa10152076a2b0c00b0a0e146429187eb105a3f2c052815719f5156e5d485070a32148c4168fcb014a055c5d2454d9492))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc4054882b1f92130c283918d165a17bc1808075287a334205fcb67231a2e92051c0270652006c037808b0b0a20ac7e491eb105a3f2c00a9297014a0d0c13c80bf0146057e37b87fd06ba217415282a30582003a051c4590a0e130c2c2882b1f9247ac4168fcb014a09e441787b910621ebc40b881f01e20cfc9ba92ed0dc21bac37786410c8e462c082810f0146209c998839f080630942ac846b059645fa051c64104f224045d380a30ab22b7c1bd8151984a0ee4165846c817f009c0458459003601bc2618015252e16144158fc923d620b47e580a504f20ca441887af01c2136c8c68e5101e24dac0f880bf0152209c9988edd165e309405d40bfa70e2e9a013c01b00de022c2c2882b1f9247ac41887af105a205c4058459002a4a5c28380bf004e075493b92330b761acc2fa87dd0e6a30c45bc8c410e164cc4580819b0caa43b2013c58510563f248f588310f5e20b47e58459098602940768027023e054441384c482a316144158fc923d620b47e580a5023e0b9c56f411f84c6064c46f800d1d02193479d4027804e03c622c8427180e076c5b3402789860b9c2c2882d10621ebc3e884590e9e141c19f93750dd61bbc07880a9104e0e7c19081e5136a100c2e98207060211ac0138e3b05124f12078c175174d02fe00d806f011616144158fc923d620c43d78459002a4a5c05f80f118622de499882ff160103c62c2882b1f9247ac41887af08b20ba46498ba526620bfc59640bf8b0a20ac7e484ab05d2161441887af105a1f4422c874f0986141c5d289ad180a02a49988321067e4dd40f28b2d25da081c10080e725220c0437586ef0c8e18340af8077017e3344013853308d6175471d878f04e64f12076cb79104e3132070cba5104e33ea045c015003601bc94b808a814f0dec2ac408b8a0e130c290882b105a207c7e584bf0116511454e86e5097a49fc0e5408b8a0e130c290882d1f9612fc40b8a7500af49dc015c6b30fb90056283801b00de130c94b832d00ae005404584590b0a20ac7e491eb0056029c64884b117d207ac1a380d526423f7c067864106b641041788f9504de3252067c1eb04ba402c0f3806d09fe22da053c32d04f23c84a04834328160864818879d00da043c26881bd26d61d9400086348057006c03792970986141c02b8015011616144158fc923d620b47e584590056324461884b126062fa464a81eb068e035499080cf0eca2324078802323a601b4467825d012f17d432e402b803601bc94b84c300ae005404580970056152402b801b252e005403784c30116025c01593270b0a20b47e580a716562c049818b2e814f07ac00d801500de130c04583430b0a20bc3dc8459065a01f406a9321020a0454087813309a203e417381431892313427c8603057e46a4122402b868616144168fcb102e0cb4261850718062f5c9818c070a2a00ac23982e701fa1f742428af10d660d844678bfb0c3a175c10c80e10b1a047c01b816d014e0774107819b01d903868c388cb0441025e1a18585105a205c22c81f90e9e130c283833f0a060e149ba92ed134a1b8437586ef0c8e11cc0ba82e701fa1f742428cf716561acc361836106ca233c3c58ccf0f7a210c2eb8165031a025c09b811f02da3b346e980e0823f3d649168102814f00dc0b681e0812f16349778ef88117141c54d84570a3a20ac4168fc91f9647ac2948a8314c20ac42a481a2802b141c00d806f0986517c04584590b0a20ac4168831105e3f2440b87af0f7247ac00a809712be325413d8be905724dd432086470c921bac0518b130ba609949f9933b0076018c20a40a388e61164261850700fa039c1eb80a3014e030408f80fb0f1e0d8c29986bf0905047e2398485026604241b14097802a0cb413c8f2128120d0ca0582192316045408781bd26d613fc0a28230802b006c037808b0b0a20ac7e491eb28be130c04b8c95186250e42c2882d1f96141c191875f0d6e046c30485fb12be20c440487af10563f2422c872717d20f7c15c82e70c922c4c3c585d304ca210c00a839d08d6322403f88a70789025e1968343012e07ac13080810f1a1894121821b28d9025e00d806f0116517c1f8801b0a0e01bc0458585105e1ee4415834310621ebc40f8459065a130c19f937525da1b84320811f02a22c04132819f028a034c16482c711aa066c1888096833f09941a1832d0296041408a810f0ab213441bd948d0526050c01c819882a31904261807d01ce0f5c05080bd029604142ac813306f603e4a47411f803601bc04584c30a0e0cfc97686470c824dd437786eb0b0a0d0c416881708b2517c3378727065a07e40ba89b508e60b9c07e87dd090a2cbc36183610ba609943c5838f0f7a210c23583ed0b5e1a5c45f8f2d1dfe05b4109901d0205022ea2f850709862a7c0ba8a7504f6298419f8f150dc21bc4541827906861e747908115021e0f441658374810309840f58343065a23440e080af033e0c5c12980d10609015e19681f9003601bc26181d308b21614415882d1f923f2c0458151050e047c28a9277246602043659477107e136c1728f871e5e15fc1cc82d70f7a0e248338f910702042c02b8f19028a3bba08fc06f23d6141c261811f070632441388c9503a23c521c1cfdb0507136c728411fa52e047c8c69209180e0bc444c41518116006c03781d30b0a) (ReplayFast.packedGroup 6 0x20b441887af102e20ac40f850708b2491c32084c30a321d3c12a82f708e6460c05280bf0bde041c09280a6817f0284204849a804f16d428392470c8204a40138c7f09d602fa078cfeb161d020600280150b0a20dc3cd85b5105a202c00d806f0a0e11645a086e524b602043a8945f170a075493b85152466150435985f5063203e42c680a12496106c23d808b87e61402040c005002a141c22c836d000a005400d806f01020bdc18f808a817f2f947f585e88117161441b879b0b6a141c22c8b410de230f441688171056207c9238641098614643a782eb161e11cc8c1819f017a4a441eb840901150296205840701ce022e095848481030014283801b00de130c7ba40778bea020200ac0050672141c00d801505c60a54261849125da1bc43208a7300ee517c53d845709d60bac52e8feb146901de98e88370f360ce460f8a46806b141c7ba402b8672141c63e8c3b08ae13ac60f82eb17c62e147f58b0c804f141c98e88370f3616d44168fcb09221b84214831f0ebe31f435982eb0e8a1d0c58585d709b10056002850700360a54261931d106e1e6c19c872303510016283801b00de4a5c2618015154226f422c851f105a20c43e8880b0f5e1e5c0158cf9014a02fc143808b175202a499886070836106433f8245040a039c7fe84ed07ea0fdc2c0803502ce01dc3de878b000a03ec13b80268117145419582870eb233e4283806f09864a5c55084590a3e20bc3dc88310f2e20b440b882b103e03c439386cf262617d40458c97021a0b74598816b254e4f241538fdf01f220fc2399311090e12142bf86a10ac60d84362886122c219fa078c75119fa0bbc59882df08ca325a05fc015189e2a84283801b00de130c94b84590a3e20b401580a5102e015a052ccf90a0e130c55084590a3e20bc3dc882d1f9620ac40f8cff104e4c0c3018ba9189e1d6c359938719fa022c64b810d05ba2cc40b582a701f204cca33807f0dc2028e66a85d70e85022e13c841f240e2cc2015c0151542141c00d806f09864a5c22c802b0116028ca228ba901520c0466a846b09b63e72051c0151542141c00d806f09864a5c22c851f105a022c40b8057189d00ae04587510a0e006c03784c3252e005455084590a3e20b440b832f0c5200aca218cfd08e6233c35982df090e325c07c82790b1a4dac10882a0805718a428384c3252e116428f882d102e00ac627408b8a0e006c03784c3252e005455084590a3e20bc3dc882d1f9633fc4138ba90116028c05f80a5192d02fe08682dd1662174c132933b051a01d435981330eb603e40aa40a5865a09e41a1841f28165024598846527e61d5440c40a380de2a8422c8cff270e33f2045ccff02ea313a013c1090f11005600d806f09864a5c2838015004e028c143808b0ea20cac05284590b0a20ac41688311f92207c3e8880b0f5e1e5c8f580bf0e4e1b3c46785f501e2057c6488b8b0cfe02a4998841b0832081499084ed204621420afc6cf119e0cac3a880e081e3076c070d36b0bda404c9e440bf86561d4403784db011a48cc2a3853f0bda1c6c9b582711f5d0296195801b252e01bc2838a4b1536115c30392010a3a298441583471f9247ac54182790dee0232045c0a3004e0054283801b00de130c94b808b08b21614415882d1f923f2c8f580a504f20d0c05f832901c2057c07840e18a060cea05fc58510563f248f5882d1f9602942618459003603848c680f105060592051c027002a006c03784c3252e028c05f8751038211642c2882b105a20c47e487d10f5e47ac19881cb01524cc40e881d3192230c458983470c0e0c8412282070c82078c990831726e643220e9c01b00de070422c858510621ebc99880a90a2a1e5c416881710161f44415881f0ea2130c283834103a6064c0f38c4926420414087802b0bea106c1f984ed0a02125c37081e9a6ae11ea0f3c0a90c0e19fc102920301cd00ae01588ce83a702a422c826d16022cac1908607101a091494881e32029074622c93310152141c073830100ea074c0e841db89622fa20e9c2690a0e074c6018bfb0c0e175c99f820483a70e1426581e50642175c99f820083a32bc42818b2a839716144158fc923d6207c22c850709862e8c5c58b79081a0d0c5b380d5264204141738adf02da03b60c987f126ae03b41ad85f50d9a233a0e0c5070986292c54d8a7508ae181c90082d30a3a2984541882b103e0b9c51c80d526420414076816d8dc2519a076c65d0fe102fe28384c3011611642c2844d01da085c416883119ee2e9c169832101e21f443d78607266232544068347048a2cbc0f180d50c82064c12e40a3804e005400d806f252e028c93b91d92465028e261808b08b2161422680ed01c220ac4168cf7174e3f243e880a90c0e0e52045ca4b15360c4c54f4027802a006c94b806f0a0e022c22c8585105620c47e487af23d6009c0518751288a02fc1a3816504e214b43b993310c822c4c13193a101aa4c8494f81e907510596194858510621ebc415881f08b24dac0f8816d2662068c0b28b2c834709e461283d1212d05b65d281658dca49fc25e40bf802a022c01380a3288a161441887af105a205c415881f1f92116400d806f09864a5c28384df068609e402084db017e02a49988165180a2bc437284bd08e63094082829f069248e4359830882cb11642c288310f5e)) (q (ReplayFast.packedGroup 6 0x4bca00cd20702b21c5400ac19b2061001600d8005002a009c22c806f0a2e00ec00c868b05da0b6466294450951006601d8005004e006c037845905d6130c28b801501020d04043827906521bdc17687fd0116068c1a98c250032032c0f883a30966154c000835d0545022e1f7944516bd02260f884b2810f020401d8005004e0bac00a82ed05c632145c48b11023e08e464040818076001400d802700de116498b88370f3620b47e5801500ce0bb4040944517a211fc0974081810e40bc23f8bd280cf01c41718be680770014013801b00de145c00a803b00ce1a2c13d804d05da0b646629445198d019e196806f08b24c5c41b879b05d6130c28b85070d160bb416c8cc516422fe40b58255205e0be417b8cc70ea21454367830927924a9c7ef847308f6022c8c1403b800a006c03782eb0986005401d806700ef0ac41c14067a64e0b8c588403b865a0014013801b00de116498b88370f360bac41688170a0e005401d8067205e0bb4034c02b16be007c5b0406780562bf201dc0050036009c0378459262e20dc3cd88310f2e20b440b882b103e130c28b8507002a0b8c4ab8be704aa40bc17c82f305ee321ca2f8c810bf211cc8c183f7017e0f3c2f780c1024a04ac761855928ce03a4242858f0d420d8a013c015000a019c00a80050a0e006c0138069065201dc14a8517098614844168fcb01ea1d449b581f1034600ea03bc0270a0e0a5428b84c30a4220dc3cd8a5b08fe29c2034c005002a01a2038c33708fe2f245c440278a0e0cb414a8517098614844168817004e00ac01dc2eb148500ae13c816b054228149034027852a141c28b84c30a4220b47e58027068207ac540831b00562b5c3b2827f05d6290c0b082c5075500ae981876100ee2b42013c2950a0e145c2618521106e1e6c54084a31791007e13c83430eca07b4193940b06b10056002850700360054013845900de2d0492d86e50de2007c0158b950076116400d806f0672413201dd445172d00ae00d8005002a009c00f858505d620b47e588171056207c037850708b22d0437286e124b600ac01d944501022dc201dc2790652141c5a086e50dc2130c0528343231640c4087811502a2141c5a086e12316043c082834304f20ca492386410dde1bac28c88fd15b22dcc08385d307720c7c7ca8bc30ec211cc2ac87c90d661afc2fa85fb09b2486415187d30f1607d41cc80f9053a1fec402884326f245d4242807121e20634762402b8b0a20dc3cd82eb1056207c2838459248e19045a086e50dc2496c817802b0ea2511413c832915d2462c9b58c25020a043c1e8809d059603ea015c27915d6462c6128105021e0f441658559080248ea00fc58505d6141c22c92470c8201bc5a086f10dca130c19c85190e9e007c015803b0ea21454044945f0d9e08740dd82f7014e033e1a380d5019e4c82053caef240e11cc78683f32305022641c8b1d068e058480593ef058900ee28c803b011201345fb80a7163d02264168fcb04f62bbc5fb82650ba62f0c359828c8077330c41c827b009900ae2c288370f3620ac3ed850708b2491c320806f16821bc4372833904aa140c81782f5043a517c1178b1f198605ac13293f30ba607840c4806300760224119846b044d007e19482eb00de141c22c8b410dca09e401581290ea214540aa88e10d9e4c4c79082a30686007a0aacfdb08ca2be2094c06f0a0e11642c288370f360bac015827916821b9437081290562502413c8f2106520d0c8c5940b2062043c08a81bd0f1a469c0a9819b15f504a603784c306720e0c8268c2a8057161441b879b10561f6c283845916821b8419c825505ea09e479083290686462c818810f022a06240de823326d602f427f8230804f005400283390a0e009c01584c309224c7437888370f3604a460f8a488253141c261931d106e1e6c19c8c1f0a0e130c98e882b103e0ce4976864109221b848c58105021e15641bd812882a30d4c37b835d0546486442e88dd053904a613c82eb02a228c2070c6cf01c24c4a083cb6f08522dca052c2eb022602061a98ae88057006c14a4027802a001419c85070036009c01582950986124498e92ed0dca1bc441586411f92020417583e5014e28da040d443151900ae0138751002a001400d829500563f6c23282eb035d00ae28384c309221b943a8944308ca0bac51f40278a320014283801b0056009c03784c309221bc4547850b1515013618f8f9509cd009e002802b002a141c00d806f09861244372802715a62b3c158845707b100d6333918a80570054002850700360a542618491263a1bc441b879b0056469c547402b852a141c26184910dca00ac013827b14dd009e2618026805709e4283931d106e1e6c175902f15a62904232940927e61d5420b4027a63a013441b4015800a141c00d801508b216140378b4124b6491c41b84c30dc21b9437886410f3616d4040802b004e00d45c18b77068642b427582eb16c62b6c06a80ec804f020400280150b0a20dc3cd85b5105a3f2c2838459248e190400d806f16821bc437284c3004e029461c84eb05d62f5457f80a781aa0d1c80540a58a0e130c22c92470c82161441b879b0b6a029405382f7105a205c415881f0a321d3c239918307e602fc2f79291024a02f407dd23b0ab1029e19c851903760bac5f08feb161502962c288370f36) (q (ReplayFast.packedGroup 6 0x15245be40dd85c6318a046c505000a310c66d84c30a3202144158fc9103e14a45fe8a9501224c84046810502d902361a180d501da0b9c592400780ee001402883310a2a1d4491992770686037413c936b0bda02342408885000e085415e858d03660694a3840dd81ba03a617682e318c9037666e82e9188501de282800500a2006c001808510563f248f58077043a32a443d8c8a80ef001404288370f3620ac7e484c301ba14a403b8cdf1826124417585b50dc22d1c1a98c6680ef0014042882b1f92130c4168fcb01ba14a400d807b10f62e745fe8077000a22a206ec51919b612b469440518a0a014203ad1eb021a0f9a028c00500ea014467082e318d2029ea22852e80eb0144198800500ea029ca22808b09860214248882d106e1b8437286f1102e1e6c65382eb168a0d4c0158c11017f11fc5d940a780ea0ce428c800528be095c394808a80eb1464002801b00ea5114037808510563f2440f8cdd0dca463425e927f17f901d600d806f010a20b440b801b000a01bc93b86b30fba310a028c005003601d40288d1d1a62021441688371f961e6c5e182d90d6632ac1a193071a5e029c19482790012486442e82a3176e0a7423f88931829029e00283ac80a301d4002801b00a2029c194806f09860214248882d106e1bc440b879b0e4632a41758b47023e00ac5da847f1825029e19c866f000a022c261808509224bb441688370dd61bbc3788fcb0f3616d46338949186a2f0c30b855f0bce0d9c3c5811f10962f6c23f86128117006c037405180a2130c24886e50e4634b2028cd1b00a2346203ac00519c201d419480050036022c03784c3010a20ac416882f1f92205c7e587b923d6263466f8c8b04f20d0c54a80a7173a0c949a5811b0d66157c35a85fd24320a8c07c829d10ba02fc4498bfc817f130c2398085105a205c242882f0f7220ac40f93750dc21bbc3ce87d3020a20142ac91b90265029e20f802b1649022e03a8005003601bc042882b105a3f247e58cdf19ba52f48c68b9d04f62ff203ac005003601bc042882d1f9622a201ad443006901662618722809b1ae4098403586561b3c98682790c421854a6582190fa90026193834304f2486442e82a32816502414e821900690016283801b011600148028005001201d4026801b261617c40378507010a20b47e5882b0fb6130c28b82d905c6029c05f845706aa0cdc44b82f500b2030623f8b9680b31c1c3bf8641048a016465d840e817f0ec423f8bca814f10a481783b0809b141c00d804d01171fbc407808500dd013600d8005001201d498585f10a0e4edc0378517098614844168fcb009a022c05380b585b22fda053d3b7261601bc04587870be2130c28b85070a4220b47e5804d05c620c43cb882b0fb60cb417582d9043a30f458f845702d6169c78e867d017a16ac979948303b9022e2f893b70986145c2838521105a3f2c02682e310621e5c41587db0e4e0ab4383809d0efe19045f28c7f14fe0bac2398457112e3c74122867d05f20bdc060808b2306102c180404da76e141c0268429205e02741718be0814b0f4437c409d8ea61c1c232856f081e017c3bf40858a2e1c8203ac0050be2141c00d8009000a01bc26185170a4220dc3cd882d1f9601d480282ed07fe044a03ac009000a141c00d806f0986145c29088370f364edc176875300ea02740ce4075866e0bac0428bc900e90276175815505c62f8a045c33709c60bd433d82350aae063a040c4c30a2e148441b879b01020bb4042d02f0359020619b8bc905d60bb403ac07506fe40bc6414075a05e2d7200cc32f04f2502c00c405391ee009c9e4403b866e2f22004c0050a0e006c01d8459001201bc28b84c30a3e20b44188fcb0f2e17c4985845900a648c42d3816280a72e9c5d185a70309002600285f100a5001e0048007016a0ea2029c5070076116c26184590a2e147c41787b910621e5c3d7882b103e0014040872726164edc04e8787010a014c64a8cf7021a0b74597816b0116190433e867b0b5617d40ee807501ce04cc05080f92865022e0b6877e80a7001401d808108b6145c261850708b2147c415881f2616027482a864100a60874086816d261d014e22c8052810b4edc22d80850dc21dfc320808a810b02142b58c94810b141c26184590a2e147c415881f014a021461840a58a2e22b4440409da76e116c98587270ea61c1c3bf86410116103c23288aa8117141c26184590a2e147c41887970f5e20b440b882b103e022c4da8c0719ee31342fc84730fba03f4361848505ce19f433d8413079e072406090cf0925022e0c2817518910206283803b08b6130c22c85170a3e001400d8080810b0434a334081a61e1b84415881f0986136c7ce8085020a4c42029c603048900ee01d800500360a5426185f10a0e0a5428b8521105a3f2c25f403b800a141c00d803b010201bc541851709861484415882d105e20dc40b8fcb0f724c2c54d85f1153e180c420875b05e60bdc35980530a620b7451c40538e9a207c08684c30a2e228428380f9026611cc2ac93110d6a121427980e900a61bcc1fa83f706c5021e08686e928cd02062c4803b800a006c14a84c3007617c454f403b868a516c54d84570c064e1c1228a9d0c824e2a00cc279068a0062013c16b0ea60c9c9b581ed068a09e4a05817902ee0aac1e8877f01ba) (ReplayFast.packedGroup 6 0x2eb200fc05900be0d0c034809b159e29ec535875126da09e419586cf003e01444718a550bea0c7423f92c910b1026e00c85b726da128c00c834314fe2b5c41e8003098614140428473105601ce23483f9025501a602c805f00e60064034936d01362f8464083370a32030426192fd0f962e0a060d36d1902146422d82b71705026e288936d0ea20d0c13c832b0d9e048c7fc936b10ba0a8c58c82690c5a186c8c381f7273a026c10c82c72062217c2b381c703361d1c73a901f089d01a600c805900be01cc3938c7f185220f419b80030a2e130c1948d490a0a131c20e882d063a205c5e582eb0182014c03440c184f20d0c78a86e1058e40c4087806d004901ce00c85b700324db40398be5190e0cdc28c84690182118441588371f921e6c3bc82eb04aa190458790ad0ba609948c740c1803201bc060931b09a601fc22f80bd07ad01ce00c883d0006130c039846110560d0c9b68c2f067211a41fc8473025501ce9b68461105620dc7e487db0f360bac12a847f05ea04bc5e9807316c104be19b851706861de495d86410dc240c40c48233017a4a0a096c505005504ae28b8fc9103e1de495d86410dc2111c429879c80bf016402f812b159e04a453d412b81ea053a02fc05900be04ac16c8c38825708a4094c0cf0031049e3a98107806601ba02fc05f0032041c2db8be4820f006406780b481eb16dc00c40ed88d20b2c07d92830db2188c2a2405f8032017c07688370f360b6423f8c3d25fa2dda076c01900be040423080c180de16dc0328c5a80bf033c02f8461106e1e6c16c82eb08fe2c7c5cb807382d601ca02fc0cf00de116c2fb805f106e1e6c16c80c080bf0404067883500bd033e2888ed080bf0194689405981ea14243ac801900b203b45f0883d020e000c383856f081e0214261805f021e01b441688171f96033c5e183290a260ee41a785f50d66049c90c40ed866e14243ac902f0fce1fbc3ed880f010a20d4001845b107a4c6c5c18c81017a42a4320909c80b303d43ac936d01da04a45388a5d107a0164001412981da03d49b6810717ce016419c8519063e14243ac800308b62d8c92d834d083a114422f87e7096e15cc5ec4107803214243ac8279107a000c04284c3105a205c7e580cf17860bac2fa86b3020e0ce457e8bf1065235242898309001e48641a7812787fa11cc07c811fa7c610c2083c5170dc503b607a833726da00642848759205e23c43f785f5101e021441a8003107a144c07640f589ce4c2c75b80f5063e142439780190eb2041c0014113908a11fa083c8f10bea352443a846901f50406269858a81f7144c1fc82cb25f211241c9834e81eb14243ac82d917aa30e481780190fde203c04280032616019461f8c3309a61c8a076ca8100ca4be462e80a109a601fc22f85ee81c30384074c0e90416022a074c3af07760ef475240e19d463ac206ec6af025a3bcc0938e76817f02f41e892f2817702340a940918c82024201fc3310a2a48f401f40a583c632ec8a4405f868a40c43ce805f0f0102662398378812302f484e408d8682064c10c935680ef143c03b408b9f023e641db8eb280ef0cdc39b401980a217c4040801900a2001400d8003011601dc16c8cde80ef014400d8003000a0064040808b0a1202144168fcb05b202349858076811b001402880190102006c00184c301160b6454a82dd164a0b7c66e832902d60234048809925e60044464944d0046520403681dd0c7a175c237888b1991026654a8091164a02f4161816b0a1202144168fcb102e130c29886b320d617d4761943301420a6a046d2670f0e4fca045c4c30a2e32a46458509109a0c7c41688371f961e6c30b8bc304aa0bac2fa86b317da2c5c933815704be47ba040c019000a020415a8c4281030b4c15a8c8a803301441a28753000a006c046832904f24dac0378081288a022c26d8461106e1e6c00c80990316519437b81f1119e18e42ba82a9020203fc052409985da0384608837f017d0066037808b08c220b440b882b0a2a5114261851706521d4c9b582790a0a2a5466e801908e60bbc5928c2517e2231c1348df71bf213cc1f98501014e026405d40a78b1a0ea407c80ff013648e423d8ed30d663f94699408181ba0234282801b00a201bc04288370f3620b47e583290ea64dac002936d0102029c0f881a305da03861758b44814f0384053408180a24db406e8505003601bc04288370f36145c0028337010211fc0bf40e1a60e304a06ec08d0a0a006c028806f010a20b47e58279068a1d4c0028cdf261601dc1bf805321fa0832046c0510be201449b6808c819f142430b408d800a006c03780e90119029e696902f182102366218cdd0792337a00cd36d19ba0d1400c82ef1649022e2f99055261e194c38882ab039a09d203bccdb00f62e72029c27900a623dc0f794090d920f32028c00500a2001c00d8d1d00ee33840538007000a0eb4670407799c2130c28b8d31109a20b441b8fcb0f3610bc16c902f05d62edc6558c15264e2d22003c051000e001400d806f00ea32946458505000a130c03a82b50672006c04292ed106e1904322879b17da307c0678b8c80eb130c28c833d0de201d42708f14800f014403b87510a2a0cc4003808b003e0382045c05100ee00140458007011a037428283390986021497688370c8a1e6c2da8c1f17b6)))) (q (q (ReplayFast.packedGroup 6 0x2c402a85910d421bd476980c50f5621b2051ca3915be2cac47d8b2e80bf146444c4013803a004a012c64105960e44a4440138032004c0678024802700640518d4900be0334080800309860cfc00c850525da19042898d4906520fe42348107250602cc786801301fe22440a18149028a03dc27e8317230e1a4a066c0a30032144c6a480cd0006002c43a82690a0a383c2668f67067e4bb432083f90596303a066c33f0986033454f8a9b0a120da2066c4c31a9201d4282833f0a064dd4976821d0dc219041a190312316033405a405f80be03aa083c2cb250503ae07580030cc20064282833f26ea4bb437082710c820d0c13c9283028a0b1a075c10700be000c33080ea820f0cfc54f8a9b153a142412040eb8a0a03069ba85030dca33d2051c0191a92030405180eb0006040697b887501d903ae5508cff15ee1424042882d1f962ea40f2832526961d8435985f51062202441687d10a2635241fc846922de4be41af80a1016208040ad841101a611241bd838b0d523352051caa119fe33e4051800b1752133412740a3954233e42318cff0a12000c94b84c3010a23ec415882d105e2ea440f88170f72057407c831908e61acc2428009192e043416e94670ab204cc59886e10742028a060c01919fa0824060805f8016017a060ccff018233e494b8af711622ea2060c5091542118c9cf824f105a2ea440b815d08b603e404c40b587f2112ca44846724e501ce27f9292804f13241b5401f8a2e226200ec027003e00740fd4027803e00740df801d004e00960398024814b14443198ff880f703e409b8473023d009e176802680e34c2c134805f0419009e00f801d1856142418f807106964c2c3c18c2720aa118c32086651f9e18145b8800b064e116c2a98517209a148c19a882d17ea3f2c0138bc30d664f22038c01d003e30b40b98c2a803f007400f807105da01ea04dc751003600cc2db84cd09ba09a47b3407b94fa1d4419b80190b6e4bf463e8b8508c6307c3f7880f02024c5c0838c5880e3007c038801d05da29f2038c01f066e0074038845b05da320c478904d0bea114422c945718c901c600e801f00e242bc12a87ef101e01ec230806f20a60502048c01b01d6144c0e1407ba15e006428282550fde203c08087e70fb60cdc260813d00de2e2462e87a301221fe2038d0af04aa1fbc40787e91f962e142158c8318ca14240898101010a32140938c58803f01c400f8073a5fa0062038c01d003e009600c85b704d2009410640678b5a3d7a00fc01d003e019c19b845b0a2e01c4176800b1aa206b4985837f04d6083200fc067066e017c00f40718a120c7c394401f8006145c266801f261601a6134820c803f007c3cf406780d2116c00580190ee2144c0ae8d4901fe136c26682cb0e460a4c38f82af00cd01a600c805f00060cdc28983f9041a136c26682691ca21c8c280806908e20d0c039882b08c101a6176806780ea330a02fc01b004b21d46a4801b05961e8c26e84cd1ece09a423492830d0603ea00fc31f0879007600c80250a22007400f8ed114b9007e00e8025003e006409492fd066e06e41a687e71f9214a42f88a80803b009400f801908c6007422d87b10d660c6402cc0f902b9007602c801f08c600940948b6300be01bc98b88370f3617c400e806680bf118c2fb856d17cd0166012801925fa007c23180250252014c02c806f262e20dc3cd85f100e101662fb887700cd014e2828502804b007c012850900a6016452e805f148a116c16c808514be20b4395800880bf14249c2807b02d221fc41e880f010a000a02cc5090aa20cdc81793850fde203c042806f08b617dc52d4053804a0c7c284801f0032118c92c805300b2116c005851705b24c5c8269007105a20c419982fd0bea0bac7e5879717861acc02f806917aa1c1c85486410cfa16ac3a385130172136423985b307e64ee2034c75300122bbc0b59207279209f414b405f97f200245f3405980a6007c0128509063e118c92c814d00322dd45b187530652144c02c80030a2e0b648038b650bea09e42b790a919e64e748bb887928560a8a02cc83d05b22d92029c01f0f6a009600f8019004a29fc5f28463066e0fe4029845b0016145c98b882b05b23f243ed8c3d0a260574196921b0686321c3a987072152140432080ef014a1e3423d405394fe2f9423190af00b209543a987ef101e040498b810718b5009600f802514de017c56b806900a6053a034c01900be2b5c19b86ab14b20d343f387ef0fb6203c0348461000501a60d38641099a427429280bd08ba1e8c555405f8a32486c15d888d0d56203c230845a804b007c02f802500d2014c05a4069803e00943a9805f08c600641948513099a176c16c883117ee0e943cb8279107a33cc854939d22ee190443c867b054617d4a15402580be0064617806908b601d45fb82eb04f22bec6a4815d17e203fc012406980be30bc19c8463084a2dca02fc4630032017c034845b00160c9c02982d905d62c7c1fc851302ba05ac78680f907c501a602f833708c60ca41f4882b106e1f6c3cd8c1f05b22e5c679870721521904052405f88c60064194805908b6145c98b882b105a0b641758fc9102e486c663812d16c10166337833708c609a47ae805917a6119c60f8d130fde203c080405988c63d7428c921b0576223440784670202) (ReplayFast.packedGroup 6 0x8ec1ea855508f900ae364801f065206c4393802b0e923e9c7778725286a168c0cb8fab1f223d0c02e8867219e0e64439402b9daa1b243688d49003e0ca4067873b09b200b40cb802a805b0ca41a382d102a61d5c37b847d05324f2a015c4d9068e00ac033814a80570d1c0ee800120320c5c11e90ec804b006c36486d1050e000c00e801f00de130c6a48329068e009406580d1028a0f5429d83db0aaa0c5c16d802b049a092487f8f670e7600a61e985a8804b006c36482870006007c01287490e4a50d48c24025850e000c1a3801b019e00a436486d10a26007c26c802503b207840cb83e107ba149a012c2870006007c26c83470036033c36486d10652000480c82db00aa0f4c1f086d8803b0a1c00183470652352400e81eb017205747ef829d01fe4d3418a817c803b35241438003003e0ca400d80cf068e09b40258025003a1d0c0348b90803b00749e0831104fa50d412c4025850e000c025826d00360d1c36886c9005a1ce439f9321045e3f5c89b804d03e60b44272838d0b3606647a4802480970ca406580d107aa01c2016c2870006006c3688183264209b40378329289a00b4025406986220c1c83893c080bf0d1c99083f90fca3c3488594888097145c051876305b2087458f814d15b900b6464916b023a01b4611401b8032006c14394130005006e143800301aa00641438003200a0a1c001801b00be122c0168ed503461c7c0254067839e520a025c48b09b613349908e511daa068c2898329009604dc1fc8f0d10f20a92025c329045e050c1ea8ee3032a0092016c329080a0d1c13681f903d64bf405c815d09b6133414e8e511dde3b74797822b21fa02540168631217602b40558fac804b3bbc025802480bf006c245820c80b3145443c88ce80ab065c2e281de809b0c4409a402b81a2032c1a381e103be09240b8848c8053031c80440259dde3b747d78f430566025402a85910185006e143800300de006c00fc34710ea35241628ed50841007629c85350e4900563a99112800b10140024013836e4be2008c46922dd001e23384d88007000c003801d17ae0094037851714c2300c231801f002a30149cf882d102e20ac40f84d500260d2c3a983291a92144c043801117d24bf4177827919e609a426d8af100e611cc2808bf1014e04dc05883d10241009600f8015180a004c40a806a803f00145fe4015802617dc601806f0a2e0d2c3a98a610be2301c47d8b67013a024a009cc0900a2004c6028a611806118c9cf882b1f9247a45f482ef15e220b440b85190652141400a806f005601a200ac00b2636046413480bd1e2604943dd401394c2300c231801500de130c292882f0f7220b47e5881700ea2fa41a183290a26141400f80130ea24c4c9b585f50c5a186c9bc82450432190405a9030803f107c0158af0802b300c28c8a6108c6002c97b883d16ce0f7c2f08c070a224c4c6a488750bea18b430d8857004a054a001d30b0005004626a8c070a12226404c80590a55000e003801d17ae30240288003180a00540088b67003e0294603401f980a302403786e509aa013200acc09180a002c5b38011802216dc60340118a3222c2001ca61019e301c28480110006130c03a808517d220b4417834304f2205c7e587b900260c9c00494092816107c364815304320054578401384f20d0c603850916ce14ac1e5811b0d6617d41948513243201cc03d4011819e301c005852b08d2133408d85f51a9221d407d400780220074003801314ea002c03780810986057407c801f18962bdc6248463273e20b440b92fd189a141404c401f8102144c05c815d001601bc261930b1892118c1fc87530a0203bc23d902d0dfa10c404b877e8027004400e8a75002200740038013003e02041a58c4b16f209a462484d508c6093c62680290916136c7aa8467188207140334029803a00446268013013601ba00fc5f1189642bc6268091003e01ba009c007002200742f88a7516f242bc62685092616312423188fb0c0a145c7e78c450c82069a003c011003a00a4003800b00de29d4627801300a2130c060850925fa3132009caf700a1001e008801d14ea014400880070052007413480131891001e008801d00be313c2db800680bf00a4008801d189e312c857805f189900a6008801d0051014e38690428053313c53a80070052116c2618af7189214a423192fa805329d4627802900a63122014ca75189e001c5bc846903ca0cfc4a185b70a2642bc6268509018a3114261808525da3c5408d882b105a20c432086470c921bac2fa860b0fb61f443d792830f1644f405e87bd014208cc10080df005206d2062c46907f214640328c41099a00c403f845f25da14043dd8641017a45e2038c53b23f1004e2318f5d08ce0a02008c013002201c4005801906961d4c1fc851302ba1e0c28080ff22c50046009834b0ea60044005809d0032024e1948d4907f2144c05c815d0a0203fc78682cb08f60d2429c86c90fca1b64813821f0861004600c80930be24c2c008851307f20ca43a9856f19e642a443c93c922ee5304a15401187f21d4c289850106520d2c786831700224bcc7759054802303cc008896f08f5024e98582690e4e0d2c3a987710916006c40a81a710ea00cc3828d4907f2144c3c3865f0cca0b2c2668e01069212741e084211dce3cdc7b28f630126)) (q (ReplayFast.packedGroup 6 0x1e02582ed05d2001c033404b80e20b8c032800b00960bb40414003800608fa048c003272502360018a888117000c534408780062b12042c0031a45020e0018a988103000c558407d800630da03dc003191d01e60018cf080eb000c66c407380063332038c00319dd01b60018b8080d7000c6304069800629e2033c003188d01960018c7680bf000c63c405d800631ea02cc00314a5015e0018ba080ab000c584405180062ca2025c003158d00ee0018ac88067000c600402f80063432016c0031a4900ae0018aca804f000c687402580063152010c4412385006e0018c7b243a352a00cc0e100be006404583b31f0900661df921e802f000c8ea40158006333462a82e1166d003600180c88017000c03c400780061c0a002c2650d29000e00a80510006504c2668005001a006c00180210a320ce426388370f36307c003800b211e0e1a003c0210a32001419c8019098e20ac7e487790c8220dc3cd8c1f05d6003400d801500a2000c0378075004a00ac00b800716ed0096006801b002a014400184750e4603c461e402180320014001801500a2003400d8c8105da1a2c1758c8516224c9c2298b89029a001c6434019800a000c1a3800d0036005454085190672141426392ed106e19043cd80d505d6307c51a900b148d001626680210036003400180250a32131c41787b910621ebc4168817002a014428980051892250c2318505003231342f08b7908b60cb405c815d00ea11cc07c8701186212149938b011a42150c03e8e7302660254017810b0212035c05640198036000c00a80510032008400d800d0006005402880250a32131c415881f00de01d46189321000e04140338c4a804b00546274021801a006c53a4019a11e0082006c2e30bfe000c00a805128260064006806f00e2006c00a8051000600861a383310ea2144c1fc80332642015468a850106a2045c11b91d3069e11dca0b857105b5003600c800d002a014428980030916130c1698c95043a1d4423180250d66233c2fa82450c820fe406a88cd264100660018019001a005402885130006122c0138cf708c60b9c59781930d460082003c4750ea2144c1fc80d526423b542808115021e0f4402c847b069e00dc30d805d04da3b4c0038e74801b00341698a82801b0034001908f052900361698a8300360054028800300ca009454e86b3153e11d401f88cf0c5a186c17382191472064c00680bb006e1e4a013d2770d660092006c00d05f649b2010c34107f24c84280810f22c607a200cd08f00dd000e00a8051004216dc013800305c60062010c03b002a0144016802100de116c134804b1c1e00ca025c519098e009c0018831106e1ebc3cd85b518062fec2c182d3017a4c6c5f44021805a146401380030986012c28280210031012e261802d0a32009c001804b18061414010c3390041012e001803b0986118c292882d102e141402b403b805a1464013800314c221942da402d804e000c00a82e31811009e0138519005a131a009c469225e0e4c009402d804e146419f882b1f921de4320801500a200b457b85b72506034c009803b00dd004e05984690a260fe41258d15072214041a78477002500ee0138519067e20ac7e487790c82005402880b306f64a0c05e8003106e1e6c2da86470c921ddc4168817103e1f6c16986eb0bfe14144da8ba701fa156493a81e505ce042c36182330a661f34892402d804e20ac7e48003106e1e6c2da8529105a205c3e8801500a2144c1fc8505099a17fc07e8cf70ea24bf42808ba308e2079419084870d66233c2fa82910405009e00185ff0006005401380f50075009607e8024804f009c0018015005a00ee1718cfe805b1d4400a805100064bf4016806f006600ec1718cf880770054266800308c6149441888370f5e1e6c01d8cd50b060b4c05e931b192d00b62828015010a20b441b87d10f3600ec67c8ba901fa009423181e506421acc46785f50096080a013c02d002a01440018ad715420a543a88337179200cc3f785b7155a203c0138ad0805b000c28b801515420cdc4344019800617fc6034015802a000c3358018804b14142308473097216e200ac2e3002a17dc034401581b601bc2f8806d2616006428983f9002a11c401285f10a2e00b400c85050a4220c43cb87af105a205c07e848506be01ac038c2d3192901ae289846320aa190433d85f5086202dc035406d804a2a7a035c0a1016202fc07140698be217fc17482e319f5014e08c805280cb145c26385050d7a44b43ee401f8a1a007a01ec0650079019e28d926880bf12dc074405d8a72023202ac6690b25013e1a1804e809b000c5ef404b85220a3c18c402d804a33da015cb83170e21ec5c440258846118200fc6c1243a21bc244401797122de400b8b84803b1f5c2c6401b80320a1c0019413050e000c80282870006006c00e8279068e0ca446286f706b900761438003003a007c0f5825f01723f8a00fc01d0036033c14380030652007c2898d49004a00ac2eb85c30b9e13641bb87450e4a09f443e8251054900ae00e8287000635240128309058a3b5400781950036007c28983290e9613649e580830002017c0ef402580360a1c001801d003e144c19483470da21b2401285d70b8600c40a982db07f63c32012c01b0da20a1c001801d003e01bc2618d49068e009401580cb01a2) (q (ReplayFast.packedGroup 6 0x17d43f387e90d663f247e5800300de12ec28d86e10ef21d1c32084d908d61a5c132801700220f1c0594005800a0b8c0038013001d00560048026801f05d403c400b8d2e002c00c400d801a0002005cf57002a3d5c33a86771edd00260058001800e02349b68083005601a400086b30d9e018401d4001810600ac19c80010116006c034808d0652002490c8059027604dc18e82bb0032004c01d850d00ee192ca668080800301a4046827906520d0437b835d10ba01a4046832904f20a8c0008089001e045430c4013802600d40138035246618a400e81d50b7600fc310861504320094029819b0e92007c0ee802109b1009601285bb03a900960129232804f009c17582e700cd009e02882e300a9009600986830c52189c0138035004a00a40208515066200fc00e81d50b42167c00f8d2107d500a600986210c2a086426c81d50b4204641644027802648cc31086150432161c3a040258d0248ca009c0130119006e28d801a802700940098094804b0b8c00582d900f9008e03382ed00c9008601b902b005100762db87010039007e0eb81d9006e179200dc003052900660068086802f01b4918806a802b3da43398f6a800b01bc001c09b000e008401c803d000a1d4419881d50b6e1634a2f927706a214fc1c885bb0f2a492c0019175002e0c5c8e9805304ce005200bc039000e00140ea86550e120e440a381492509000e0028039000e07541c886550b760b3484781970005001604d8005211e005c16c82e300f9005e033801385a601ea002c00700724c2c01e8021013a026c0098005002e13dc013802500360e4c222931b0032052c09f830b061a027c92e802303fa000a00cc005000e00e401e801701360274009930b004e009400d844500b600642e98072803319541cb8439088a007c00c83710aee064200fc08f04ca068200dc4f5000e00e400d811900b6051c0a281111fba1a2434088e70005006e32784b50e1a1ffc00d92631a8e1e1200dc2230005005e01c80050caa004c003930b007a008404e809b004e0094196802d0286013c1b9805b002e006c00f850108ee0d5c12185c70afa05bc001401f8c9e13ec21f8435008a12d404987ff011e43fc031822280370084196814300b6001c00d84fb087e12bc39d84b48037005c010832d028602bc01680390136345400d93bd0596008c18686250af20e4c1168224802f00841968143061e13fc00d4005800e00e401e80170062001200dc021005a016c2778348802f026c04e800700724c2c009803d004e01fc27b8017003e017c02e806b063e0d842678455234e006c3f680e5101202f491d83c2803f004c17180178136001c01c930b007a009c033807900ea03f41b084cf003d0016009800700724c2c01e809d0136005c2808005004e0096012805f009a01ac04b806c804b0b8c019400588020084196802d028607fc002839308820b541858420800b008402780070072011425a87090dfe00140014017804213ec23c8025002e0cb40168143059649c4268401788a20274009809b000e00e4985803d004e01fc019801701ca02f43be84a7005d005e00b801b8f5e1fb43d68fcb069a0ce400d402f8026027404d800700724c2c01e80270066005c228807f004210ec98d814b01220c0c0a180a101ce1ebc3f6834c804b026c0038039007a11e423b84fb004245e422382cb094a126425380250d3200b6196881c804b06043a385d30d1a023c06e4013807211a428983f9000e00f401880131a2a1404327865508ee06dc0a9809901d900860108343000600bc010834706860094801809d01361c040169103000e07741be8043001a09940c38537050a00bc010834706860094801809d01361c04016910303ba0df4003800d04ca4a8424f8742805f0274017800c804b02740068025005f00841a1802f000d0116257873d0969009604e809b0e0200b48818021001a05243cc904705160092016c007005a0272010c007013a0084016c03d001900860168021000e026c01c930b004e07541c880470ece19540244039801a0272016c09d001a0084038804500723a3c04e800700e200e4022802100964c2c04d839103aa015c00c85d300e6035403f84cf1d323ac4346826708aa515c042807500d61fd40164073a636000a02bc43b029604ec219404b91ca01fc6b58d61076a35b2010c00709ae00c400384d700e2026c010814b0942009404e931b000e011401c804b051500ce03c803300ea025c02b404b801a00be2e98002804304ec010809d005e0032012c02505c601ca017c14501aa026c3808007005e16ec2e981ab21ca000a017c0072616135c0388043008a00e404d804b09f6028c01792330d1e078400ace93002900be1458027804a01cc01780268147011401c8447012619540128073004e0754017c7f5005d012e09c8145000e026c2808495088610dc386924f0d36012c349407181363ee4003809d1eb2040c0388421264204ec09c80a3014a140480e91c1092a110c21b82cf0e121cf437f800d04861a4a052c4d70061028e04d80711eb2177c01887a8813b026c034c06905c6020a046c08d0105026e0058007010620f4046c2d9011902661b7817a812f02a430794070ab9025600580668127024c06c824704b5024e06c809307660e6c75540939d4a0e9c7bd407188f2040a025d0ef062d) (ReplayFast.packedGroup 2 0xd00120014000805f0026008a000c0010012001400a80672616017419c831f0a1a001c2e9800f0a26192c1a68f3900d617d43f386b326823f24001806d00de099425d851b0dc21de43a3864109b211ac005400f80120014033930b00ba143418f80150672174c325834d1e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37511 : (runProg 6 (evenMask 217) (s37511,get4 s37511 0) p37511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h42 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1116 u24 24),(R Z4696 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5537 u96 96) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2745,(R Z6473 u24 24),Z2745,Z2745⟩⟩,⟨⟨Z164,Z3879,Z164,Z164⟩,⟨(R u93 Z1293 93),(R Z4837 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2156 42),Z5649,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2869,Z6770,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z502 78),(R Z4325 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1483 29),(R Z5341 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5757,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3029,(R (R Z7271 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z931,Z4510,Z931,Z931⟩,⟨(R Z1788 u39 39),(R Z5438 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6068,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3259 u128 128),Z7742,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z4720,Z1140,Z1140⟩,⟨Z1960,(R Z5578 u112 112),Z1960,Z1960⟩,⟨Z2771,Z6560,Z2771,Z2771⟩⟩,⟨⟨Z247,(R (R Z4005 u72 72) u96 96),Z247,Z247⟩,⟨(R Z1354 u92 92),(R (R Z4858 u72 72) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2224,Z5674,Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6840,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4373,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1505 29),Z5362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5808 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R (R Z7397 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z980,(R (R Z4535 u96 96) u112 112),Z980,Z980⟩,⟨Z1822,(R (R Z5459 u96 96) u112 112),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3372,(R (R Z7811 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,(R Z4797 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2016 103),(R Z5598 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨Z306,(R Z4038 u72 72),Z306,Z306⟩,⟨Z1406,(R Z4892 u72 72),Z1406,Z1406⟩,⟨Z2248,Z5704,Z2248,Z2248⟩,⟨(R u42 Z2965 42),(R (R Z6883 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4422,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5385 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z5863 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,(R Z4551 u96 96),Z1005,Z1005⟩,⟨Z1838,Z5498,Z1838,Z1838⟩,⟨Z2662,Z6264,Z2662,Z2662⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,(R (R Z4815 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2049,(R Z5620 u112 112),Z2049,Z2049⟩,⟨Z2828,(R (R Z6688 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z375 u16 16),Z4275,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1424 28),Z5317,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2298 45),(R Z5724 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,(R Z7083 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z904,(R Z4470 u96 96),Z904,Z904⟩,⟨(R u42 Z1723 42),Z5417,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2528 49),Z5992,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R Z7668 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1041 u92 92),Z4608,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1862,Z5517,Z1862,Z1862⟩,⟨Z2679,Z6420,Z2679,Z2679⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),(R Z4703 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,(R Z5541 u96 96),Z1931,Z1931⟩,⟨Z2751,(R Z6484 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3883,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u28 Z1309 28),(R (R Z4844 u72 72) u112 112),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u42 Z2162 42),(R Z5653 u96 96),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2876,(R (R Z6805 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z516 12),Z4336,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1488 93),(R Z5347 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5775,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R (R Z7319 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z936,(R Z4515 u96 96),Z936,Z936⟩,⟨(R u103 Z1797 103),Z5442,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),Z6084,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3317,(R (R Z7758 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,Z4728,Z1145,Z1145⟩,⟨Z1969,Z5582,Z1969,Z1969⟩,⟨Z2775,Z6573,Z2775,Z2775⟩⟩,⟨⟨Z263,(R Z4010 u72 72),Z263,Z263⟩,⟨Z1358,(R Z4865 u72 72),Z1358,Z1358⟩,⟨Z2231,Z5678,Z2231,Z2231⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4388,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5368 u96 96) u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2490 49),Z5812,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3054,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z984,(R Z4539 u96 96),Z984,Z984⟩,⟨Z1826,(R Z5463 u96 96),Z1826,Z1826⟩,⟨Z2626,Z6200,Z2626,Z2626⟩,⟨Z3385,(R (R Z7826 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z1186,(R Z4801 u72 72),Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5604 u96 96),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2805,Z6636,Z2805,Z2805⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4044 u72 72),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R Z1410 u92 92),(R (R Z4896 u72 72) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u42 Z2253 42),(R Z5708 u96 96),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2976,(R (R Z6931 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4433,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1594 93),Z5389,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R Z5867 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7643 u24 24),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1019,Z4576,Z1019,Z1019⟩,⟨Z1848,(R Z5502 u112 112),Z1848,Z1848⟩,⟨Z2666,Z6280,Z2666,Z2666⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4821 u72 72) u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u103 Z2059 103),Z5624,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),Z6704,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z429,Z4280,Z429,Z429⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5324,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 Z2303 45),(R Z5741 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3009,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z908,Z4478,Z908,Z908⟩,⟨Z1750,Z5422,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6001,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3206 u128 128),(R Z7673 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4618,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1866,(R Z5521 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z4708 u112 112),Z1127,Z1127⟩,⟨Z1940,Z5556,Z1940,Z1940⟩,⟨Z2755,Z6533,Z2755,Z2755⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3895 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u28 Z1322 28),(R Z4848 u72 72),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2209,(R Z5659 u96 96),Z2209,Z2209⟩,⟨Z2885,(R (R Z6817 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z551 79),Z4354,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),Z5351,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z5783,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R Z7336 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z962,(R Z4519 u96 96),Z962,Z962⟩,⟨(R u103 Z1808 103),(R Z5449 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R Z6124 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3328,(R (R Z7781 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z4784 u72 72),Z1167,Z1167⟩,⟨Z1975,(R Z5587 u96 96),Z1975,Z1975⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z282 78),(R Z4025 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u28 Z1368 28),(R (R Z4871 u72 72) u112 112),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2238 u111 111),Z5696,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2942,Z6856,Z2942,Z2942⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4410,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5372 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2499 49),Z5816,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u28 Z3061 28),(R (R Z7560 u64 64) u128 128),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z989,(R Z4543 u96 96),Z989,Z989⟩,⟨Z1830,Z5477,Z1830,Z1830⟩,⟨Z2650,Z6224,Z2650,Z2650⟩,⟨Z3397,(R (R Z7836 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z4807 u72 72),Z1193,Z1193⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨Z2817,(R (R Z6652 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u79 Z343 79),Z4253,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1415 28),(R Z4900 u72 72),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z5714 u96 96),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z2987,(R Z6974 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4458,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5408 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),Z5872,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1028,Z4587,Z1028,Z1028⟩,⟨Z1852,Z5507,Z1852,Z1852⟩,⟨Z2671,(R (R Z6292 u64 64) u128 128),Z2671,Z2671⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R Z4825 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨Z2841,(R Z6719 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4300,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R Z5329 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3018,(R (R Z7166 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z923,Z4498,Z923,Z923⟩,⟨(R Z1759 u106 106),Z5428,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2553 113),Z6016,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1082 93),Z4679,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,(R Z5527 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R Z6456 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z4715,Z1134,Z1134⟩,⟨Z1947,Z5574,Z1947,Z1947⟩,⟨Z2764,Z6544,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),(R Z3994 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1342,Z1342⟩,⟨Z2217,(R Z5667 u112 112),Z2217,Z2217⟩,⟨(R Z2890 u128 128),(R Z6822 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4364,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5358 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z5804,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,(R (R Z7382 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z970,(R Z4531 u96 96),Z970,Z970⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6152,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1175,(R (R Z4788 u72 72) u96 96),Z1175,Z1175⟩,⟨(R u103 Z2009 103),Z5594,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2783,Z6601,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4031 u72 72) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,(R Z4875 u72 72),Z1380,Z1380⟩,⟨(R u42 Z2243 42),(R Z5700 u112 112),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u42 Z2958 42),(R (R Z6868 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4416,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1557 29),Z5378,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z5859,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3080,(R Z7572 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u28 Z998 28),(R Z4547 u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1834,(R Z5494 u112 112),Z1834,Z1834⟩,⟨Z2654,(R Z6248 u24 24),Z2654,Z2654⟩,⟨Z3434,(R (R Z7850 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,(R Z4811 u72 72),Z1198,Z1198⟩,⟨Z2045,Z5614,Z2045,Z2045⟩,⟨(R u103 Z2821 103),Z6668,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z357,(R Z4270 u96 96),Z357,Z357⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5313,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5720 u96 96) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z2995 u106 106),Z7009,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R Z7662 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4602 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1857,Z5511,Z1857,Z1857⟩,⟨Z2675,(R (R Z6400 u64 64) u128 128),Z2675,Z2675⟩,Z3534⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3875,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1281 93),(R (R Z4833 u72 72) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5645 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6756,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5337,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R Z5749 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z7209,Z3023,Z3023⟩⟩,⟨⟨Z927,Z4504,Z927,Z927⟩,⟨(R Z1763 u106 106),(R Z5432 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2557 113),Z6032,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),Z7733,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1095,Z4688,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5531,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2737,(R Z6467 u24 24),Z2737,Z2737⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1117 u24 24),(R Z4698 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5538 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,(R Z6476 u24 24),Z2748,Z2748⟩⟩,⟨⟨Z177,Z3880,Z177,Z177⟩,⟨(R u93 Z1299 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2157 42),Z5650,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2870,Z6771,Z2870,Z2870⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4326 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z5342,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z5758,Z2329,Z2329⟩,⟨Z3030,(R (R Z7277 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z932,Z4511,Z932,Z932⟩,⟨Z1789,Z5439,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6072,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7747 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,Z4723,Z1142,Z1142⟩,⟨Z1962,(R Z5579 u112 112),Z1962,Z1962⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨Z251,(R (R Z4006 u72 72) u96 96),Z251,Z251⟩,⟨(R Z1355 u92 92),(R Z4859 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2225,(R Z5675 u112 112),Z2225,Z2225⟩,⟨(R u49 Z2907 49),Z6841,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4374,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),(R Z5363 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5809 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,(R Z7489 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z981,(R (R Z4536 u96 96) u112 112),Z981,Z981⟩,⟨Z1823,(R Z5460 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R Z6188 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3373,(R (R Z7816 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R Z4798 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2019 103),(R Z5599 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2791,Z6624,Z2791,Z2791⟩⟩,⟨⟨(R Z321 u15 15),(R Z4040 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R Z1407 u92 92),(R Z4893 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2249 12),Z5705,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u42 Z2966 42),(R Z6889 u24 24),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4425 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5386,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2513 113),(R Z5864 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7617 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4552 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1840,(R Z5499 u112 112),Z1840,Z1840⟩,⟨Z2663,Z6268,Z2663,Z2663⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1234,(R Z4816 u72 72),Z1234,Z1234⟩,⟨Z2050,Z5621,Z2050,Z2050⟩,⟨(R u103 Z2829 103),Z6692,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4276,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5318,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2299 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3000,(R Z7095 u24 24),Z3000,Z3000⟩⟩,⟨⟨Z905,(R Z4471 u96 96),Z905,Z905⟩,⟨(R u42 Z1729 42),Z5418,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2530 49),Z5993,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3183,(R Z7670 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z1042,Z4612,Z1042,Z1042⟩,⟨Z1863,Z5518,Z1863,Z1863⟩,⟨Z2680,Z6424,Z2680,Z2680⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z4704 u112 112),Z1122,Z1122⟩,⟨Z1934,(R Z5546 u112 112),Z1934,Z1934⟩,⟨Z2752,(R Z6488 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R Z190 u72 72),Z3884,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1316,(R Z4845 u72 72),Z1316,Z1316⟩,⟨Z2189,(R Z5654 u96 96),Z2189,Z2189⟩,⟨Z2878,(R Z6806 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z521 12),Z4347,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1489 93),Z5348,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z5777,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3034,Z7323,Z3034,Z3034⟩⟩,⟨⟨Z954,(R Z4516 u96 96),Z954,Z954⟩,⟨(R u103 Z1798 103),(R Z5443 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,(R (R Z7762 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,Z4730,Z1146,Z1146⟩,⟨Z1971,Z5584,Z1971,Z1971⟩,⟨Z2776,Z6576,Z2776,Z2776⟩⟩,⟨⟨(R Z268 u14 14),(R Z4012 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1359 u92 92),(R Z4866 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2235,Z5679,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4399,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1533 93),(R Z5369 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z5813,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3055,Z7536,Z3055,Z3055⟩⟩,⟨⟨Z985,(R Z4540 u96 96),Z985,Z985⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨Z2628,Z6208,Z2628,Z2628⟩,⟨Z3390,(R (R Z7829 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z1187,(R (R Z4802 u72 72) u96 96),Z1187,Z1187⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5605 u96 96),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2810 u39 39),Z6640,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4046 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1411 u92 92),(R (R Z4897 u72 72) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u42 Z2254 42),(R Z5711 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2979,(R Z6947 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4450 u112 112),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5404,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2517 113),(R Z5868 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7646 u24 24),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1021,Z4578,Z1021,Z1021⟩,⟨Z1849,Z5504,Z1849,Z1849⟩,⟨Z2667,Z6284,Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4822 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u103 Z2062 103),(R Z5638 u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2833 103),(R (R Z6708 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5325,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2305 45),(R Z5742 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3011,Z7145,Z3011,Z3011⟩⟩,⟨⟨Z920,Z4492,Z920,Z920⟩,⟨Z1751,Z5425,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6004,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3207 u128 128),(R Z7674 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4619,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6440,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z4709,Z1128,Z1128⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2757,Z6536,Z2757,Z2757⟩⟩,⟨⟨Z194,Z3958,Z194,Z194⟩,⟨(R u28 Z1323 28),(R (R Z4849 u72 72) u96 96),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2210,(R Z5660 u96 96),Z2210,Z2210⟩,⟨(R Z2887 u128 128),(R Z6819 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z554,Z4356,Z554,Z554⟩,⟨(R u93 Z1495 93),(R Z5352 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5788,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3042,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z967,(R Z4520 u96 96),Z967,Z967⟩,⟨(R u103 Z1809 103),Z5450,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),Z6140,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3331,(R (R Z7786 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1169 u24 24),(R Z4785 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2004 103),Z5588,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2780,Z6592,Z2780,Z2780⟩⟩,⟨⟨Z283,(R Z4027 u72 72),Z283,Z283⟩,⟨(R u28 Z1369 28),(R Z4872 u72 72),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2240 u111 111),Z5697,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4412,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1553,Z5373,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z5853 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3066,(R (R Z7563 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u28 Z991 28),(R Z4544 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1831,Z5478,Z1831,Z1831⟩,⟨Z2651,Z6228,Z2651,Z2651⟩,⟨Z3399,(R (R Z7839 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R (R Z4808 u72 72) u112 112),Z1195,Z1195⟩,⟨Z2041,Z5611,Z2041,Z2041⟩,⟨Z2818,Z6656,Z2818,Z2818⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4254,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z4901 u72 72),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u12 Z2260 12),(R Z5715 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2990,(R Z6975 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4459,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5409 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1031,Z4588,Z1031,Z1031⟩,⟨Z1853,Z5508,Z1853,Z1853⟩,⟨Z2672,Z6377,Z2672,Z2672⟩,Z3530⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u29 Z1260 29),(R Z4826 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5642,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2843,(R (R Z6730 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4304,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z5330,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3019,(R Z7176 u24 24),Z3019,Z3019⟩⟩,⟨⟨Z924,Z4499,Z924,Z924⟩,⟨(R Z1760 u106 106),Z5429,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2554 113),Z6020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4680,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2731,(R Z6460 u24 24),Z2731,Z2731⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,Z4716,Z1135,Z1135⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z4855 u72 72) u96 96),Z1343,Z1343⟩,⟨Z2218,Z5668,Z2218,Z2218⟩,⟨(R Z2891 u128 128),(R Z6823 u24 24),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z558,Z4366,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5359,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5805,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R (R Z7387 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z971,(R Z4532 u96 96),Z971,Z971⟩,⟨Z1819,(R Z5454 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1177,(R Z4790 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z5595,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2784,Z6605,Z2784,Z2784⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4032 u72 72) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,(R (R Z4889 u72 72) u112 112),Z1400,Z1400⟩,⟨(R u42 Z2244 42),(R Z5701 u112 112),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2959,(R (R Z6873 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4418,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1564 29),Z5379,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z5860,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3081,(R Z7573 u24 24),Z3081,Z3081⟩⟩,⟨⟨Z999,(R Z4548 u96 96),Z999,Z999⟩,⟨Z1835,Z5495,Z1835,Z1835⟩,⟨Z2659,Z6253,Z2659,Z2659⟩,⟨Z3439,(R (R Z7851 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,(R Z4812 u72 72),Z1199,Z1199⟩,⟨Z2046,Z5615,Z2046,Z2046⟩,⟨Z2822,(R (R Z6672 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z360,(R Z4272 u96 96),Z360,Z360⟩,⟨(R u28 Z1420 28),Z5314,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5721 u96 96),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z2996 u106 106),(R (R Z7015 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z883,Z4467,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5413,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),(R Z7663 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1038,(R Z4603 u112 112),Z1038,Z1038⟩,⟨Z1858,Z5512,Z1858,Z1858⟩,⟨Z2676,(R Z6404 u24 24),Z2676,Z2676⟩,Z3536⟩⟩,⟨⟨⟨Z153,Z3876,Z153,Z153⟩,⟨(R u93 Z1286 93),(R Z4834 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),(R Z5646 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4312,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u29 Z1474 29),Z5338,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5750 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3024,(R Z7231 u24 24),Z3024,Z3024⟩⟩,⟨⟨Z928,Z4506,Z928,Z928⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6040,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3237,Z7735,Z3237,Z3237⟩⟩,⟨⟨Z1101,Z4691,Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R Z5532 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,(R Z6468 u24 24),Z2742,Z2742⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),(R Z4700 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R Z5539 u96 96),Z1924,Z1924⟩,⟨Z2749,(R Z6477 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1304,(R Z4839 u72 72),Z1304,Z1304⟩,⟨(R u42 Z2158 42),Z5651,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2872,(R Z6794 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z512,(R Z4327 u96 96),Z512,Z512⟩,⟨(R u93 Z1485 93),Z5343,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z5759,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3031,(R (R Z7286 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z933,Z4512,Z933,Z933⟩,⟨(R Z1791 u39 39),Z5440,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6076,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7748,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1143,Z4724,Z1143,Z1143⟩,⟨Z1964,(R Z5580 u112 112),Z1964,Z1964⟩,⟨Z2773,(R (R Z6568 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z259,(R (R Z4007 u72 72) u96 96),Z259,Z259⟩,⟨(R Z1356 u92 92),(R Z4862 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2229,Z5676,Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4378 u96 96),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1509 29),(R Z5364 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5810 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R (R Z7500 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z982,(R Z4537 u96 96),Z982,Z982⟩,⟨Z1824,(R Z5461 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6193,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R (R Z7817 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1183,(R Z4799 u72 72),Z1183,Z1183⟩,⟨(R u103 Z2022 103),(R Z5602 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,(R (R Z6628 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4042 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R Z1408 u92 92),(R (R Z4894 u72 72) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2251 12),Z5706,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2968,Z6895,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4426 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1592 93),Z5387,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z5865 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7626 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1844,(R Z5500 u112 112),Z1844,Z1844⟩,⟨Z2664,Z6272,Z2664,Z2664⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3853,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,(R Z4817 u72 72),Z1240,Z1240⟩,⟨(R Z2053 u39 39),Z5622,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2830 103),Z6696,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4277,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1426 28),Z5321,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2301 45),(R Z5739 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3005,(R Z7110 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z906,(R Z4472 u96 96),Z906,Z906⟩,⟨(R u42 Z1730 42),Z5419,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,(R Z7671 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R u29 Z1044 29),Z4614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5519,Z1864,Z1864⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z4706 u112 112),Z1124,Z1124⟩,⟨Z1936,Z5553,Z1936,Z1936⟩,⟨Z2753,(R (R (R Z6489 u24 24) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z191 u76 76),Z3885,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1317,(R Z4846 u72 72),Z1317,Z1317⟩,⟨Z2197,(R Z5657 u96 96),Z2197,Z2197⟩,⟨Z2879,Z6809,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z522 12),(R Z4350 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),Z5349,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z5781 u112 112),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3035,(R (R Z7331 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z959,(R Z4517 u96 96),Z959,Z959⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,Z7770,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z4731,Z1147,Z1147⟩,⟨Z1972,Z5585,Z1972,Z1972⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨(R Z272 u14 14),(R Z4014 u72 72),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1360,(R Z4867 u72 72),Z1360,Z1360⟩,⟨(R Z2236 u111 111),Z5694,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u113 Z2934 113),Z6853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4402 u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5370 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2495 49),Z5814,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u28 Z3056 28),(R (R Z7545 u64 64) u128 128),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z986,(R Z4541 u96 96),Z986,Z986⟩,⟨Z1828,Z5471,Z1828,Z1828⟩,⟨Z2645,Z6216,Z2645,Z2645⟩,⟨Z3393,(R (R Z7831 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,(R Z4803 u72 72),Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5606 u96 96),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2815,Z6644,Z2815,Z2815⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4047 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1412,(R Z4898 u72 72),Z1412,Z1412⟩,⟨(R u42 (R u12 Z2255 12) 42),(R (R Z5712 u96 96) u112 112),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2983,Z6953,Z2983,Z2983⟩⟩,⟨⟨Z830,(R Z4451 u112 112),Z830,Z830⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5406,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5869,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1022,Z4580,Z1022,Z1022⟩,⟨Z1850,Z5505,Z1850,Z1850⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4823 u72 72),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2068,Z5639,Z2068,Z2068⟩,⟨Z2835,(R (R Z6712 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5326,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2306 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,(R (R Z7151 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z921,(R Z4494 u112 112),Z921,Z921⟩,⟨Z1754,(R Z5426 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6008,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4620,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z5523,Z1868,Z1868⟩,⟨(R u113 Z2714 113),Z6444,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,Z4710,Z1131,Z1131⟩,⟨Z1945,Z5558,Z1945,Z1945⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),(R Z3986 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z4850 u72 72) u96 96),Z1327,Z1327⟩,⟨Z2211,(R Z5661 u96 96),Z2211,Z2211⟩,⟨(R Z2888 u128 128),(R Z6820 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4360,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5802 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3043,(R (R Z7369 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z968,(R Z4529 u96 96),Z968,Z968⟩,⟨Z1811,Z5451,Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z6144,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,(R (R Z7790 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1170 u24 24),(R Z4786 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2006 103),Z5589,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2781,Z6596,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z290 78),(R Z4028 u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u28 Z1370 28),(R Z4873 u72 72),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R Z2241 u111 111),(R Z5698 u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u42 Z2952 42),(R (R Z6862 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4414,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z5376,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z5856 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u28 Z3067 28),(R Z7570 u24 24),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z992,(R Z4545 u96 96),Z992,Z992⟩,⟨Z1832,Z5479,Z1832,Z1832⟩,⟨Z2652,(R (R Z6232 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3403,(R (R Z7847 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R Z4809 u72 72),Z1196,Z1196⟩,⟨Z2043,(R Z5612 u112 112),Z2043,Z2043⟩,⟨(R u103 Z2819 103),Z6660,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4258,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u28 Z1417 28),(R Z4902 u72 72),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u12 Z2261 12),(R Z5716 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2993 u106 106),(R Z6977 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4460,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z5960,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7660 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1034,Z4597,Z1034,Z1034⟩,⟨Z1854,Z5509,Z1854,Z1854⟩,⟨Z2673,Z6380,Z2673,Z2673⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u29 Z1266 29),(R (R Z4827 u72 72) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z5643 u112 112),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2846,(R Z6736 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1470 29),Z5334,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z5747 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3020,Z7180,Z3020,Z3020⟩⟩,⟨⟨Z925,Z4500,Z925,Z925⟩,⟨Z1761,Z5430,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3233 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4684,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5529,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R Z6464 u24 24),Z2734,Z2734⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z1950,Z5576,Z1950,Z1950⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),(R Z4000 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R (R Z4856 u72 72) u96 96),Z1350,Z1350⟩,⟨Z2219,Z5669,Z2219,Z2219⟩,⟨(R Z2892 u128 128),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4367,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5360,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z5806,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,(R (R Z7391 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z972,(R (R Z4533 u96 96) u112 112),Z972,Z972⟩,⟨Z1820,(R Z5455 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6172,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,(R (R Z7802 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1178,(R Z4795 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2013 103),Z5596,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,Z6608,Z2785,Z2785⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z300,Z300⟩,⟨Z1402,(R Z4890 u72 72),Z1402,Z1402⟩,⟨(R u42 Z2245 42),Z5702,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u42 Z2962 42),(R (R Z6880 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4419,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1566 29),Z5380,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z5861,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3086,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4549 u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1836,Z5496,Z1836,Z1836⟩,⟨Z2660,Z6256,Z2660,Z2660⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R Z4813 u72 72),Z1200,Z1200⟩,⟨Z2047,Z5616,Z2047,Z2047⟩,⟨(R u103 Z2823 103),Z6676,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z366,Z4273,Z366,Z366⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5315,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5722 u96 96),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z2997 u106 106),(R (R Z7021 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z894,Z4468,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5984 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4604 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,Z5515,Z1859,Z1859⟩,⟨Z2677,Z6412,Z2677,Z2677⟩,Z3538⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3877,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 Z1287 93),(R Z4835 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2150 42),Z5647,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6766,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4313,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1475 29),Z5339,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z5751 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z929,Z4507,Z929,Z929⟩,⟨(R Z1786 u39 39),Z5434,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z6052,Z2574,Z2574⟩,⟨Z3255,(R (R Z7740 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1105,Z4692,Z1105,Z1105⟩,⟨(R u109 Z1906 109),(R Z5533 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,(R Z6469 u24 24),Z2743,Z2743⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),(R Z4702 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1930,(R Z5540 u96 96),Z1930,Z1930⟩,⟨Z2750,(R Z6480 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3882,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1307,(R Z4840 u72 72),Z1307,Z1307⟩,⟨(R u42 Z2159 42),Z5652,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2873,Z6803,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z515 12),(R Z4328 u96 96),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1486 93),Z5346,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R (R Z7291 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z934,(R Z4514 u96 96),Z934,Z934⟩,⟨(R u103 Z1796 103),Z5441,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3263 u111 111),(R (R Z7753 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,Z4727,Z1144,Z1144⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,⟨Z2774,Z6572,Z2774,Z2774⟩⟩,⟨⟨Z260,(R (R Z4008 u72 72) u96 96),Z260,Z260⟩,⟨(R Z1357 u92 92),(R Z4864 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2230,Z5677,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4380 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),(R Z5367 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5811,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R Z7506 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z983,(R Z4538 u96 96),Z983,Z983⟩,⟨Z1825,(R Z5462 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6196,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3384,(R (R Z7822 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R Z4800 u72 72),Z1184,Z1184⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5603 u96 96) u112 112),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2802,Z6632,Z2802,Z2802⟩⟩,⟨⟨(R Z323 u39 39),(R Z4043 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1409 u92 92),(R (R Z4895 u72 72) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2252 12),Z5707,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2973,Z6901,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4428 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5388,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2515 113),(R Z5866 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3102 u92 92),(R (R Z7629 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1018,Z4568,Z1018,Z1018⟩,⟨Z1846,(R Z5501 u112 112),Z1846,Z1846⟩,⟨Z2665,Z6276,Z2665,Z2665⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4820 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u103 Z2057 103),Z5623,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2831,(R (R Z6700 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4278,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5322 u112 112),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2302 45),(R Z5740 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,(R Z7111 u24 24),Z3006,Z3006⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨Z1735,(R Z5420 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6000,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u29 Z1050 29),Z4616,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1865,Z5520,Z1865,Z1865⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z4707 u112 112),Z1125,Z1125⟩,⟨Z1937,(R Z5554 u112 112),Z1937,Z1937⟩,⟨Z2754,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3886,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u28 Z1321 28),(R Z4847 u72 72),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2198,(R (R Z5658 u96 96) u112 112),Z2198,Z2198⟩,⟨Z2882,Z6815,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z550 79),(R Z4352 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1492 93),Z5350,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z5782 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R Z7335 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z960,(R Z4518 u96 96),Z960,Z960⟩,⟨Z1800,Z5448,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6120,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3327,(R (R Z7775 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨Z2778,Z6584,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z281 78),(R Z4016 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u28 Z1363 28),(R Z4870 u72 72),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R Z2237 u111 111),Z5695,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u113 Z2939 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4404 u112 112),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1535 93),(R Z5371 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z5815,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3060,(R (R Z7551 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z988,(R Z4542 u96 96),Z988,Z988⟩,⟨Z1829,Z5475,Z1829,Z1829⟩,⟨Z2649,Z6220,Z2649,Z2649⟩,⟨Z3395,(R (R Z7832 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R Z4804 u72 72),Z1192,Z1192⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5607 u96 96),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2816 103),Z6648,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4048 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 Z1414 28),(R Z4899 u72 72),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z5713 u96 96),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2985,(R Z6959 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4452 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5407,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z5871,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7652 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1027,Z4584,Z1027,Z1027⟩,⟨Z1851,Z5506,Z1851,Z1851⟩,⟨Z2669,(R (R Z6289 u64 64) u128 128),Z2669,Z2669⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z4824 u72 72),Z1254,Z1254⟩,⟨(R (R Z2082 u72 72) u112 112),Z5640,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2840,Z6718,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z4298,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5328,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u45 Z2308 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3016,(R (R Z7157 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z922,(R Z4496 u112 112),Z922,Z922⟩,⟨Z1757,Z5427,Z1757,Z1757⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R Z7678 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4675 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1869,Z5526,Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z4712,Z1133,Z1133⟩,⟨Z1946,Z5573,Z1946,Z1946⟩,⟨Z2763,Z6541,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),(R Z3990 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z4853 u72 72) u96 96),Z1341,Z1341⟩,⟨Z2212,(R Z5662 u96 96),Z2212,Z2212⟩,⟨Z2889,(R Z6821 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5354,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),Z5803,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3044,(R (R Z7376 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z969,(R Z4530 u96 96),Z969,Z969⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3335,(R (R Z7793 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),(R Z4787 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2007 103),(R Z5593 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2782,(R (R Z6600 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4030 u72 72) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1375,(R Z4874 u72 72),Z1375,Z1375⟩,⟨Z2242,(R Z5699 u112 112),Z2242,Z2242⟩,⟨Z2953,Z6863,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4415,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1555 29),(R Z5377 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z5858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u28 Z3072 28),(R Z7571 u24 24),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4546 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1833,Z5480,Z1833,Z1833⟩,⟨Z2653,Z6244,Z2653,Z2653⟩,⟨Z3410,(R (R Z7848 u64 64) u128 128),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,(R Z4810 u72 72),Z1197,Z1197⟩,⟨Z2044,Z5613,Z2044,Z2044⟩,⟨Z2820,Z6664,Z2820,Z2820⟩⟩,⟨⟨Z354,Z4262,Z354,Z354⟩,⟨(R u28 Z1418 28),(R Z4903 u72 72),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2276,(R Z5719 u96 96),Z2276,Z2276⟩,⟨Z2994,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4465,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z5964,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7661 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1036 u92 92),Z4600,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1855,(R Z5510 u96 96),Z1855,Z1855⟩,⟨Z2674,Z6392,Z2674,Z2674⟩,Z3533⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3874,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1273 29),(R Z4828 u72 72),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u109 Z2121 109),(R Z5644 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R Z6752 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R Z455 u77 77),Z4308,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1471 29),(R Z5335 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z5748 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3022,Z7181,Z3022,Z3022⟩⟩,⟨⟨Z926,Z4503,Z926,Z926⟩,⟨(R Z1762 u106 106),Z5431,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2556 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1091,Z4687,Z1091,Z1091⟩,⟨(R u45 Z1880 45),Z5530,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2736,(R Z6465 u24 24),Z2736,Z2736⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,Z4719,Z1139,Z1139⟩,⟨Z1951,(R Z5577 u112 112),Z1951,Z1951⟩,⟨Z2770,Z6556,Z2770,Z2770⟩⟩,⟨⟨(R Z244 u77 77),(R Z4002 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1353,(R (R Z4857 u72 72) u96 96),Z1353,Z1353⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨Z2893,Z6839,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z567 12),Z4368,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),Z5361,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2457 u16 16),(R Z5807 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3048,(R (R Z7394 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z979,(R (R Z4534 u96 96) u112 112),Z979,Z979⟩,⟨Z1821,(R Z5458 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6180,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,(R (R Z7807 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1179,(R Z4796 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2015 103),Z5597,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2786,Z6616,Z2786,Z2786⟩⟩,⟨⟨Z303,(R Z4036 u72 72),Z303,Z303⟩,⟨Z1403,(R Z4891 u72 72),Z1403,Z1403⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5703,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u42 Z2963 42),(R (R Z6882 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4420,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1568 29),Z5381,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z5862,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3092,Z7602,Z3092,Z3092⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4550 u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨Z2661,Z6260,Z2661,Z2661⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1228,(R Z4814 u72 72),Z1228,Z1228⟩,⟨Z2048,Z5619,Z2048,Z2048⟩,⟨(R u103 Z2827 103),Z6680,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4274,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z5316 u96 96),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u45 Z2297 45),(R Z5723 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2998 u106 106),(R (R Z7030 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z900,(R Z4469 u96 96),Z900,Z900⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5989,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),(R Z7667 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1040 u92 92),Z4606,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1861,(R Z5516 u112 112),Z1861,Z1861⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1292 93),(R Z4836 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2151 42),Z5648,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6767 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4322,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1477 29),Z5340,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z5752 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3028,Z7266,Z3028,Z3028⟩⟩,⟨⟨Z930,Z4508,Z930,Z930⟩,⟨(R Z1787 u39 39),Z5437,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,(R Z6056 u24 24),Z2575,Z2575⟩,⟨(R (R Z3258 u111 111) u128 128),Z7741,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z1114,(R Z4694 u112 112),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5536 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2744,(R Z6472 u24 24),Z2744,Z2744⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37511 ok37511)
