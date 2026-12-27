import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 8707836070477622345764) (lf 57349)) (node (lf 1035927981061849222) (lf 1008916278633300040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931077) (lf 1080959575597252654) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 138003205521488) (lf 7986798631) (lf 7986798631))) (node (node (lf 4899282953) (lf 3162467) (lf 9076861034940148318264) (lf 4899282953)) (node (lf 97318524510375) (lf 1080958476085461008) (lf 97318524510375) (lf 97318524510375)) (node (lf 1958031) (lf 13422362688) (lf 1958031) (lf 1958031)) (node (lf 139104396091565) (lf 8560036922513145774088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 10939269136) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 8265060165114212745244) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 1130485978969063432) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 828739302619283468) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 918828892922937388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 13422362664) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1130511269615927332) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 8707908119275567382548) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1071947978161913894) (lf 1335443)) (node (lf 3020251147) (lf 1144026463994478659) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 9372026949020989390894) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 1130534363923857512) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740152582155) (lf 3244399) (lf 140751984590928) (lf 24740152582155)) (node (lf 8781505959233624260750) (lf 117653516058640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 17046683712) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 9076626821371245559816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 774708756574732316) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 1130533257969762312) (lf 778267) (lf 778267)) (node (lf 2023543) (lf 9076870017950147264524) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 963865988708352046) (lf 14966579351) (lf 14966579351)) (node (lf 8389107757) (lf 17046683688) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1130522264866586662) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 828744800177422358) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 140750643134532) (lf 13221568645)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 112162266251316) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 630578719991365640) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3228023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 16912449552) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449541) (lf 9372081006510169096264) (lf 16443449541) (lf 16443449541)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 89620801388574) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1130538755796418572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280234678) (lf 96766553358350) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 963864884029161516) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 138003206242392) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 140753327489132) (lf 10134560903)) (node (lf 130304812916909) (lf 1144001175226662928) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 1135007169977516086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 6789077433839769534472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 8855220867485170778140) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996333166656897046) (lf 9372026971011221946454) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419363505) (lf 792723703766220812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155861) (lf 10939269160) (lf 5973155861) (lf 5973155861)) (node (lf 499739) (lf 11677319208) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 1130534358286712852) (lf 14832738461) (lf 14832738461)) (node (lf 141304224653501) (lf 792723704303091732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1026919682161262724) (lf 112155286855744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1130531062167699512) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8560118002699601379364) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 8707908128071660404772) (lf 548871)) (node (lf 57727112241189) (lf 1135017068199903304) (lf 57727112241189) (lf 57727112241189)) (node (lf 1892553) (lf 109962840309806) (lf 1892553) (lf 1892553)) (node (lf 15638257831) (lf 138004682096720) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960357789828) (lf 3309923) (lf 1153056756886061112) (lf 109960357789828)) (node (lf 97318524477583) (lf 819750793317302288) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388905489) (lf 1135019264605519936) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 828759097586679816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 112155286855696) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8855401011470265925660) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 1130494775062216712) (lf 14564384969) (lf 14564384969)) (node (lf 68727329415221) (lf 1153022669072302092) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12684861589) (lf 1080958479508570156) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 1008918473160097832) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1044925283906158628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 7231862349700968775702) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1153049059096592422) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 14362001443) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 7527091336166825705524) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960214593576) (lf 1130534364192292972) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42333143965709) (lf 3375473) (lf 1099008059235991632) (lf 42333143965709)) (node (lf 16107577518) (lf 139646432968720) (lf 16107577518) (lf 16107577518)) (node (lf 1990867) (lf 112163608428616) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 8560172030501967134728) (lf 16175194347) (lf 16175194347))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 7896017198347805163550) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 140754333794312) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15100797085) (lf 11677491246) (lf 15100797085) (lf 15100797085)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 1130534359494672422) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1153022669743390742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 130853695766608) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 16912769148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 9371909858729212428340) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 792711608869699592) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707908) (lf 3342711) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832672917) (lf 9298122895628379537484) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946281) (lf 1153052355618258952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851410) (lf 963859941058854942) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953542185) (lf 117658348077086) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 96767426281486) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 828740402130911246) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 100060054945846) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1144008871808335916) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 138004548419692) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 828759099465728036) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 882806687403638840) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 4295294992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 7896125297933001785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 6125057697579801018376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 10939293712) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 98966515908636) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054551) (lf 9298240000213807661152) (lf 14967054551) (lf 14967054551)) (node (lf 141303419314353) (lf 7969732107153134878732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1261056277933637640) (lf 117658683621416) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1007679) (lf 900819985864507432) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 137998776270870) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 8707601874500905631764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724199943) (lf 131948912050211) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512800755778) (lf 138550008840236) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676933) (lf 1130538758749208632) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 828759099599945766) (lf 1138821)) (node (lf 31338833158153) (lf 1008918477656555596) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761415) (lf 9298077843139431333934) (lf 1761415) (lf 1761415)) (node (lf 2023655) (lf 1044953871208480856) (lf 2023655) (lf 2023655))) (node (node (lf 1006739467) (lf 3260777) (lf 140750642348100) (lf 1006739467)) (node (lf 131403519221903) (lf 98960341893136) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 14362001472) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1044931879700856840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 131952334995472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1130504670667014152) (lf 778333) (lf 778333)) (node (lf 16980549875) (lf 1107962482066587660) (lf 16980549875) (lf 16980549875))) (node (node (lf 121506572181645) (lf 1135001675037114412) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 14362001448) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 1130537657895387172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1157564759124345056) (lf 8781388851895389683734) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 972878686393663544) (lf 2483134469)) (node (lf 11745452171) (lf 1144031964036055126) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 918833285130879028) (lf 15638012101) (lf 15638012101)) (node (lf 131957033582820) (lf 140754334613612) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 1153049062452035672) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 1080976068271767568) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 117661166649416) (lf 16309182611) (lf 16309182611)) (node (lf 17114734831) (lf 1044909887320621064) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838725143) (lf 10469269532) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 918821190502973470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 138000521592844) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 738668409583337486) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033680028) (lf 819754099167117364) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 101166882185272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 140747555340310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1062968271127281752) (lf 1105927)) (node (lf 130304007577771) (lf 1144052854756982908) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162635) (lf 9298239976024551850036) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930667) (lf 5534689829625983565832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854691476) (lf 9371954907919625748556) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1657386792662171752) (lf 7969633027961332547596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675913) (lf 10940039198) (lf 1543675913) (lf 1543675913)) (node (lf 12416630964) (lf 9372026940224896368670) (lf 12416630964) (lf 12416630964)) (node (lf 1843421) (lf 140754333843470) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 1107963581578215438) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 1080963977066709046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 7896125292435443646508) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 135251742646390) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 1044931881579905060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1153029269094957112) (lf 1368199)) (node (lf 8707709974640019669132) (lf 123151745089552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9298077847537477845046) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873069) (lf 7969732104954111623176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 89620666875920) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 963856087936139292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650899) (lf 139654083887216) (lf 16577650899) (lf 16577650899)) (node (lf 1990771) (lf 9076536751577721241612) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 138549404860456) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 109955995140136) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 140747891458070) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227999) (lf 140749300727828) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88859811120682653817520134) (lf 1335360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512599404548) (lf 819750793988456494) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1130522266879852612) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 972867685371740196) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 8560118003799113007142) (lf 1204359)) (node (lf 10920724715757726105608) (lf 13690830915) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852101) (lf 117659421818926) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 1130537661385048152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3195245) (lf 9076861041537218084932) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1135006070465789968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078755400) (lf 15033172032) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 828737103596027912) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931262867980292) (lf 138546787147792) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091735) (lf 900806791724859422) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 972862740790706184) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 8781623033578455236620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399830) (lf 95668450885678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 1135030259721961512) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 138000521805862) (lf 17248821469) (lf 17248821469)) (node (lf 141304291786976) (lf 96767090229270) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 140749837828152) (lf 4630814725)) (node (lf 24741897609229) (lf 15033172035) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 1144013269854847028) (lf 15638012041) (lf 15638012041)) (node (lf 131957033566408) (lf 140754334679156) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 95118293049477) (lf 3277173) (lf 9076861061328427384936) (lf 95118293049477)) (node (lf 16308953267) (lf 14362001424) (lf 16308953267) (lf 16308953267)) (node (lf 16443400389) (lf 131954818023496) (lf 16443400389) (lf 16443400389)) (node (lf 140203773485231) (lf 140746615816200) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532435) (lf 89620801191966) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1134993975837982750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130511268005314572) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 8781388847497343172622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 918833290969448500) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 7896026213243641315372) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 138001864065092) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 792724804888477732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1071984266475061352) (lf 1543626759)) (node (lf 103915728511141) (lf 1144000075715018768) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 918834384642506806) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930661) (lf 7969660047360073564168) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448981879765196810) (lf 3506557) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 99517816152213) (lf 8264916049926136627228) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 139651667968076) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 6051207673089068548108) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972877321) (lf 94560953106467) (lf 5972877321) (lf 5972877321)) (node (lf 1515700) (lf 918828887084204072) (lf 1515700) (lf 1515700)) (node (lf 1810637) (lf 96767426330644) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 6789077440436839301140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436549) (lf 1135007169977540662) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 8855401020266358947884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 17181925552) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 140749300858916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 140749837041720) (lf 1140924421)) (node (lf 61026049810471) (lf 783720896249823248) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958091) (lf 131953610063926) (lf 1958091) (lf 1958091)) (node (lf 139104396091621) (lf 792724803009429512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023080250851340) (lf 95668450738192) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 7896107269240841109532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 138004682096667) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 96766419140620) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 918844280247222312) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 96768030367780) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 7969876226739257507860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005338427527) (lf 139648916504640) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369576645) (lf 9371765740242601426990) (lf 15369576645) (lf 15369576645)) (node (lf 7986815079) (lf 140750642249755) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1098968476817162276) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 8781623046772594769956) (lf 286725)) (node (lf 8486322024707295297670) (lf 13422362659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 11677466670) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 127553751547984) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 1153051259327840312) (lf 79791760605864921497911300)) (node (lf 97318524510351) (lf 11543085072) (lf 97318524510351) (lf 97318524510351)) (node (lf 130856783528078) (lf 963882476215304256) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057627309) (lf 8707610875103090622472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570224147) (lf 4496818192) (lf 5570224147) (lf 5570224147)) (node (lf 65424767508503) (lf 112160655638556) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 738675560167014408) (lf 6510288969) (lf 6510288969)) (node (lf 16309182643) (lf 8560117989505461846028) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 963864884028997667) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 1135017065582231592) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 90170356006948) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 9076861015148939018260) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 729663413244969092) (lf 3359035) (lf 8560262118987189125158) (lf 729663413244969092)) (node (lf 7181017131) (lf 1008923975214694486) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1130537662458789992) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957888523) (lf 3285391) (lf 1062977062656868432) (lf 24740957888523)) (node (lf 132503030849709) (lf 131948912050192) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 1144052852273938496) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834670) (lf 1153022668803866632) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 6051198666989325418510) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12819095695) (lf 1080959579020197934) (lf 12819095695) (lf 12819095695)) (node (lf 8389107741) (lf 7895990184446622285868) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7969822184643240591382) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 118759067680848) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 1135039055815114819) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679563) (lf 9298077846437966217268) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 17046683664) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564237461) (lf 8265105227498765598796) (lf 14564237461) (lf 14564237461)) (node (lf 17114718383) (lf 1153049057083326472) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145159) (lf 86865915412510) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558569) (lf 112160789856286) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 140754333827084) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 972874286065451022) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 1135006070465912884) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1008900880973955116) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 127555161251944) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 140753461706862) (lf 11208302727)) (node (lf 130304007577741) (lf 94560953106448) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1144014369366474806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 675614716265152520) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 134702859493557) (lf 95667980976156) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 138552827412566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 6789140486433576091660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155849) (lf 109962102112296) (lf 5973155849) (lf 5973155849)) (node (lf 1007677) (lf 900818886352863272) (lf 1007677) (lf 1007677)) (node (lf 16980353181) (lf 1130537656821645332) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 7231862348601457147924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 117658683621440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9298167914032467279916) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1153022670682914852) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 1153049058962374692) (lf 548883)) (node (lf 31338833174537) (lf 1135017065582231619) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646727) (lf 7896125293534955274286) (lf 1646727) (lf 1646727)) (node (lf 16577847527) (lf 138005084799056) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3178857) (lf 972885277557784644) (lf 109960357789828)) (node (lf 131403519221927) (lf 918829986595848208) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 1144026463994478656) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 882802293115224072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 117658683621392) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509769) (lf 96767426232328) (lf 123709622509769) (lf 123709622509769)) (node (lf 1675407238955417652) (lf 7969876222341210996748) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 12684861581) (lf 1080958476085649452) (lf 12684861581) (lf 12684861581)) (node (lf 2056347) (lf 1080976068271767592) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 1130531060825522212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 738672807629848598) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 9076861025044543668262) (lf 2483101701)) (node (lf 11745468587) (lf 14362632278) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 8855256909476329340980) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 1130537662727225452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 3408241) (lf 1108015258624950352) (lf 42334217707533)) (node (lf 16107577516) (lf 918844280247222288) (lf 16107577516) (lf 16107577516)) (node (lf 1728659) (lf 9298077857433082495048) (lf 1728659) (lf 1728659)) (node (lf 132507192090799) (lf 8707745983091911983112) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 98966650126366) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 1130484879725854732) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390102) (lf 792723703900438542) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1294492) (lf 1135002774548742190) (lf 1294492) (lf 1294492)) (node (lf 12684992669) (lf 810742495222071340) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 1130538757541249062) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1153029266813255702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 135251742343248) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 16912449603) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663115) (lf 123157382692916) (lf 1663115) (lf 1663115)) (node (lf 15772246187) (lf 6789041405042750504968) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 774704900767809564) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 9371909871923351961676) (lf 16443285653) (lf 16443285653)) (node (lf 62129856946257) (lf 6051171644292049518604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870385950048390) (lf 963857187447791646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 9371909846634584522782) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1130511268139532302) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1153022669206519822) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 918834390481076278) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 138004682637422) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 882802294994272292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171591) (lf 3391835) (lf 7969876246530466807864) (lf 1171591)) (node (lf 8707709976289488486564) (lf 109955994943504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 792723703497785352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 109962102112323) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 7527091322972686172188) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577667287) (lf 138553498501216) (lf 16577667287) (lf 16577667287)) (node (lf 1153054011731837160) (lf 8560027917512914272268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1261056277933621256) (lf 131952334995496) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 417835) (lf 1080963973643681832) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1130522263792844822) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1153011674492731412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628540203047) (lf 131952334995520) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 139649520484396) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 140749836845083) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 8707745998485074772004) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 972874287676063782) (lf 1204357)) (node (lf 57728185999397) (lf 1080976071694614604) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892487) (lf 9371864819434403758126) (lf 1892487) (lf 1892487)) (node (lf 16577781927) (lf 1130531064315183192) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3309929) (lf 8560262135479863541828) (lf 9597722763)) (node (lf 131403384971407) (lf 963869282075574288) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 1135024762163740736) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 1062946278210371592) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 1335312) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 1130511267736879112) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 140746884251660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 1144008874291871788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1144031961552699432) (lf 4362575917) (lf 4362575917)) (node (lf 15101321433) (lf 1130538757407031332) (lf 15101321433) (lf 15101321433)) (node (lf 141304291885296) (lf 9076536757075279380502) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 1044936280431722552) (lf 4630618117)) (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 1080962874132135988) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110461640) (lf 1130537662861443182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 3178869) (lf 9076861052532334362712) (lf 95118293049483)) (node (lf 12148170899) (lf 13690830864) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 9371909869724328706120) (lf 14564352197) (lf 14564352197)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1008893184392560670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 828739301008433164) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 7969732108252646506510) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1835166) (lf 819754092724666420) (lf 1835166) (lf 1835166)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 101166881923128) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1153040261929697302) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1071975470382039128) (lf 1006706695)) (node (lf 95119232770189) (lf 85764591550480) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 138550545711156) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 792714907404632072) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 10469310492) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070428668052) (lf 131955086458956) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1657386792662171728) (lf 9076437672385918910476) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825393685) (lf 10603749406) (lf 3825393685) (lf 3825393685)) (node (lf 12416630964) (lf 138549069316126) (lf 12416630964) (lf 12416630964)) (node (lf 15101305037) (lf 738675560972320788) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 8707908115977032499214) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 12215148598) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019320927797406) (lf 8265060173910305767468) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852630117) (lf 138005219508342) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 1071953479344177188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3375457) (lf 972878680488017976) (lf 1122313)) (node (lf 8707709976289488437388) (lf 131948911853584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 117659958689846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 89620801110032) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 10469507100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 9372081028500401651824) (lf 14430134423) (lf 14430134423)) (node (lf 7986913395) (lf 1153011673955860492) (lf 7986913395) (lf 7986913395))) (node (node (lf 221195) (lf 139648916504616) (lf 221195) (lf 221195)) (node (lf 1548459) (lf 123151745286184) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 140754333909014) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 828743700665794580) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88859811120685952352403462) (lf 548928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758963909) (lf 8264961095818015064110) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 1044925280483409956) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 9076626837863919976486) (lf 1335431)) (node (lf 10920940896786378440712) (lf 1135019267223158860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 9371909855430677545006) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 1130538760896692312) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13624270987) (lf 3244397) (lf 1153051260133146692) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 100059853537296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632368042000) (lf 1135030259721961536) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856929839) (lf 7969822176946659196936) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626131) (lf 139648916504592) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 10603528222) (lf 135802505339063) (lf 135802505339063)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323)) (node (lf 16980549813) (lf 8707908114877520871436) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399822) (lf 95662008434734) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 1144037459110920232) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 1130504672680280102) (lf 17248821465) (lf 17248821465)) (node (lf 141304157569248) (lf 972874286602321942) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 107763951337540) (lf 9463472261)) (node (lf 59926403964965) (lf 1135030262339436640) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 109963242962996) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 3309941) (lf 9076870070726705397868) (lf 112710479093893)) (node (lf 16308920467) (lf 15033171984) (lf 16308920467) (lf 16308920467)) (node (lf 14161584277) (lf 9298239987019668127816) (lf 14161584277) (lf 14161584277)) (node (lf 16040943791) (lf 8560262102494514708488) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 7896107270340352737310) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 137998105182220) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 1153011674090078222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 11812429904) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 140753059053672) (lf 2617368583)) (node (lf 97318390243469) (lf 86864103194640) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 1008906378532094006) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 1153002877594271752) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9961448981879765196806) (lf 3539325) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 94568469331996) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254355) (lf 8855446079352376918102) (lf 65426915254355) (lf 65426915254355)) (node (lf 132507192107185) (lf 6789077436038792790028) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5973155863) (lf 94568939094056) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 1008900880973791272) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 1130504671472320532) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 675621313334919188) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502000967812) (lf 1144014371850010678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028284) (lf 117659287601196) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 1130511270958104632) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 7231952429390097743908) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751602697) (lf 3490145) (lf 8560262128882793775160) (lf 2751602697)) (node (lf 61026049777679) (lf 819749693805658128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663119) (lf 138550679928886) (lf 1663119) (lf 1663119)) (node (lf 132507057823949) (lf 6789149491433807593480) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023080250851336) (lf 98960543219728) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 17181925403) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 972874285931233292) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 94568939257900) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 963880277192015912) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 138000521789476) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 972858889278717972) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875298439) (lf 139646432993344) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490495621) (lf 918829986595995694) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 140750642700356) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1107975676206120996) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 9076770951952484466724) (lf 548869)) (node (lf 31338833174565) (lf 13423108168) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649892996) (lf 1144009971319963694) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 138004279394384) (lf 16577798375) (lf 16577798375))) (node (node (lf 9195012228) (lf 3228003) (lf 1153052358839484472) (lf 9195012228)) (node (lf 131403519221931) (lf 1135001672419213328) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750395977) (lf 1008918473160097856) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 8781397851398063046664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 109955995164688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 9298077833243826683932) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346977352) (lf 1130493675550572552) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 963864889196724268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 1144024264971190312) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 137999715794980) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 792723704437309462) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8707908129171172032550) (lf 1089541)) (node (lf 3154468875) (lf 1080981565829988387) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 139649654702126) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 1130538761970434152) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740152582149) (lf 3309935) (lf 140753058463824) (lf 24740152582149)) (node (lf 11879694508) (lf 524304) (lf 11879694508) (lf 11879694508)) (node (lf 12470512451469747699730) (lf 8265060189303468556360) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13503521126143666995246) (lf 882780299124572168) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147990677) (lf 89620667170844) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 7895990176750040891422) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 1130537656016338952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260727) (lf 6051207674188580175886) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14966841503) (lf 1080959575597277230) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 8560117995003019984918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 127555160834128) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 1144046257687216240) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 8265105214304626065460) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9076428662987640897544) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3277175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 1144052852273938448) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449493) (lf 8855401037858544992332) (lf 16443449493) (lf 16443449493)) (node (lf 9372026984762366017710) (lf 9076861008551869251592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 900809546275553310) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543159) (lf 9298077834343338311710) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741)) (node (lf 1144050110474928310) (lf 1044931880103510030) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1400995) (lf 1144013272338382900) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 1080958476085624876) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 138004279984232) (lf 1990819) (lf 1990819)) (node (lf 3211535) (lf 8707610890496253411364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3211609) (lf 140753864360052) (lf 1122439)) (node (lf 130304812884133) (lf 98959536488464) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 109963377180726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 7969669054559328321544) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911367) (lf 3506559) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 9371729701549977747484) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822102) (lf 139652339056726) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507057856689) (lf 7231862344203410636812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261038683465875464) (lf 112155286634531) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516139) (lf 963869282075574312) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 140754333892628) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 738671708118220820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 117653516083264) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 9371954890327439704108) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 882795692287361060) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 9076861023945032040484) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 963882476215304227) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909065) (lf 8265060175009817395246) (lf 15503909065) (lf 15503909065)) (node (lf 1958119) (lf 138005219033168) (lf 1958119) (lf 1958119))) (node (node (lf 13422895238) (lf 3211625) (lf 1044942872669454404) (lf 13422895238)) (node (lf 105015240155279) (lf 11677319184) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395921) (lf 1008923970718318656) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 96766150705160) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 117653516083216) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9371909845535072895004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 138000521560072) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279156) (lf 972854491232206860) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14832345229) (lf 11544059948) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150015983770) (lf 13690830888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358904033) (lf 7969732112650693017622) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 882806693846089784) (lf 4630585349)) (node (lf 11611234443) (lf 14362001475) (lf 11611234443) (lf 11611234443)) (node (lf 12101460473106039078920) (lf 100067638165556) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132506789388489) (lf 1108015261108060268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143932933) (lf 3441009) (lf 140753326932048) (lf 42333143932933)) (node (lf 1466419) (lf 1080973869248479248) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 1153029265873731592) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563219) (lf 963856087936163868) (lf 2080563219) (lf 2080563219)) (node (lf 135801968320663) (lf 7896026205547059920926) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 6789140487533087719438) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15033680028) (lf 1144009973803499566) (lf 15033680028) (lf 15033680028)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 876611) (lf 140754334040102) (lf 876611) (lf 876611)) (node (lf 3416479) (lf 972859988790345750) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 17181311056) (lf 13221798021)) (node (lf 97318390292645) (lf 17046986878) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9076437670186895654920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204107) (lf 3187075) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 900805692213231644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691524) (lf 8855446073854818779212) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856913489) (lf 792711609138135052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851398) (lf 1008895937332641822) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 1130531059349127182) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 972855590743834638) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 134152231018612) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 96768029753380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 112155286634512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 8855355989767643299894) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 6789140484234552836104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 112161125400643) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384919) (lf 139653010145376) (lf 14564384919) (lf 14564384919)) (node (lf 1085498367919587504) (lf 8707601870102859120652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 237595) (lf 1335336) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 12214255656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 828759098391986196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 131948912074816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 7896017207143898185774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 140754334187576) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8781532974780047196196) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1044931881714122790) (lf 1335429)) (node (lf 57727112224777) (lf 1080976068271767619) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200129670) (lf 8265105211006091182126) (lf 126458200129670) (lf 126458200129670)) (node (lf 1892519) (lf 1130533263338471512) (lf 1892519) (lf 1892519))) (node (node (lf 11476770955) (lf 3342697) (lf 8707836088069808390212) (lf 11476770955)) (node (lf 131403384938639) (lf 1080962874132037648) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843385361) (lf 1144031961552699456) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 140749300629512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 548880) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 139648446742556) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 85221278613512) (lf 761931) (lf 761931)) (node (lf 16443662517) (lf 8560262104693537964044) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 1144008871808360492) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 1080987063388209192) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 140754334023716) (lf 17248821471) (lf 17248821471)) (node (lf 141304291885280) (lf 6789149499130388987926) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1062950678941237304) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 15033172003) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 12080119860) (lf 15638143177) (lf 15638143177)) (node (lf 128108541542600) (lf 1130538762373087342) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 3195253) (lf 8781713156148537688168) (lf 112710479093899)) (node (lf 16308936883) (lf 1135019264605519888) (lf 16308936883) (lf 16308936883)) (node (lf 16443449555) (lf 123158724870216) (lf 16443449555) (lf 16443449555)) (node (lf 16175194287) (lf 1071931485487497224) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447049751) (lf 10469531676) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1080950779504230430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 828739305504964620) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 8560027918612425900046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1835164) (lf 98966985769012) (lf 1835164) (lf 1835164)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 138001058758712) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1153049058022850582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 140751985311832) (lf 1543577607)) (node (lf 130303739125925) (lf 783712100156669968) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132727140421) (lf 139650057355316) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792478797) (lf 6789068426640514777096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961376916589078724614) (lf 3416479) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740181) (lf 7527046286976412385308) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269451923604) (lf 9298239989218691383372) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1657386792662138960) (lf 6051198665889813790732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5972877333) (lf 1134996726899245086) (lf 5972877333) (lf 5972877333)) (node (lf 12416630964) (lf 139648580960286) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 1130493676355878932) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 9076861011850404134926) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 12214362166) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 17181311003) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 1098975077108449316) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1140924423) (lf 3408225) (lf 1044936275599687736) (lf 1140924423)) (node (lf 1433647) (lf 327696) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 123157516910646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 10939072528) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 1144000075715313692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 139654889193596) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679219) (lf 8707610877302113878028) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286299) (lf 810742501865848876) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 131948912050216) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 747687708499165220) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 7969822183543728963604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100617059360903) (lf 138549404860480) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 100067235512366) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1062939679261327396) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1153022670817132582) (lf 1204363)) (node (lf 1400875) (lf 1135019264605519939) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 140754334449752) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 1044953867785797712) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 918834384642424848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 16107044928) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574767) (lf 8560117987306438590472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312403) (lf 139646432993296) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 774706001621647390) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 1044920334828765192) (lf 778315) (lf 778315)) (node (lf 16443547829) (lf 9076861010750892507148) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546511) (lf 900815593925050414) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 16107044904) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 1130511269750145062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1107982275423682582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 972885283463430212) (lf 10000343173)) (node (lf 59926403964941) (lf 16107462768) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 7896125296833490157620) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 792710509358055432) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 3162487) (lf 9076897092324469669996) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 16107044880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482329) (lf 138551887888456) (lf 16443482329) (lf 16443482329)) (node (lf 17114718439) (lf 8707836055084459556872) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 109961766567966) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365782) (lf 1153012773601722382) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 352291) (lf 963869282075697204) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 16845766736) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7231871364596804927524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 1071986465498316908) (lf 2617434119)) (node (lf 130304007577765) (lf 819741997224149008) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1080963973643763766) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 6051207670890045292552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 783712101364776988) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 123159664394326) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363561) (lf 7969669056758351577100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825377289) (lf 95668450738216) (lf 3825377289) (lf 3825377289)) (node (lf 499763) (lf 11543085096) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 137998642053140) (lf 1810589) (lf 1810589)) (node (lf 114852565098911132447113276) (lf 7969669061156398088212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 109955995164736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223028280) (lf 9371909854331165917228) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 138001057972280) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 828752496758816804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 1153040264211398712) (lf 4899086345)) (node (lf 11142112669538808283150) (lf 94562295316496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1958111) (lf 139650191573046) (lf 1958111) (lf 1958111)) (node (lf 132507057823917) (lf 747672310303211528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250834952) (lf 100066497314832) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772796967) (lf 9371846795140289593372) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 1130480481410842632) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 140749300662284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 94562496806956) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 1008916274136809512) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130504672546062372) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887615) (lf 1062930883168305172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1035927981531652258) (lf 918844280247222307) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907571875973) (lf 963865983540789294) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 140754334285892) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 140748494864420) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 1153040262869221412) (lf 90119)) (node (lf 22542605918217) (lf 13422362691) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761481) (lf 7896107279136445759534) (lf 1761481) (lf 1761481)) (node (lf 1908967) (lf 138004547862608) (lf 1908967) (lf 1908967))) (node (node (lf 109960357789828) (lf 3260771) (lf 1153055657374416952) (lf 109960357789828)) (node (lf 105015240155303) (lf 1144008871808172048) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 13690830912) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 1153012773199069192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 112161125400592) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 8265105201110486532124) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272279) (lf 747682759421771784) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 8781478918390379118604) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 1008900885470511148) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 963882476215304232) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1130522264732368932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 6789140491931134230550) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3473723) (lf 8781695105466144456742) (lf 872488965)) (node (lf 7181033515) (lf 1080981569252753494) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 819754092523339828) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960348811304) (lf 140754334580840) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 24740957921293) (lf 3342703) (lf 1071986461069115472) (lf 24740957921293)) (node (lf 131953275027628) (lf 138546787123216) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761491) (lf 8855355999663247949896) (lf 1761491) (lf 1761491)) (node (lf 13503584176538450182190) (lf 7969876220142187741192) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12147925125) (lf 85766403784732) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 1153003977508569102) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8191210140077751713934) (lf 11678277678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 95669054717996) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 1130533259983028262) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 9076626829067826954262) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 129754184122448) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 1144046255204073539) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 117659824472116) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1152998479547695112) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 3309943) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 7895918118056491204636) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482309) (lf 117661435084876) (lf 16443482309) (lf 16443482309)) (node (lf 1974385) (lf 1153051256106614792) (lf 1974385) (lf 1974385))) (node (node (lf 963857191810515078) (lf 918823944785068062) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 8855401012569777553438) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1130493675953225742) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 140749300678670) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 100066497396790) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 11543248940) (lf 12819292335) (lf 12819292335)) (node (lf 1089999768121016482) (lf 129754184507500) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3244303) (lf 1153012775078117412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 140753998577782) (lf 10134610055)) (node (lf 130303739076749) (lf 100059182333968) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 9371846809433940754486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 1153003977105915912) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 7896017197248293535772) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384979) (lf 131956428636256) (lf 14564384979) (lf 14564384979)) (node (lf 141303419347121) (lf 738667310071709708) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261056277933637652) (lf 112161125400616) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516123) (lf 12080021544) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 96767426347030) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 8560027921910960783380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 123156241842240) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7969876235535350530084) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1153051257985663012) (lf 1106053)) (node (lf 57727112241161) (lf 963882476215304259) (lf 57727112241161) (lf 57727112241161)) (node (lf 1892567) (lf 112161863598126) (lf 1892567) (lf 1892567)) (node (lf 16040911015) (lf 17181925456) (lf 16040911015) (lf 16040911015))) (node (node (lf 13422895236) (lf 3228009) (lf 1062957271447371844) (lf 13422895236)) (node (lf 131404458762415) (lf 1144009971319816208) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1080981565829988416) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 972874285662797832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 123156241842192) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9371954881531346681884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 828747552714588168) (lf 123159866687688) (lf 123159866687688)) (node (lf 1675407238955302964) (lf 1062926485121794060) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 14832607389) (lf 11543273516) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 1135019264605519912) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 1130534359360454692) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224686305) (lf 8560027923010472411158) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 101166881570872) (lf 1409392645)) (node (lf 15772000427) (lf 1135024764781297750) (lf 15772000427) (lf 15772000427)) (node (lf 14564270277) (lf 9297978767246163886132) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 1130538762238869612) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3457393) (lf 8707908156658962727000) (lf 42334217805837)) (node (lf 3691421747) (lf 13422362640) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 972852292208951304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 1080953531236483100) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 100066161770526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 96767426265100) (lf 1810587) (lf 1810587)) (node (lf 13798700558169410289718) (lf 7231862345302922264590) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15033680028) (lf 1144009971319988270) (lf 15033680028) (lf 15033680028)) (node (lf 16980091037) (lf 7896017206044386557996) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 101166881374235) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 1062931982679932950) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 1044953872617767000) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 17046683715) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 131953475846196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1152999579059339272) (lf 1941613) (lf 1941613))) (node (node (lf 25839664226315) (lf 3219847) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 918820090991149084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679371776148) (lf 123158993305676) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129722695761) (lf 6789041407241773760524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551422750854) (lf 1080953531370700830) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543145) (lf 131951999451166) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 1130533258372415502) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1062927584633421838) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 109962706092076) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 138005085290612) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 972874287541846052) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1237127) (lf 3539291) (lf 8707746009480191049784) (lf 1237127)) (node (lf 8707709976289488486540) (lf 117653515862032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 112162400469046) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 738665111048454152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 1335363) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 918820090991345692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 138554572243056) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011731837104) (lf 8781388846397831544844) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253979) (lf 548904) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1135007169977434152) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 972874286468104212) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 524323) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 98967723868206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 138001863278660) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 9076680879959936892964) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 140749300875302) (lf 1138823)) (node (lf 57728185999369) (lf 13691543628) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130534362850115672) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3178861) (lf 1153040265016705092) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 12080021520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 1080987063388209216) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 7231952413996934955016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3557007381) (lf 138549404860432) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091751) (lf 9372080982320913285148) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 137997836746760) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 8707836057283482812428) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551816850382935736334) (lf 819750800632234030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 15033172008) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 96768164585510) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345056) (lf 828759098526203926) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1071957878195994680) (lf 4630683653)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 1135006070465888308) (lf 14564270217) (lf 14564270217)) (node (lf 131957033582792) (lf 140754334629998) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552835723) (lf 3228021) (lf 9003074085033454960744) (lf 112711552835723)) (node (lf 12282388627) (lf 1144026463994478608) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 9371954905720602493000) (lf 14564352149) (lf 14564352149)) (node (lf 17114718443) (lf 1107960283043332104) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488019) (lf 1144003926019784732) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 10603724830) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130504670935449612) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 8707601871202370748430) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1335331) (lf 98960543318068) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 107763951951940) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 9076861016248450646038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 1062977067220303976) (lf 2617319431)) (node (lf 130303739125901) (lf 10469212176) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 900819985864589366) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 666607517010395144) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 7895981168451274506268) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854576788) (lf 138552156323916) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1657386792527921232) (lf 1153002877862707212) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3825393673) (lf 1144003926154002462) (lf 3825393673) (lf 3825393673)) (node (lf 1515702) (lf 900814488306286632) (lf 1515702) (lf 1515702)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 792716007721582612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565637) (lf 1135007172595253302) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 17181311131) (lf 7315693605) (lf 7315693605)) (node (lf 3424531) (lf 1107982276363206692) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2751537159) (lf 3440993) (lf 1062950674377605176) (lf 2751537159)) (node (lf 25841409253391) (lf 138546786926608) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097415308) (lf 9371954895824997842998) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 1153011673687425032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1224988445433233416) (lf 94568939094032) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 7527172387765978988572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 137997836312584) (lf 16577650839) (lf 16577650839)) (node (lf 7986896947) (lf 828759097855115276) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302683) (lf 810742495423397932) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 524328) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 1130494776941264932) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902398014) (lf 1153022669609173012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875364007) (lf 138546787147840) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9297978763947629002798) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1071946878650286116) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1062940778772955174) (lf 1335435)) (node (lf 3154485291) (lf 1144026466477916236) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 131953073193006) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 1130533264412213352) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 3211631) (lf 1062968266563715152) (lf 1155085)) (node (lf 8781505959783715618958) (lf 12214255632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078722576) (lf 16912449600) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826438324271) (lf 8707691939896383438856) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 89620666974236) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007711) (lf 1130531058946473992) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980596) (lf 1153051256375050252) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095703) (lf 918829992434565166) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 16912449576) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 137999850012710) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 140749300744214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1044942877501489220) (lf 11074084997)) (node (lf 59927477723173) (lf 16107044931) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 6789032397843495747592) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552966797) (lf 3211639) (lf 1153056760375722092) (lf 112711552966797)) (node (lf 1482805) (lf 1135039055815114768) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 139651399532616) (lf 14832836757) (lf 14832836757)) (node (lf 140203773452463) (lf 1153040260990173192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 7896125284738862252062) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365750) (lf 828759097989333006) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 918828887084367916) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 118759068229720) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 747687703466000420) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1108015262517346412) (lf 9597689991)) (node (lf 103915728511117) (lf 10603446288) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 12214337590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 792716006916276232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 7895990175650529263644) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 131955757547606) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192074417) (lf 6125057699778824273932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972860937) (lf 100066497314856) (lf 5972860937) (lf 5972860937)) (node (lf 499755) (lf 1008901980485435432) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 1130533258775068692) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 1153003977911222292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1026915284114751620) (lf 112161125400640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 8855446056262632734764) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 1130522266074546232) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 7969822192339821985828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 1153049060304551992) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 918828887084204048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1826959) (lf 963880277192015936) (lf 1826959) (lf 1826959)) (node (lf 139104396091597) (lf 7969741112153366380552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 100060054863888) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7896125283639350624284) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1130481580922486792) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478020865789331144716) (lf 900814494413422636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 1080973869248479272) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 882795697320525860) (lf 2089183) (lf 2089183)) (node (lf 140204310388927) (lf 1153040261795479572) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035923583015338118) (lf 963880277192015939) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369609413) (lf 1008901980485582894) (lf 15369609413) (lf 15369609413)) (node (lf 7449927719) (lf 118757658394704) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 8560262117887677497380) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p32928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d291fc3e1005a0fba91ad2351fb948f6119838ca47718248c3523989860fbc7f252378386080291ad187246705647c5523182c63f72917cfcd051607fa916c2fb06ad48ae2cd850ea41b4834404522984be093c1c65221a442143a913c15f1ec948464679210a44b21c4403889303e6488e30f82750d8e0aa2910c59b1ff9487e2e086c4a43b067c1c6521b87c217641f7521982c63fc290bc77b1ff9485625384f8a4271be42f685c6a42320ec1f7520f86120be2906c829112a1882905c417085e18942e78fe4a41300ac0138ee6a40f06848ed433790e21eea19ac33506f20cda902c5e10c690be60dd82f8a40700fc900c065011547fe0dd8301041a07c48de86268f8f230c3e351fd89da1052894c00f028d0be62fd805d03e10bd617c837105e922fe03891288e5716c43958883119e22fa8fdc57f0d621e0289ac3cf226947e68fb8c3707422eaa8fbc39707220e4c5da414d8076021400b80c48293053400c8148a3eb0d248f851f3838201140ed51f1869e30d234bc10702511a4e34b85b50d2547be2a98476a3db1d242a580ab233619a412491eb91ae204e4588812902b20dc40a51e98be2078a8f3c4bb0a81479604980c0a3c71be42f6871ea3c304dc08682f706a5477e18d8315071947761e3832ea3b7041c0a351d98b6616d436251d7905222520e6c1b9006209040e651d5824a0bca8e9c09301d9474604980c48e8b1d3c3a687948e831d042de8744a093411c82486c92089080e309820291c70c3c4718821919620828e7c4b10aba047426851cd8126030a8e5c4a90e0922d646788b4a3930b5409451c7838a08b401151c5860207c23bec28f0efa1b123fdc7fb1173228c45c51c385620e328e0c1c30c1e171a8dfc8010f6d46f6400888a9ac7379c1638d62a1cf1d2487351bb8b8e1d4437f854091a700343fa88cd0f391eb646987ad10ea162a8dcc39507b146de1cb875687db0f841f651b586022da28d9c1b903991d5e3a48756a3631d241ce87568df71d4437d51af87c2173c20d83eca35b09441c651ab8972150237dc6fb0a8146a62e7841f0c49469e115809901d9469638d87688193160c1e88784818f031c00880c88a2b14542c551a38ab20fcc23851a18e9e15ec39c8782a33f05bc1de812f033145d61da9174a33b1c5c38885c6a3370e84334875aa3330e5c2a38565232f163428ac3db08cf21ec43e883288c7118c28a8466a32b152c32e90e6a3271ebc3f7476b8abe1daa8c8c4490ea615fc35b878506f619323d1c74d0ed21dac37c85e70b8d023e0e0803f0bde0b9c0f0408d811e003c04647a1801a1e8c3d044f5803a025c0a584f50a81463e2c68779231b436443947dd91961f728c5c3cf0f0d46262e881cca30f070c18e8200a30b13ac20a44c78972131c2a05183838618240ff51818e5e168c312517f833a051c087847b08fe15048bec1b30aae06aa8bdc2b9071945e62ac8472a2ef15840d85173833a45cc0765175872e0f6a8b9c01d028d45c61ef8b0322df02ac56d516d820e052a3c3c74f0f0d45ae0e0804d004545a62538540a2cf15642a05165a2c218928b1c6a511162276466889c8f531ea445d51618fee22328afc5f1009a10128aec8711081456e0ce8145003a03b23fbc8cf0fed456637c87428fff0afc1a947ab8f561ffa04ec17b0139455e14382810719455688c83eea247228c43347eba2461faa8a9c55322a3110c2385141a2821faa8a7c699053945363a782030c1e184c3c3514b8d8645128a4c10d0289451e0838144a28b110c241514381d60a728a0c8df10e544fe091811d004544f6075913b84560a7289cc559099d44de892858ca26b1d3c2bf86c30f0944ce0e1861504051f0646187c09137230c44d51318aa611c2897c555075244b63a6876aa257233c41d51298c2a080242ec8df10b9449e3f08874902323544085125a1c621d2891c8df11a1218643e886090bf1e2464f47af8f5e217a890c84110e21ff2432c83b119e219288fc81d11961f8a869c5b121a620e288ec0090002173c1f6911b8c4a446641d88cf1119445e2d890d3112d4456320868e915322a436948dd84560a6231cc5e10e3e16f431746378c6e16cc31c48af8fce2362454c8dd11be22a23d8c7b1115d43fe1cf90fea2270ce4888c3810541443e0e281c707194436115826ea217111c2a051098e9a0eb4345876ca1e71d2487950f5876643d2883c7b10fa203e2882c82d0fc323543f047d3a1ee0f5a3d9c7b30fa5206e46a881aa1cb439436b510382261c1c26851018cbe092287fc54f0cbe1d6a87ec2b121f708ac1d2838ca1f305b42a78182a1ef438c41650f5855e0c3a879c54f0eb143c63fa8801919a2002877d0cf07b92206473883587ae1ed63da88348f3f1e7c44085b0903322c440c50ed84fe22a440bc8df102d43ae0838022a1d3129c26850e78da61d6c872c8ab21c7235446950e182de0edc1ed819b21bf20ac86ec8df0fd5436e47287f390fa1fca86cc8df11b9435e04f826ea1ab0e9413550d3919a2202868c3db219f237446f882aa19b0ed4865c39502da0f6c0538833030a1f9e3d987e6a19303e4863c7e111aa1f321efc3df17aa02a454143df814e02bc55943dd87be0d6c1ee50c582da15241ca81828b2305bc2b483b70331163e2c885110b1d430e1a283b307b9430632683870a81) (ReplayFast.packedGroup 6 0xdc7fb91a8917f08348e28895a37a189217cce6f0c020be410b8fdd1f9a360c6c2820f1f7e01c430a820125123e2c0a892351ec9219e09680d48403070c10081ff0622455a3ddc1c324890be6737860105f2108c7f2842b1fe2130c737860105f210ac7f884170f7613b491047bba4f239ba17cce6f117e3efc02b8601117e3efc2fd889509b20be47f88e6f23ae3d944638f8b09ee01bc7fd918105f6451c7fe8fe51ff2224444988a310e2219c3dd819d1e623b9c0c381b50b0a14127fec60107c2173c0169155235122fe45f82f91fe248cc73743ef87c2173c1f74ff98c023fe4312489585f23fc47378601117e3ff48f08ffb0bf2479c037928922da3efc17d81bb00ae07c44048829112a4a428f3ce6f05f2489c7f851e19ffa22fc19091d71eca01bc8b651d785f23fc40af8e6e9ffb231c7c548c9a20a0f52463c2f91fe2056473748bf85f23fc49188e6e8de313248f342f99f9a39bc3008d851b060be426c84e909d613b47fd8f8b00aa055c7ee86f123023efc0e180710c2a22fc0ff8311062e0a240a89157034e3d940c481aa8de30bec18492671f7d1a6e2fc88c885f339bc463928b118e39bc30082f91f161a6c7fd85f90de23d940148ffca2b306ec13d81ee9ffb18047fd85f924421804217920b1fca3fde44683e10b9e4842378c06f0c0245b417d831d1f7e06ec0f888091052225492786248d370be47c5806f118e3614308921906421d048ac916d0296485c064835323c2166c1d381b485f318047fe8fbf0bf60be47fd929b241d0be67fe8fbf1cde05447b286110c0217ec910842f1fca0f842e7802d23ae18042fd81bb247221044388889100e07bc17c82fb0e821d0c90b86f11fee1a6c2d84ffd9cde231c0e180710c2a105445f842f02a20c7c7f28f6524a23fea463ce6f1fba3ff4028805500a63e2c4638f309ffb18047ee924b1ff617e47fe92990c2a3efc8e2929b901220a444a920b17014a66037924b1ff639bc20a815d085e3d947f29251805a4942925cfcd1cde492c02b805500a63efc7c58f310512080a925c6111cde18040ae81571eca3e2c03788c1020e10bc0a58fe505f60cb41f085cf005a3efc0dd85fb249607c294bc1bb03e1495e0dd85fb24ad48263bd873c9dcf3b9c904929581de020a101c06d03860cb410151818bf606ec0f888091052232644a88c9230148ce9449232a527061c0945291a35218947f28ff98b9a132c7fc528983864a22947c0e300454a2e02b928b03863efa946c1c3065a22fa945c05700aa3efc7c59289863a22fa922c61324894a1e3218540a4d7095c1c652518c0217e42178fe507c2105c935884110e2224c90551d78c02130c9278fe50c460f8401691548f7b1ef48eb86229fe71b0c8c546019fe6180420b9250a3fb01bc8fe44b7896e150223fc47f0a81230603784f70829228631d86a51142230c460872ea50b1564268518f8ace463a941c17d035522664678898a503110c2a0527f8bb21c3293ec195028d1f0e46687c2a4f7230c45052799eca05447c55277833a051a93ac041010d208e46f882306d911de2ac84769ffb3e2c7ee81571cdd18067f9860100ca39bc0378ffd1f15491e3039246a4e70e9417b52718ae61672937c275054949b637c873ca4d7493c91c46019fe61804737926988720232932cff124ca021a933c1c3117d135e01e808689a7134c29484d6a4cb00f40b08f64a4c700f4042525d80760212396c03b010d18067f986010e593ff67fe8fcc8b4f169c2cf925785fe07c292ac04724ad493e26184c5249e3f9291ac2e106b14866277832102914726926818703560d641ab83c905ab0b8416a838ca38b06ec8e250d38c7619aa41dc63b21a50c5618a831b2451180603d807524323fec91a8fbf23923b9c90480ef1f9a3cc47fe8f8b23fa3fc43008803119e20ec0b1815f1fba3d9492c83591fca0ba492a46018c0206ec0f7925d03e13ff60ac8ff1086a3ff431b51c9a46a48646c28d831f9a498c8fe8ff102c6057c7ee8f650086061c083924d06ae0d648e4831905c20e32931cffb1f7e3e2c184815902a2055c7f88f651fba10d40c38b6906b206ac1e482d5067149860c381aaa3fb181c21a91fca4bf0a248c1525d85f609d48ad525788da1012235c46b08d2150290ccff51fe249747fa9218a48f178c92352538af21502925c803119e20ec0ae924aa30b0f841f74ff58c0a10d48c2472d9fe61cb42e48fcd0c0e49643188fe50dca17547fa524f8bb23fe2921c6fd071946b63af879286570c94195838c918f05747b2819d23b51cb67f98a750e5a177c30392429107233c44185b08ec71a34348876323591ea63d48840917b1cbc45988bb919a22f2396c6071fea494c92c8fe5005a495c7fd92351f7e015c1058fdd1f9a1cb492786310bc23fe4379921b108221c445d87ff0e191cb67fd860103760f8417d8ffd0c6216d42f08ff90de6486c42088711112201c46385b103e61cb431d82750ede1b147fb5235a4a63fc430381632469495e7f892571f7e082c92ecfdd02b23e2c92dc32106ad495e30381c324ae080292cc6070862490292bcff1063e48c292ad21b1ff1494e21a92518c6e493e7e68ffd8dd23ff2926c043030e025412780c0a49748e47b252498376015c8e2c6012389491e218862ea48b0c7c10052438c621b8c7fe52418bc6)) (q (ReplayFast.packedGroup 6 0xf723e3c5cb0d9e187a07fd0cf0ef100de046841705f2019421980371e523f0c7de925d1dbe45fc078809121ea00cc07f883d0b0a1f04058817d036903fe7de8edf22fe47b201bc08d0866019421b841705f200dc79a8f331e5e17ec2e780ff1e5a497476590f52256223430f86c70d9a1b3c79c8f3b1e6e1834320877d0f8e498c79147c79a8e351404282a90556004c1428261071a1f1c0aa8f248f8f0c4c0a540ff8bf608348d4888d225643d492e8eca806f06ec046843300ca10dc17c805b006e3ffc7f383e124ba3ba4078809121ea00cc07f88391f1a1f0c433879c806f0234032841705f21f1c402926300ca497402d81bb1fd63e3c7b380371dd53fae02d85fb1fd603c476c81551da93fae91185cf1fd5488e41b929a9fd720e489587c3111a187c36382a9055609d406d8195035645f41d58192900b019493188049fd30ba4266480580ca497402d81bb100a17ec2e78fe901e2021476a8013106e052c41c912b05f62004446922303e53fa62e7925d01fe021476a8013106e051c41c912b032a1f0c446922301b5201693e8eea81ff0f8404890f5006603fc41c47c7811a10cc0328437082e0be47f4926500ca497477280f100ca497477280910bf6016c0428013028e052c0ca82fb01aa1f0c3e3888b100a07cc13a827b1fda0aa436386db0c3e172c7f5527d80660f840788091253d00de01b809108b20f84080879d24f9499693192651f114a7e22c80ff24fb20e41f540ff8f861e7406a80ff24f94a760ad8f8ea53743d476a529982c23c8a948c6ff1fed4a2e0c3809ca4f31bfc3a152758886468a932cf6302aa3f9a08fc11f0221497e2e68624a1eb00cc87a43e9a2320fa27ebcfcf09ba3f5a06bc5810792069a006c00d01ad495602092458bc6101291dc041240148e601b921aa467120c2218097018548961598110a40f1b74317400d8f8e00328ffc4cf0a6e11c28fdc0631fe547b601990f50936460642c883c8c5318a42cf86268f4306ec17f9181041a07c440185a50f4147a6445861ea39717a47fd51a58dd218da8d0c065119d466e2c181a6a32b111c04e5113878e444a8c4d2970f4e201a8c3c0f11dc1210642080d4a2ff3b7c22c8fbca2e74464884515ba1ba06628a6c44b090544262e78622a203183420a50ff8bbe18ba87ac459235d43ce2f48404a18305847b34ff38516237e30781fe91ab185420a48cf8c0e10523b1c5e70ec513d600b84f4919b17ec8ff48cb8e924652462c043246522fe2fd88be91870e848f648b180ce456a451c06722e522260e1914c910f1d4c86048858742440243ec05f0109169e02e85a68efb1b843be487b83724622438c749233521be3a691a4830705b40c1419782de065a0cdc16f03351d763a4875c83a306e40e841cf8372073a0c2c16d030905fe0b6817e830305b40c043e987c20fa21f5c3e107d50fc61f083f090db0cf487a419982de06620f9c1bb03e507be0dd81ee83db06ec0f647758e961dd23bbc74b0eed21ae3a490fe8eb31d243ac475b8e921d6a3bcc74b0ef120de20f92388fd320dc3f447d5906e1f52406c87d1019214643e887a905321f442847c990521f223d3c8710f4d213e458884e908f22c4423480b9162202a3e8c8b10fa104164658104908b232c422481d919620723ebc8d50fad1e9646a87a4909b2354426482591be209240fc8df103d21a645188c490b3230c42c4229919e08a23dfc8cf0f7d129646684a48f3b23343ce45b1911216c242dc8870b61209e44285b08a4b21bc292482590d21492406c86d0a491f5e4358524894b216c252436d904e0db23d2c82506d908a64068228820b1f5c082400d8f4a00323cec79d00191e9e3d3800c9fe3018492e4fe5838247a27eec751239507362eb81cc9f9b1d3c8fd476b8e9a1daa7dfc06d230d04460bc81108e0b1d443824235838a08d23c0c74f0f011e0e3a787828f0b1d3c3c241ff838607fa0fec1c303f9064e0ba819283c707040f141e1838207820eec1c103b9077e0e081de8c9b1d4c32647698e9a1da23b3c74d0ecd1d963a68764857b071c15e41db8382076a0d3c177034d1db63a6876c9f170e8c8794f658afe3fca460c61111813cc6036923a9b0b01a492f4d8387964682064c74f0191225603891328c03157c88442f985f23e2c30092891fba360c21b8ff102c23d9403084070c2a481c08381c3007a008c22591db033a22542414d8385f23e2c9448fdd0c2a018420a84ed24c921063e188388c033efc7e682f9248a10cc7f284171f1601846c18d85080e49e492a8f650c02016c8bf8f308c0318042e785fb037648e49128840a45f018493a48c7883e231a44ac1c305f23e2c030922e83e317ec0dd889503e149e620382fb05f23e2c737c0611cdd09ce03181c3051207fa136c26d06e609ca92bc52b0905492e35a86ec9f173e2c9258ff102aa3d9492ac2f9007a49460328084a49f1b2430f524ba4620be2922c08d05f148e601b83eea467061c094801d018148c621b808ca44f19043465221833e051290cc03d242f018404252118bd24952905c4170119482615490fb0555479e15482ab21fb0f1c87e51e180c602128ebc041010946f603187ba901320a44045181841a495a8aac3cd03653ff6188838c9ff7110c2394ff980be021a7fbc60b24113b9e8de86229cdf052c0098084918f) (ReplayFast.packedGroup 6 0xbc7628e2f1c5a3cc47db815702a242047c1923504013cc60178ec51e6247f48408fe782c642ca7edc02f1d8a085480680491f0600bc76282172102083c81592891f7b05447db4f93805e3b1492c90991a8b10748554259805e3b147178e2d04b242e46a2900d040e0844815905f210218247988fb702a23e0c1ac82e11f2301c41004d45805e3b147178e2d0bca07840ef83a5062e3edc6a2902b0416420482f824d1f2135160368d449f230c5c7db8e2f1c5a0b4c1c6831906ad0c5e0178ec502ae054484082e51f0509660178ec51c5e38b41078217042a40ac840905f201a01c412c82010b6607840ef82d3049a455c1c683172265096612c82df03b53e3e21884049f1318540ff4f6b849a0e327b4cf311f6e3d9e0178ec51c5e38b40a891c91f053d8e15586e9217d3cd61f691190c453cce2f781e09e5f130c17a4f2d874a4432795c5e503bd3c9625392529e4715647fd4ef1807217748c282c71ddf210c3d581ce805f00bc82f4eeb899642f2774c603240d351630485e50f4348dc0ff81e121fa077a192c5f103c109ce1bd826e805f482c01740878be2077a017c02f205647ec85d8063010e3e0c1398f1d0076022421984370872426485990b9215617dc366832484e700bc81591fb2176021c7c182731eaa42ac078808d086610dc21c9099216642e441b84590d9a3cd2017c02f1dd1023e12d81de805f48c485980871f0600bc104900d007e485c0aa8fb6805f17ec91890b3241609cc7aa805b010e3e0c6a2900d007e023c84088c7213217c40ef825b1e3a024401792171f6e04043d0408f84e63d540438f8324163514806805b011e42f42e6922d03e135162fd805b006a1744775887b046e3514445880124de07ba6a2cd450c453bae2fd91649dcb073c8064d8189864262043c03d23c240ac0328087082e10cc21c8d81217109ce02f808504e640ac0468ee5007e40341048439217109ce30a82729dcb48c47728ee9a4d242e2772cee521663ba47c188c72132017c8eb4ee980be498a772c5f50bf609cc8154ee380be497276cd0bf20be0a444334d81a15642646c085cf0bf61894446912b21ea497478e4ed5807246126c0c209201a35fe01f80849aa717ec10781ee91bf1a0c3764295852a237a25fc023026e03b225bd17321e900de25f84b6800f023401b800700c6354c79284371e66021401e81551e45354e21b92891e5a018c79992632531001e0468439000d351e12b87c58c8a3faa3e1c58b0fae21d23e0c6cd1fa5168630981fe800f023421b800681ab061c17a400785f2035401b806324ba023420b8085008218540ff9187000e3f4224fc2b91fb9001e13a8fcb1dc2024487a803308b220e441e87c30f8221646a38006850f08cc2e340db8a6214dc24140d989fe2ae2003c0db000e036206ac03700c6498c06a925d2512499c18b8855035645f40c983a706b1035601b806305f20354078828724ba3ba2143c2f901aa03c4143803705f203c4031925d1db2056c7714287806e018c931808d082e0be47f8849f1dd63b542fb86cd050e0c9641b85cf03590a06446861e81ab00dc6bf80d500b23ef406a8059000e35fc01b806324c63fcc046841705f21f147c98f8f1f22184c2199267050e17dc14081fe81ab00dc04682f91e563b947c48d7f006e018c7f9808d082e0be4219861524ce0a1c0ff925d23c200f49118839107a1f0c3e0885901aa3bbc77885f705030c941e382750b9e1b342d0861f093a223422b912b106e0a046a98f691aaa3dac91486e7055535fe01b80631fe6023420b82f91afe3d8c00380590f8a3e3c7c88615050e1b340ff82750b42127422c925d1db11f1601b8063011a105c17c8ff1242e004c020803d0296051c0ca861503fe09d406c87c5225636026bfc063082e3cbc7f38d7f0c2a07fc13a8f67200d3d8e7728f631f134a747f04f63806e478401e806324ba18540ff9267011a10cc7f9841705f217e414382810b9e20e441e912b0f861f0442c888d01aa187c3668eee9dcb00dc031808d082e0be430a81ff1dca3cae7978f2b1fcd3b9603192170026051c0ca827501b61f14895814b007a01047f88d81850243047f04281a4460a026bfcfcf1fe6400a537c5bb0d19127e0318ff324ba3bba143c03700c618540468433082e0be47e5926703fe0a04078925d1dc90a060318ff31fda09d436685a105020a1c7ed8d7f1b023d8c537832b093e161442a81b1074e2a94549ca7506922a5a42ac581034d16862fb885510b2227444785a094df3e247ed8fef066613741588a6f15260d245504f639fb6485c01e81611ec540063248feb812a08d22d0c6a50b42187a7f3c43708723ffa795c063082e10dc7e78ff324ba400c7958ee89f7b40149468f8c9ecf1b342fb85cf0c3e222c44e86a50c7640043738abc9e571b3487a84591e6906b688c861e806f00dc0d68f2a908316140d941ad806e3ee417c808d006e105c21c8065086649748c3805b1f963b8422c809100663f4487a883d0f8202c40be88591082126c0ca81ac9e770d5c8f383589e730f240d94f3788ae46ba79ad18109393cbe21b84331fcd00de0468439006d035607880d49e53156476fc44308dd3b2e1e5838c81ab0244019845901aa351e058849b032a05f40d6c5850359351636382aa90cf1b8415448418122210487a4805905e))) (q (q (ReplayFast.packedGroup 6 0x1a743bc50bb85620bca85cc80d11b142ce87b875a88bf203c22f4f318aaa3cc2855c60f03f9426686c8778a1030adc82fc4ab022140ae10390149e631e3c798500d84d23ff62f581e09fdf0e8c2a7864f0eb53ef620785c69f6f1c1c1794f8f82260bd27c1c69d11513d5624788ca9e631a04896458791b221442c348a991521de278ec84d08c93bae1e2877721b6066a772c72919bd3b6608b81829d8b0dec1354e2f8a3a1192716c4b50a81360639487769a8b04cc187486188c2213c3f2482990c22392407c82911b11efe2f781dc8bb3134426685a7809643ca2cfc5e70e3e1704346447d8092076a1b6c12b0e420cca1aac7d10fe10bae1e38ffd05410a5621c91a084b300e47c991212435080603390ea8213042415e40518bf6015c6a98201252d00be0178ed900a1080615783bb04fe20641b640b180d20a52017c02f1d8a0bac81582010162081c23e8049201902c6058880f005e3b147aa805304b242640168d4501061edc40082eb2056167c94b82fb06aa42e42e783530162203c0178ec51eaa014c12c9099005a351404187b90fee080415f82e51dc90d56175902b005e3b147aa8053101e096484c802d1a8a020c3db88010b3e4a5c17d80b10f721fdc1008fbd201a0d542ee82bf039d167e407802f1d8a3d540298259213200b46a280830f7244ac2cf9184816342042d3880f005e3b147aa805304b242640168d4501061ee43df820102fa061c78e80910162116485545a7901e00bc7628f5500a6096484c802d1a8a020c3dc912b0402169c02491728b4f203c0178ec51eaa014c12c9099005a351404187b9225608042d38f69201a461417685d92179169e407802f1d8a3d540298259213200b46a280830f6e20043dc912b04020bac81586971f6e169c8c24d459eaa00bc8bf8ec4901f096484c802f1a8a3b1212cc201009611f412c84c321651326411880f049111f610082eb205600bc76282070416083c8069081217e42e212cc2011eaa00bc76290ab01e6360423e82591e3a0804025802f1d8a3d54029808302b2058c0158fb721024694806447d805e3b1419b889308fa42e42158eea88fb096478e8201009601447178e2d0bc63e3c234847d0de1096610082eb20563d540178ec5099242e410785fb099642f42e68f31216610ac12c4f3189860802775c2eb205617ec0178ec5041e080477586248993178c100804b1f1e110c10085e3009613247c7809f08e51ffe02281de84033e0c0178ec504023fba274c7ff039d08060178ec51eaa45fc0178ec502a23d5479890b9005e3b14014805305d640ac10784e9010601443dc912b1f6e01bc2769101085e08027dec049217d3da62ee8ed494e71bf415e47a18be201343d042eb85d6417a313c0490bde0bb40f043ef846a0e3218bc64904690bae028828b0c1e01c40ff42599f7a009c029929484030fbc84c40518c4e0c5c7db8a7305d63c7485d8259217217dc100802f1d8a3da4028805700a640ac7aa90ab0d9a12dc84c91bf216606748c351bf89da10bc46a5187805e3b140af81631f06420418e91469ed329cc0178ec505d63c740138201010603d48554317805e3b147b4900d02ae0c5c1ac90808c4f29cc85d8259217217dc1008337112642ac3668626a3030b9c0f04f69805e3b1402a8a7305d63c7485d8259217208042e890ab0f7b009c2fb80f50d9a1ef40414a7384b242e4274c02f14e63b12273c4e909ce1502175c259217200bc76282eb14e710a485542eb84b242e4175900d0ba242ec2fb82011ed229cc7dec337112618927b4c02f1d8a014402a805700a63edc8158f55033a474c144905e94e729cc100802f1d8a020c12c90b905d640342e88a73217617dc100802f1d8a42ac36680f30c463d54446888b00d61fdc400887b039e08dc15f88c51f0605440ae8f691f6e42048e99289230d0bae5398201005e3b141758f5500a63ef4041917f81e642aa7ded17f20bd3da60178ec502a23da2175c045038201ac049802305d63e0c0178ec51c5e38b482f825b23a247942b0847f021e3ef2775c5cd1dd50bae82f8e2f1c5a096c0c3924d118a0bac16c8317071a3edc0cf81aaa2ff011419b88932301400e13d8d5294e700bc7628025005600b4014900d21323e0c2f890ab22fe29cc12d900294e742ec12c90b921561b3410086ed14e545fe0178ec501e645fc7aa51a5830e041c1728128a30f09d46a9902aa30342ec12c90b90bee080412d81df0b9218928bfc18723ca096c82f5173a01a17748c2425984b2417a6c0c02f1d8a109c20e8d81216511fe23d847ea183061c8f250bf8bca401e17281e09f270b247c950058bba0fb27c9c5db039d09668558f93213200bc76282591e3a080407a845908ee29b27c9cf9304b23c74100802f1d8a42ac07a843114d53f9e222864c9ec7181c3194259805e3b147b190811fce10d412c4f69833a3eda7b3c27501d90bfe17f8b689ec73d8c7b4902a9ec700bc76290ab1f263d8c12d900d0056080485d8e2f1c5a3f6c7aa80931ece3edc0ce806706ae0d640768319062643ea801c02f1d8a009401581df20193f6e2ff805701e609ec04191bf03dd09668d290be8403096482f8fdb2172003c0178ec5040240ac103900d00923cc47c14fef82be42ca7f6c6071fd710d431a4f31805e3b140a8815f1f6e47f485942018c12) (ReplayFast.packedGroup 6 0x1ce419c47a98f5249fa683cd071b46081c6c44d07841e08546ba4d039a0e082468146e58dca182487f4bcb8bd6099c0ef4bad8dca177c7b147b982f205ec3dc4b1f84ba487a57bd0f123652b3e0bc817b038601c4011497f8a7e05d4297817b018e0304023846e896f25fc25b49fda302078417284d092ff2d640538ace92c715bc0cd495b8b96083c31149458a9e0e8c3ad4929a1be0f6248fc0711f111ef621485d1042a1ef2475c81310610f7e1ef8a56906f0ce41ab480982ea05dc0d547b98b72008a34dc6e30c6112de5298a6d015e298a21dc6090c6106be0ba8177035d0e1e2b78eea83c70df41c18ff523fa0cca0a7c04903c5028e025869680ef19048e0405580aa01dc6d889fd0876370c02a80771b6234bc1c38375163e053c0e081c304d235e46cb80310ba2084c2fd80a312c618944ad888d015e44ac1f684331b6d053e21d8dc300aa01dc6d88b1f029e05e40bd8022829f010401f803d1b6e35e46ac82131de1028e0ba81c1123e08246bc407780aa10ec6e1817902ee028c0a3814505f60c741908d971ba2053c57b88370f7207c41f88057111a342c8958076829f37442fd84d902f205ec0bb8b1f004607046bc85d1041207c434d805b101235247b381ec814701540bc817b1ace053c25b80a30046070c6cb44b789f612dc0bc81750a5e14ec7f481288147359c21d8dc30bf601540a78b1f1a5e0e1c0bc837502f645ac01182691af200c410480a302b210cc68540a380ba06ec0ba817711d624a44bf8945014604b40979188963f10946dd414f829e015257bc42b083e342c0208db6906f08241078d79007e342a0a7cd67029e00f425bc1551ab1053e0a78d6687e317e4312414f82b2342a03bc041007a36dc41b8d5880ab015403b843b1b860fc46858215029e35e40248d5887e348c46df414f842e083c6d88d9725120fc202ac43b1b8601dc02a814f1a1610a46dd414f808236dc20d8dba80ab10ec6e180770f720094697853f02ea14bc02a8041007e00f46db8d791ab236ec23890f508b2210c3d581cf022e2b3a02ac43b1b8601dc3dc80251b7e34bc6858055029e12dc04147b98b9e17446db804d1af1053e3dc87f7225600948c28db7009a2c7c6bc405582f205dc02b80551b2e359c8df84ed029e0cb46db8dbb1ba211642fc911c896f03d46dd40779b7e10ec6e18077070e05e41ba817b004607040e185b90b8609a46bc8d970bf6082457b84b6963f073c26184c11ab20b346e64af7838235e41ba8383098613046ac82f71b9a0b344df44b79b7634bc29f852f1b6e11c420d84b70d8e1a4256ac75f099927f60b18d0a887701dc30385df087618c23fec5bb0d2910ee3718dd6822b10ec31a4077a58201dc6db87fd0229188636486208ffb01340258d2f1b8e35e41208d5906ea0e1c137853f0a5e0e0c2398dbb08b613046e682f7059a2eb21f8c1511acd04560258d590082045468540779a5e371c9608375070e09bc29f852f07ce175422e847507e209046bc803f0092342c6ac8077022b057c6df407780920f9c297853b00ee07742f784d480ef00fc68581d900ee108c7f68dc280ef01246ac803f1a160f84012817507da20e43fe89fd16f22bdc03b80a302291ff60248d59007e342c0bc817502ee05446b381470a1606ba1f8c52f0a7e0f9c23a8d2f1b8e11749608375070e09bc1f8803f0092342c6ac87fd02ba36c23fec7fd1ab20b9c9638bac8ffb0f9c96243f18a5e14fc1f384751a5e371c22e85d5258200941ba838704de35e43fe8d0b009e0fc46858d7908ba36c41088b5887e311740bb8b1f0baa0fc442187ab039a02041038bcb1b2e47b46b3813102b22f442848dbe8ffb35e40ba8ad5004a00f46ac811703a245743fe52c9808200f42674115822a1e72963c175022e2b52962c52f0a7613528aed15d07e14b061ba838704de14fc2978dc71a5e4b142398d7904824b0422d8dbaa58b05e40bd81c100454b0e1db83d8a58305e40bd8981004521be2ad83a910dd1e8630a80710f414afe0578184a57b19bc33d85c6a57717a42f384cca5730ecc18592b787b2208441746478c8e150295ac1c503860a5a959c5491db14ac609c813f00454abe2538509099d078e17681e2a55b08c414e52ab8cf219b42e347138e261c642e352a980f603f264ac5650ace3252953c549253d4a961d785630e9a19fc221876d235746ac23752a38b1e03e4950c7d510fd450605d81928a6714dc29984f8849745042c5424784960d7c123529f873e029c0c2529d87a21e6294dc5b30b761a5437650b98e9242e294cc3af0ed146862b191a09f8b0e4c8d24e759cea40241078fc483c717bc0f1429f8d860a6e14f837b053521c603584148b0f15142c38870a52b1e343599294a17342e43ad5295879e1e1293ed0cf0eed49be40b827ca4cb087c461525380d244ca926c8c111aa0cc291ac69d245b0f142b787789957198465552238896027290fc5eb03bd3ede0898fb6a41716f490f52078a961d6a8f6c31d00da451a084c7010211453e065914ea3cf3f6483091dd8bd607728e4c36b059d469610f82488ebb19a42a5875ca3430ebc89651878a9621c28bfc6990ef145ce0fa91dc8b631e9c2d851218e661cdc338c67d0ce2171a85fc3b90eed3c762f3868c905320a427148ab91521b4c28e8f1d11553cc61d68f30a17b)) (q (ReplayFast.packedGroup 6 0xd5a580c561032511161d38561221e171c15a86ff071a11142a04ad995b2193c1cb833b07ba20b440890e30eb6150c2a5854f181a2f4c58081251f8a0e9c97fc09f03252b6697f8ad8a69b28dc95e534997960bda97fc6b30cf64bfc0da532b8e0e0bda989c73726254bfe1ab934b2656462a56ccad90dce44d256cc1b5079e1acc19d83a70c9e0e5c1ee882d1022438c3ad87570a86152c3838bd3024a064c04f8bcb04920bdc10e82b124ce0a623d9c7b310650b4e6768c4b26460c5435882d315b2110c15292fea4f315fc2218409080e1d3c7fd85411b8e0f4493c8786a5ff1bb421891778ab211ba56cc39706760f74416881126890b4e358857f0e9e0f3c89a8ad9228a14bc075840922ee1ba414192ff05a60e9c0d851778886492c218917708dd2b663588ad926920d5a56cc33b15b23d94925862d26960d5a9a0c29926820a729a5c3a702ea0ac49a54445888a111c11a42d3a21e0b4c1c644f5818a474427a81a692ff1d3c8c585410c221bfc27887428a5f14bc29f897f08e54d2e1e7874f0e6e1ccc143534985620f3c19d874f15b205d41d3838d050606cc2c181a724b6462a9a3c04708810a1e887828707194bae1568381061a079415042d385ae0b4c15a92eb0b8d4d1660e8be1199e087c96e4f2b808a3caa99fc3b5267d4d060349236a64344141ee4ad9872e0f7441687e115b22c049768bd295b3438c3f091871b9a2b625adcb5b25fa2e22315c08705ed0c5618a862b264206ca890c6b10afe0f2c8908786a6431ac42bf89e707a21e1c89083568c570c5431581b30d6215fc0bb83d11ec61e1c374874f1ed6279c1d2835705621cdc399838d045e17cc2e3462b862a279c35886ed0c5a18ac0d9857f0e9e05dc1e89320862b0c540d986830e9e0f444049340a6870acc08d905ea683193c1cb83a506760f7441690e30eb6150c2a5854f160204941ab8193056249aa99fc3b317e54cde15a838c862b4cdc358831503654cf6069819a9b87079c63a45f387f21c742f943fd8b6e16cc3a143158afe0e5c19d817707a23d8c3c386e907ba20b4871925b10aa039c3a78f6b074a443c1ab81b505620c543998737071a08bc2e383fd0be61c1c17487590a86064a1fec22f074a484c1fe8dc305ed4cee2ae8192a66f1ac4376862d0c564cdc0d95339871a443c11785c6a66f15fc1d2874f02ee0f448879321a6421e1c11785c70e660d5a990c3a526414cd603d8b96a66724a48cf4f6b874a0b4c7b55331803a052a997c6ff0b8d4cb602f82fca657160c0d9532980c644ca991c79b26454c9e1f9846e8c9344d43a78357036a06cc15883cb074e160c7c480c9071a496c32481a7264b026411a532386ae06cc1e585831f12032492d8481034d4c86135931f85a60e3298ec58307a21e1a98dc70d1172216a98cc12503254c5e35f85c6a62b03240d953138e66171a988cf6303654c3e25484cca5bb19a496e530d9f1206ca985c22f1fcd4c2604f9150a60f1a643695305817e3fea137c3ab017e09ba981c0bf1e454c060698eeaa5ff1ae47f352fd872e461c46188db06ca4bee3da83da961f1f842ac8cd11b9a157458752f987920e32047c045011d4bde1f98edea5eb04d42b68198a1cb197424790e5240d4bce29b846ea5e30e9409280bf0325481e32e9206a5df027c7fd52ed8a9e4a7a975c3f50be54ba6435854f115e4a7a973c12505e94b961a783dca5c70b6413852e18cbe418296fc26d04e208ac15452dd8156092296dc18705dd4b6635486ad0b8d4b5e2bc8482a5ab0e9415181d5045609aa357c0ab25511aae35586af0b8d463e3a5918ea5a715cc8ae51ad8dce46b24adc5fb12b54a960ba92a49f2318547c850bd878642f28d9c443236536ee2fb8dba9b1317341f845db8bb6362208ac5e302293b661cd8ed8a4ef019c93b500380ae400a082c171020912961f284a4845306f411452d1873e4afa93fc56f24fd36061df8d80a59f15cc8a252cd8ae64602778c3a31de14b2e2a98ffaa00b00e4802475d87421d728d8c7d3236148c62c09230810f013404352998ac64a6246ac07111a93f960268fe4a58f0f1486e90d90ade49fc0cc8721025613e2962c545091616328e4d1c904854afe2a692bea583153446492bea503048c0c9527f878a1dda7dbc3a30a9e1f8487181831f6e3e2a6c0c56b1b0149562ba83cb0f05493e1c983d4860715bc86e90d903320c0c3bb4dcd8a9a3732918c3cd01d6069a90fd04302b23e628f6c541239718442788414a37f159c2c551b3a39611c28cdc79b226946362b285490b1546260a080d6a303154c2ce435583360d5407d515d890614ac2ce51378ada04c40cc50ff89fe163a7f4c58b231a1dda7c4c58307a21e0a7b3c4670b193d8e35880c89de3153c0c24eeb825e065a773c1850fd2236c3ad4dd78a0e16726e3cdc709053746345876a9b9b02a40c24dc780d6474a6e1c11b238d0bf61e8919a84fb0dac1d983d505fa09f203bc5e700ed354e02b8d529b7f44ac7b44dbb8b96493a6dbc2950af210e492a8559094e4a026d8c55908863c926d1c13102662cba6cbc17902f6359a6c4c2cd039d07be77381ee9aeb00e42ee91b29acf070402280229ab3173c1f64d49a26e1d6a5e5c04517951a6e2ef869a9a17365c6bc82071a15341e18484dd18e52c7e0268b1e9a07341c6818d1c9a5f) (q (ReplayFast.packedGroup 6 0x6cc1e48a351a523a541c68f6b2452094473b8e471d8e00c42eb81d10ff2216475c91e909312d362ae9318946b105c1d28a352312039c931925d267528d61cb83b907b620ac86e933d146a0f245a64a3580f60e5c1dc83db10564eac418880b0fa220b487190d905620e9451a8a3919ba15ac3bb87790e4217f4391869f1cfa079413d833901ee03ec90b91e9007a2c04667530d824a064c7f8925d196f017c42a424d856205d41d28ea31bda40e40d983c9071a0934177812123c2485c1974b0fa7560f7441690e327560afc0ec808d172e2df41588397036a05d41d2932700f6329465b8dc30f2a06cc74a8d29161e0f249b14dc38af20f2c39c93ac996f143c9868ced19ba0f242c1874f26da1ac428087871d1e0c7c7b586e91b8639c41048eba994b0ac41cb8175074a32dc3a783cb071a1574978812503263294129854b26a60bda9dbc3cb26d94c9e15881b502ea0e9403d8d111d463a243ca81b30dc20f2c98e910f071a1ccc39b822f264d2df61ab8b7ca65315bc8cf51e98a96116c3ad4e7d843608642e8879f23d1370e73e8e8096fb2df45cb807b0ede4d9c3ca8ea3265240746e18c1c96fb0afc0ec9367276e0d5c0468e8900f601f45be53b786ae4eda73ece7d084a39fa9dcce7704123b0a9dbd367057e07640d9808d036a4edc03d8ea30f2a1ba474e8d1102ea0e941e882031cf60824736824d04b60e3416c933aa76f2df403e8e99091215749788b88a76b0ecc1a283d8a76743e47c5932b82264caa3fdc7fb0e194ec61cb8758a75f1ce43c353ad8d621e1a9d5c34f172d4ea62908776a74f20ac1ee52db82ea4b6c1c651438d6a450a9d2c8c902fd4e8e247869d0da50c361868774a7430d7c1ea4c15982a090a56cc6bf0d722b629cfcfc5072620449c048eb91d6090a9cec48f19854e6e1c681c9043a090a9ccd3591b994d067b293410c260a6281bc3a9206a1db438986bf206e4c74364860520654e5e0e482f0a72b0f3c35f82990c264c729c9c3cf0b8e037c35f82a0a7231c847b250ab813e09c2101c3d10b0642ac101931ca71f02a4864536d8d624db29c6c57f22894e2e3c48cea8ed719fc3b55389872a37329c3d207199d4bbe2ac92eea70b15fc3588dc6a707436c0cc436da4fe0db40cc537f8b021ad49bf5381905a0f6a9bfc0eb22894df60e39322a6f72e549038b88a29f48b48a78962a6f3117483453778f364dba9aac6c326a94dd60658854a6e71d4c117838ca67b15bc99e53718f6603ea580c0bf16014dbe9b39038a6db15fc3c25107a20e1fc2444c0e7111147b6327875686d7451422180e723d90c361b5827906194dae1e0819aa6d3438c3ad528f81d24a3a9a6c179056643ea5f9c54f07462fcc0c140df81ca037a777c1d9193135160909140982b07241774bf3915e3e2a3bfcfc50c5b204c3f241d9836607646768c4b05a61dfc31681b50d624c746a28bf30c22101c60a874297e74d9c1e8933f072e0f64415881f0b061ac498e82030e421d24156840717e60a949a64d4587a21ac498e81771a8a10247775363a4524c62777c74f074e0e348878eef049a04941774eef845e1ac460a86711dde171a6a2c6b1263a102415a84070e85305637c8bba97e730546a28bf2a6a71c1c3ac534da06e36bc808827910454abe1f992aea64f4d949b152db874a094c96d526f84e21b9c1345121876a45d410f926f105518b635881b302ee4c7439b87330c5a06d45f092fd199e110c9a68561264d18b61e582b10e9e0e94887838d224208bc98985f38c5a07542f944f58236048401141d98efe312c676874f079e1acc0ec857f09ea3d924bfc1750afe110c2b0897e89eb06cc0bb9353080e03ac9189145090606d4295840b074e04940a58193002613d29b3c34518e94d7686f819683b31dfc67682d303b2312a9acd10507b5076635981d903654c562ac9326a61b2d3466e83b7226e475686f83da83b315fc7b282b1079e03ac9188483065a04f409b81b508960a841d3934b038a008c09081d905dd3bbe31686ec97770e9c8ea4ba5a1be066a3bfc2d3189633b49ac879b262a1e6c1cb930d174a4cfc1ed882d21c6339c903877f054e3bbc5dd477f8e9e1dfc67382a9035e0e5c99f83db105a438c9039039074a06d49ae8561017e064c08d812124260e3420591c6a4270e941c082d904d12e96986877f0f361d3c3998ce724260a9c9b388db0f6a45d45d292fd0cbe3bbc8305367872e481c82d8eef882e1a4c88a85c90bd60fd42ef8eeea4270ac40d783a5221e0e3411782a924254d9638e85c6a427182c20b839726c6484c46d87b522ea30729b1c3a505e207542e35213a40e1c1c90987570cb2171c0ea85e11ddd4c363cd930ca6c304940da488981c2008a101c203111201a417e535f83ce40429aec34518d54d6e1e5857f0f054d668cd8ceca6af0e041b982f081bf037c011505ba0c2197c5f04bbba0c240e432f8bba8f531ea491c5041930e171a777cfd92072410482d90050072084c7774bbb868a2eea666cccd25fa2f7a9aac3cf263a4d4e11580eb24624d4694682a0a69f0e94092855d0326099c17a464d88921932991c2b300452b661d290fb221e0ad42e342d385a63262337c55907e64bcc2664315819603da169cced18964c8c18a82d315b219bc33d86b1036a20240d983a70e9e0f4498e910f2626) (ReplayFast.packedGroup 6 0x1bc0a5475d99da33ac03181b5036630744c3875d054e339c32f8bd30bce41823aec707043e1d741d083c30e963dac9c9882b105a204487187590eae157428c864f10460ab46678ffb074e027c0c38c149ed70e9c0ba89e7190a15842c084430df62f8c5a6819d030e02ec5f2c8890566417a5f1c44309061aa47b54bd38cbe1a74830911520c5261e38383a717862f8c4c38be5076a0e5c8ba882b105a436487187590eae150c288854b0c9e16043bc8bd30d32110c5a68125090611bc05d819d111212e491252f985624be29a8c81126a21e929eac2f1071a072410e8244a7a702ac3348246a79b01ec5cc48d3874e175a082c10511a54f2e2af867f0ed94f263168248a18f431c3ad53a382823d128bcc09f0c9e45e29cbc64f1e454e4e1dc83da8b6307ac0f485b0861b0eec86c881f061a208a9a8c2ad272e090a98cc04723c9059603d8164a5bb0eec41152dba1ee0f6a94ed0f71f1528d61588a34a4a7115c8024b5f80f62d7a87dc49501f9234e46981cea18f14443bc475d87421d748f592dca05716048a24e818c221cfa63bc06317c10fbe1dd83c318ed026e29e809b08920fba734ce7b1cd2084c7404f6b89061ab42e392bd0bda11ba7a0c5390a5a133a725c0f51c952e6e30193ca9157123c1e1869d11550bb635b93cc85b7431c07e42d996be2e545c493a3173509361268fd120563a42133c0cb01f109369ea820f042a3ee20ecc13d026e471a031c06303b21d341d28357035e06d40d982b107920e341268257169909360ec81b50ac60e949ed406380c607643a683a5035e06d40d9856305b2443c133822b05464d3487d93d3056a1e6416d876d0d0e19d412e824d0b8e0bd498e861302424e4a16dc74d0ac643ec9a6822b074a443c38c82dd049a064c98e80b901be4d4417e41f9a4461b0401181f90541099e0ec83a5036a158c133806285b307640da85630366018c1d283cd04cf4f74154406380c607643a683a5253a06bc0da81b321f6443c2b1826705ba0b6c0c9874d0ac60b6433a822b161e4d3406f8f6b0e2607e414b4063a53a07643a681af036a158c13382d90d021d7c98c81d9253a06bc0da82670e9a158c16c875f279206cc0318f4085b30e9416c92db07020b6c13542d9874a09b4176819284cf158c3a683a50eda4f7c1c0826724a60bd2133c3a505b2099a9efc3a5071a095417853c9a79207640da91a10d024c629eccf890192182c3d153c9a53a2dcc5ff806327914eae9d58c98a53b06cc9ec93df25394f269e48c5aa7bf07640da8563074a4f7634093db8e361db29ecc37b06f207641d281b50ac64a648d093d924a60bba9ecc3a505da099e1338192a4d71d341d285632532468417482d724d6064a65bd217196e02129ebce95202e081c7ec53d59cd6082473c4b0f874a074c58752d5874a074c96a53d3874a37443a681750ac64a648d0867504c61d8c16e8192a7a3183c36253cf8afe1e143c186b726254f3635e8712830302a40c0409d816602729dec3a31b994eee1d190f8a76719c432685c6a6f714d40d353538d860a82996c0eb0541494e0c382689e8b0ac4197406180c24cb2773c3a327651f9e04f87e696673a547b881511f3d07fe1d1854f1dcd07f69a98b9680c7018c0fe81b327760ac44f381ff0c264dec19941fd97fe2dcc0fe913324a618240368f4501a621545994f4185620cbc4f393bc9d9b222442a4e499c923b3407a8f409e8b39247a28f3ea78f34346da82171b894eee03493ba9c7b392471e80f11d19018e03193c69e8b085c7a253cb8c0a1e1a9e4c1e7068e40429e3c3a524c6497404281d305de4f161c08268a7734ee474353c3871a14f404e538380be021400880ec826b15b41e28d81026a4e0a9e0c3c115b14efe117864c8fcf1f9c77853bd827a4dee09b937b03694eee0368854a6f705dc1d2937b238e008c1c680b30a7a067404e537b874a074c09082ee83b3076464c5363a0fa3ecc0ab8ebe9ed702e47b552f180c2052a96ac03b04d13e567378f94a1b7004c0a54f6b874a061c059932305dd329620b862495b31a7499e90db245907660ec8cea849b0f3c56c41d9849a07641dc839725aa0cec1ec882d21c61dbc3cb8f6b036a05d41d28357078e43f42968535194a06cc03d8d29169a02e47f8887d034d4b561cb81d9077209341ed882d21c61dbc3cb8f6b036a4eac0d9855d194a4b5403d8ea2a5ab0e945a68ff1246132961cb92f126f507669b1833b049a0f7441690e3057e07640468f6b072e06d40ba879b06ae43f465292d500fe34a29b1d36311b61ed49d583dca6c70afc0ec824d036a02341cb879b27563a8c2ae92f1260b01ec9bd4f6b872e09340da8f6b07720f6c415882d21b2438c67392070aba4c142ae92f118194c1690390bd0a221d6c667864f26094d4e03d8e94a64f15ac85e531985524eac81c4f6ba7560afc0ec808d049a0aa40da83dd105a438c7b5879b194a01f474a4f6b849a0aa47b552d5a6f6450e2b092f09ed70d5c9bb4f39854608ac5be4e7d8cfa4b52126c24d054608ac73bc1b316fb0f348a14b0f817209a251ac14106651fe6097830e849b093467545d7813e2d32126cb0f0ede2e5c5be82b1036a1e54126808d1e7205d41d2807b1a523a549148b4c849b307420b93ab072e0ee41ed882d21c60ac43638175074a08dc15f807b049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3406a81b3079a443c2b1917300c60ac43cc814f0eda4e1c0c981210236037c9bb813d05f9053e0ba874d07520f341589169221e1c64389934b0d7e4c72031c44526ce03540da83a900c645cc5a683a90ac6053c3b682ab03660f343079386829f2d6c155817507521d340d983cd221e158c3af879906ae34cc0c9814f05ba2f7c8b490369a6705d43a682ab07520f348878d32a70f061c9a45173a6ce06cc22281b50ac60ea406a80eb24621ad49c3876d0dce0a6c95a831d22e54d061c982489a67158c1d48d3326824e2c3b65341856a0e041bc87190f3239249a04f4d9e9a3c340778eaea717061c5e582f4829f064c0a79034a70f1c6c222537b802e003c06250898e8242229b3c86f08894d462b783c503314cde1d4871b266b156c3b64303878a0c0a4b1c3c512c5455e2ac84750a6e1352407c463101e461a4bfc6c312fd2dce1ec90df26512d6e9b38c5b068e2dca500c6b5228918ae98e832105f9111667580d514020f1c158844500c606cc0bb9157036a0aac1d38b5b0c561d3c2c186b3071a4c741418321034d2d6e0bb83c7063a2d6a315ca0122ae06d419d81b302ee03541e382b100c64cd464c839707ba20b44088be10aba0e9c5a681250c56027c17b853927354cd651b80631402455c0d9933717c20e84383833b01aa0f1c64c83dd105a438c3ac851125fa06d441590d9026e067499a8ced07721de434c82a10462008c6a28ccea66f06cc91880d48c570e9c092862b09a94cd650081b301aa04f491851579402018c158905b03693bbe32f8e3096b70a249bd9156940333ac0d981b5035e111406a8eef16b61e6c64c936707ba20b48719337266a280463a53359a8a0f341d3874f1f1203248879335050a1afc17e8f8f1b5e4ac43a14a01836a06cc7778c9901aa2d6c9b383dd1056436441690e3266e35146768d8100fa03ac9188f8f26a232b450092b0a6a336042038cdca66f0e5c031938719992d6e06a806316b53bbe0d9844500c60afc15593370ede3bbc9c55337888a03540d993ab036a0d5c03182ab0f2a3a8c9bf83a700c605345a65335879a0e9c1419334a297160c075914aa66b4cdc1c64b5b85a64dfc03d8b5a9f1f08c405a91949cef1c1c7c746498bca178417a4445a66a018c73b93c3035e06cc06a84450c921e6c359931d063e4d42222c1b301aa1e5474a80eb08894f0e1ab8e76a18f193c34c90c6a7170354359931d118248c29a8c0eb0d6a0a6a95ad267053548f62e085bb0e8544e61f991389cef06d473b80d526a206cc91e9173a56a0ac48b983c7074e05d417981210236061c9bbc02301be08c49e152b5878e070c95a819d1e894dbe3ca8dd8a2e704f48b953518f2a4d169d59038a67f1e5c81c4e779cee4ddc64c505f8bce1a3a73bd05f070239dc06a53378566071c6a280dea61b184c3a1505fa0be06d2973c8810ef14b861189222a47b3d9438e934a853307140e18298a3d711247925035a06a3f241208ef6a0b70e9c82d51698ea648f2724c6bb0d82171a71ec3851b6136fe09e81370045183e1c080eb2462183c03682969b670e0414e4305877e15bc93f8305033136be3a893369a6b010c02282f48c1f0a7414b860f246d1f162ac9168862f36fc446409981320c5a169c07b16e5035606a83a9036a2d3406a874d03660b4c1e883a9036a05d469a82b1071a018c2b187c527b531de1e8858307df1e1c27b82fc85a706cc06a81b50ac605d403183a90e9a0fbc15883c9054a0e34169876d0f8a19140c98235002e026460ed2630baf38f472480ef01e63be21f7cc77183a0fbc06a81b50ac60ea464c82d30eda193c2eb939e85a71c6c06a41fd8ac646849ec8641019103566758063036a06cc06a817506760afc0fe876f0c920b4c3cd8c99072e0f7441688110aba1ac46d741fd80c606d40d98d35054a1e540fe855d07920e9c9864daf86d64d126a2c561074e35121b5d31d0b061d3c1b54d3586ae0352461d26324ba064a222c08d209a3d1c078840b24ba3bf206ac8c3036a34d40da81b302ea0e9c461874d01aa0f4403184450f120a9c2b18be123d61db43278c9907264cfc88a9367105a36bc6d9881127aa0ab43d2821f1839489625384d509a2142490840d5836a230c69a8c1d036a0e9c22288c318ee087c3cc83ef19320e4c88a9367105a47ac9e580d50156333a8f5c71b118544561c983da9a6b0ac438d8bba918711143cd9115088a230c9c540d59022090c0e480d505ea061c69a48c3983a44543b781b5057e3bbc0d98c77043e230c2c1874f02ea1ac498e8ccf0ac20daa18ac31505f93ef624184491f7944563ca8444a0bf0e9c031905b9ed62d321b6c56f078a0db27b5c3a71a67061c5e1cdeb0ffe0bba3aed18723d64f4a1b6d0dd21b20db2222c1b5074e05d43ae874f088a158c8d081b307a20324887864127b1111667581b51ed61d7403181b301923e2430583d10b061d3c1d381750d6e11145e182b1024a37aa5e1cbc300c634cc153936e9ed7018c69982a70d26416c6734deb85de17bc1794bc38eba018c0da8d33036603241538bc31bd644542f385eb25cd37ae64d92e1192d34ce988875d90de1d7260ac3c906611d7667681b5183a1d740318be119320e4c10f83c30e964e4c4158bbb055a0ac441193671bd5035640883a726a2090c69981c901a92f4e2248694930f) (ReplayFast.packedGroup 6 0x217e5608ab3230e2a0a37fc6b1263a1bfc158885f24623fc6190905a90bf3fc442f4ced99da0bf27f8c175074e1d3c1e886b1221e15fc6a29145033a4d0c4444ceda29a36fa37fc6b10dfe48c48a583a7263a32dc6764f1d89fe324265bccb724611bfe1d3874f02ea0f4488786b1263a15fc78e84430ac215041b584090dfe4af493c4f1d8d624c741d3874f02ea0f448878f1d05fa2d348e88ff10e6a1cc48438d3490bf217c5e38aa5180649946434d35874e05d45a6855d1a6a3c9438e84490b8d421e1e8874f013704841d38175169a157425380471e4a135416b809a9fe33c7417e87890afe0f44358931d074e05d45cdc3fd247a4c9434a8daf0e862e6c15286ec9e3b1ac498e83a71bab32dc676c4f719d333340628b4c999b005c9984cb78d624c74009800f09ee052a5afc3c102de2d7a64bc4830a8212a47244c4da5a2441488a4be18ab615fc8c88765225a46741b786bd0f0918b605786610c590af60bb82bd034d2f7e2ad919d0ed12e660fb86c105352e262a68ed896bf437440f8823032e09dc1854b5b8ac61e8a580c39721c122062f7871e864f4fd42e342bd857a0e3203bc1b300ee4d9c1ac934483fb0f440ba874f075e443c0fe407780ee0f442c180c91f1206d40ba874f05520aac115829107560e340d39367057b0c9c15e486d876621b2368c03b23990c4e997854085b3071c010801b028e0ce215ec10d0e020af2169c8811b0108e61d58b0080ef33b486d81b3047206d41d581af00c60c4c3a692992342179c33a807704560f341c6910f0dfa0f3491880eb021a171c72493af057901de0da83132342193c11c92990ac6374403182a917122d6c1e48b991d2a0b4c5af83b907220f6c34e883120c61ec4905807705b21b44107901696b70d445ad903897330eac65b938728012e261548063192e1c0e1ac90388627339c0da81af0472018c5cc870306260b4c9e683b907220f6c41690e326090c4e1e6822b075648c4189835116b637b4751838d196e4e1c086803f1eee29cc5ef431381d648c41e6822b07562f84694838d06260c8c75182a1189a0d3434c839d1eaa2e225f0d231027a03ac1e6822b075632dc9c38ff1002a00fc0c982710a5a0e3415c831306460a8472485e727be4ddc5efcfe3059a421a381cb99036a08e438182d3279a0ee41c883db105620b486c90e30b0203ac2219303218e120a381c1b504722e640d780630ac20eac58083cd0456160491880eb08864e1c0838d29071a443ca0d85410e061a2415e8e4906460a825cccce7036a08e403182a917320f241a88b5b267d2e661548b9917be3a5416993cd16be0e4434e8f5500f62e225efc3ab196e4e1c05c803f1ee209b47ec8269059a191478e906497330eac05f8b011dfa4e1c9f48e94972b15743b3c3ab01724a021aac0d306a911f61e1933c86db15f490a423980c6312c64c82ab00c608e40da83af0ece3f645cb81cb17c108e61c883b907b620b4155874b00c606d45ca823917c108f61e3836c8473375411c8b9903963f648f393c30f7e11f411e90651ee20b143d24239a1c6375432f91e70eae0b341228f710472061c77e4b958556018c5ca8bdf19d2072c6668fe59fb21efc8ee91f31fca11f48ab541fa1ba44da3b3c7bf23ba1d9aa0ec27b202d08861c882d0814308840508248a8370eac0ba80bf16021604a0cc443282f1bc423a54158af24b1aa09c51122fd50460ba8db0a81f050491853a984c60a9a186d0d90e964ea4186540d87220f6aa05c3970eb512b62568540a813157479251bb8c2246eaa03c48901f9501610f83990f4909be341826e8ff30abc1a087f8a8070d0416854018172064a122c8110f4a0b0c1224dd1875a37429ffc34b26423b629fec33d12514fee1d6838ca7f3043c2a0486d867a21b29fbc5eb0d194fd600f801b01d94fce33a868726254f661e8874f02ee443c9ec912ca7e30d0418753d98cea4f629f7c1771b61447e88f8ed8a7db15fc2e393130d7a1e1a8b9c3a322e54fae38184af0579495e28784d296e70f145b945278a4e495a382c3b925cd12c62588704a5730abc95c53e981ea413241ac8350ef14ae619e92b8a29f437486c914ea7330e549cc4f49873a481a41ac3a31069326e1a588c91db1313664d8c4c906b23844738f491069326e1a58c9aa7cf00ec06153e58266238a9d5d3ab10554f7686e90d912c648b406593dca7c71f840bf53e188860a2c24153df869632629eec6990541325e1a58c96a75f07dc150539787964eba95fc6070b8d46963c48f628c5b469431692be85830b041215369a2ea4384416851126d14dd69ba80f69e930e8c7a44293813e4e5a04cc2930131238e1df872911c636029edc323052d4f5602293d38bca07829e1cefd23e63f629d5d0dd12c54e6e10a903286db437486c836d0702453a9c3c03d196d4dde75192631eed4ade89c8537234521b695b886ca6971b7c06452f5894e4bd298bc3b307b1453e1e2914ea5eb1c8427c5173a77a22bc90350f9877a4bd286dc063189540de08682bc864b01341924f498fc2438c87c82cb1f1534ce2f0871e8e1f004c00c80848e17011479946bf803e005406146b9808a010c177460f98ea33b43948cdc8b471c3c2d1870a888b3c0474c80ef1e910b761c98244829f1ae498b40d5a6f6436c0624063a6ce06d40ba84450752)) (q (ReplayFast.packedGroup 6 0x51563068dca957f1d4c3a881c10be2171a558d455157e19a455854558cc2197c55a54538bf618920f7c5fb03dd2d7e1db8391055e0f545af882aa7b70e049ed545188ce4c5a8c7c69d231d513e1db8569232d35261d0865f1a913eee1e38fbaa2cf110c8b3470b85ce1c2aa26c15b1ccd512e12d8086a893012426950c5a6b2431293ec3b90ad649f49bb4ff18fc24eea653c5671fe242fa556c5370a561332242cca7155a12145584ca78926123465344918922125c55551b18722197c8d85447825e0ef412554458aae064a874c5510a0e43a2943d2bb0d1a1d4c94353e5855e4f929d5d3ab07b9510e1cb865f21664452a20c6d30f6221e2970c54914ad0c4e221858302ee1d345f080c91f121a1433986bd06253f9e3398fe6a3071a1438b876c80d301a48c152b387863fa20c0c54d0301176e01a85daa3930e6c95944b181c64b8215dc2bb096101461078050a1730e648e444bf872e42e2033c067097d4b061cf92c09a93151c6a4524d80de4932a1fc3fb023e008a84cc3bf17e123261ca88c8a027159c84c858a9e8713b4a1b4bf987720ed41d98bf89d773a9c20d8eba99db3d0c6769012a87b0e843ac48c99192061214dc585053606caa1dc4c322ed22be4579186a1af0edc89b4fb79f6e3bc41c090d6a3730edc8dc536b81a64daaa1cc5350a7a120aa1bc06f082950d600b800f01814ece30a85c6a75f1344267871d2717011c202522ba5ae105227bc5c7045e4eca14dc29b013616149d7429b8136161491584f7013616143a28795266e1b9c14d938aa60b4c1426a538b8f2a4e2c99b429b8b02120c22593370cda0a6aa19c5370a56134214dc3a928660a6c9449230a86708d437f83569fe33fc44725099a13221caa18c567217d50be1bc836f05e150b644a918911a950ae2b383b90726465aa14c0571199509e2b383b9232d50962c7942388ce0f727eec01d0026031215ac2b51fb948ae36c922aa6f307049bc54218ac61db2190d0150641506e12682df1b8a34341078d98a7d30ee48c753cd81361e525a6c3a716994e2e3ca81b507521c6c9c58b4c89ef161427b81b2823f12ac08f53c380fa05a290ac2b524294be6211908a8dff05dc97c44f78b0a13dc37f81b4a75f1e54991c681266d1bfe1d281a302ee04945ca86ff0e8a443a915d3370f2913de04d8585036a068c075817709ee4c8c1d38b4d0aba04943ca8745266e1c6c88792252556102491553238f2a0e9c5a68125266e1c6c991804709a54e9e1ca8184a70f3abc7d681511ef54de60e2826aa6ef0e5c9c94a6d8bd61a52190ca6d064229aa9b8c1571f594d9e2f085e505e14b6e96d8aaea6cb1ca46485345872a0e4c56d5343877232da99fd1250eb14cf62c081b2a6730ea4389876c9fd3159c7f4533186022db2997c55f08dd4c8e2b186810cfe47440c9531f8ac211ba982d15f05e94b6e2428ab2a5030ac41e5832ea4f3110c92bd25922ed047e159811e8ffb16cc3fe521f876e0f6a582c5470a92151458252158e2a3f728f3c5470a8a2ad2811c4ff0a0632c2716d2bb0d292b2e008800f01d912f625e8e2c896f12dc05480ab159540661d293389fff4de483b4fe1990e2f1c9688af29f870dbc17b424b8ad2092c0cc4fc1876e2e927ddd3130f0d0b7e16f931e9d971d3c1588eca9ce706740884e699ce63f047dd8209042a39a27e0ce73042e08347344fbb9cda083c7dd4e739ce63f0410282111cd13f0680c82071d3939ce7f08fc3041639ca536c493090a29b273fcfff1f82082410a8e7e9f8339c41078fc09fff3ffc75d8207204547762fb8622a0670e041b982f6a02b40cc8089015042e39e2819d0331d2208347445033841e082c81951cfa1ba4e9a278c4f108fd026e04d91cd8b0a06d28c8c5470a8a2d128abc393072e264287bc5472761436e2a385451911421e86e919ea0a70e9c0ba910f26460e327f8c8510b19375687b83dc99db09ec8294ce98d064c0a65bc39725b64ec25f2d0e3230d170677d82411f9d13de1d381750b824c946d74321891a2de204dc841074e05d4358857f0e9e16141e8931d221e0c8404d81250aba1bfc17e84f717ca23042048743130e1c548e74be58a1e102424187430a6e10bc38a84d494cf0d3c1a28a668e6734d4747815d1edd1bfe0ce8be48137026c1d3874f02ea0f4488786b1263a0ac43998737071a4dcc37f485f9f363a3c0a88f6e8dff0e9c0928b4d04a64d9417b4321972a026e1d3874f02ea0f4488786b1263a026c8a580eb24620c8427b8ced19d10c86358809b24624c7465b82b11fe1026e37f83a70e9e05d41e8910f0f12026c190885f19db1ac42bf8cec90bf03844448dbf26850c8615886b1263a351482d833b06420bf40658dd507ba20b4871885e9bab0e9c5a6809f07ba20c43e880f901ee123403d8b8c8243487c746409b8d624c741e881750afe1d3c04d8d450ac24514090840706d5026e358931d074e026c6ea82fc9a6b40c4744815f1ed9026e1d3809b23a22d32090c3a702ea443c91e9325071a0acc444409b87a21ac498e83a70e9e05d488787890136048439a87311a692e6e1c98397150904861d381750d6215fc5cd409b87a21d3c04d812085af140c03e8493085904861e881210d624c741d381750e9e48f49928daf071a1d0c16b90871699431e9b883dca10f1614023840924ad) (q (ReplayFast.packedGroup 6 0x17ec10780571b9248fc6a780f301060cdc449925e8b47077c12e8e2900e23fcc6e4425d83be37240ef825d1b4e247c34c83e884bb077c001808b1bea116469f946f1c3e00fc0168d250b5a083c7ed8d4f247e37220efc08b000634945e5825d03be116469841df9a4a077a045cd25011637d40efc25d1b71022ea378d250b4600fc016807328de000c2f584411a4a16b42e791af225622342d481df27ee022c36391dc83bf173c2d485ad03be514c6d341df8b9e16a42d681c1276617bc7158d8903bd16a601f80031a4a16b42d4820f04ba369ca3480711fe600bc71485f90d9a187a2f5d46f007e34942d6853d16f216a412e8e1f041e369c48f861500e23fcc144922a8b5351bc01f81c11b8a372410785eb27663662180c6cb21a500fea378d25060200fc690825d1a1900fe01f9202811734943a98751038217ac12e94550b8d00fe032803f0115168e70f825d1b890c06172830089d73fcc1f4c2892871022e21b808a86030c040018d250b5a347c6918d130b96115c27583e90f8d13ae68f85fb0bf2342469380711fe61eec9e38b8c8603000c2d682e51a3e344c2fb8d0d060233f487a912b111a1f1a180c6991a4a48fca1c42e5807e4942145c20f00ae07ba140ce1702c637920efd469005d075e90d91192351000e692800328ee381a001c1df1bde51bc70285cf0b5a000c70487a91b75000e0018ddd28de38140ef8def0b9e16b43a9874f0c1a13ac0eb86c70d8a36f412d828b1a76367ca32946083af077c0e087510ea618342e381d703aa51bc70280031bba13ac1408e0b1bde16b4314888d111644ac91c8d5d05ca17ec2fc8d9f1c1a01c49468d6902ae498c68b42e59c1637bc89592391aba14b429c82e50b521332172cddd1c0a382c6f785cf07c21d3470686f305ca499c6cf81bb117e0c043cf911d0caa2dba172c37f070a0cc419980710d2d000ea378e050502382c6f785ad05ca367c9338071063e38340018e091fe636f2001c5f90de6173c1f0863b1b762234895888300064612172c2811c16077c6f782e503ae51bc70285cf0b5a168c3d4c88d22565184a3a45a3a8a6083c9288d1685cb51bc70285fb0376173c1f085ad0ea614f43a8838b0a6a14b40e091bb200e171c7068d5d0c1a1bcc91c883b1c110a06a378e051bde16b43a9853d0ea20e2c29a852d038217bc31393b32376171c6ae85f50c1a382436494631c1a367c2e7837f070a3774198820d060248345b488c71a2e10dc70041dfa8de381469285ad03be34ec17282811c0d13ae10b820d1b7a345c8fd8d9e85cb1d4c3a68a6c850337bc3a6845d19ae37bc2e79461225622346dd8e0908ba383c5ea865f1b7a1b8466941dfa8de38146f78d250b5a2f2c02291f31c0e077c15f85ef1c1613ac1728d5d24720a0441f88b90b46197432f8bd489d751bc702804503be17bc70585b31796381c6f785cf07c234942d6874d28e64a2c5cf87510e9e1ea42758e0c8f53362437985f911161ea45ac89590caa1e7a3d4c6570cd225943cf45a98ea21d3c27542818b9e48e43d4912b0b520a02a39cddd042e345ca398dbca8ef09746de54759a76096c6de53f78ea61d349fb425d8ea61d342f5825d0d2951ce12d814ca8c300cca3054679a4a2e325b5c7251105082e6d2872106fe0e146f0833104160c045b553d18ea61d3c14593d0a00f01248035203a4064a2e29c852d0999480e3138f409a4b14f42968471179611ba30cc62122bd16b620b8619240616b230cd28b28de105c30c8df322be188444cd46f1b89188629e852d163e512c2394619a516105c214842b0c3218841078def038217c49d98d9e8c4337bc55f860d1c122afc2fa88990c42186a44cd15f089a021c11b888d1132186c31d86c90cd5186e7038b1f1b79186694587530a7a0e2c29a852d0382172430d93b32376367c6f7837f070a0c94a3382e709820cc46ef93311c3516b6945946f082e347c689808722be16b430d85cb0c3234843418b9c8b5b4a2c6898abf0c1a348c20b915f089a0c9415f8087046e51bc68f94730b5a16bc68b84250d9a346c2608d250e1a22dc44d866b28e151ce0e0928b1a2617c49d98d09157e183469185350a5a1d4c29e838b2376349ca378d1f1a2e06ec55f85f5064a0afc2128d1b09823494379870d11661e7c31d94719a422c7c686528ba516106c21184172406345a945d46f2516347c20b9202a8df07042f292bea517107470251dba8b6378234bc52d0a72041c01184cd071214f427691db0d2e0384945546d805a3cda9d9c7530ea24eca6e5c6cd1b95184e3a8874f0c261cf2a34c7510e9e51a26d0c88d22563682740c7510e9e3a02a35cd17084a346aa34c61109d713ac39e5457957e515c2e68dcea8af36f421494570c45519e2e68e0aa8c71d443a69462a8cb4464a29546385ce2202a2ec1631c254afe3a98751257d48fe022825b23a136862e78423247d355e6d0815f1aad34ae01380291a5549266d3802f1c2a015c21588cca41b48349244d61957e17c43a9853d071614d429681c1237618346b08e350d9200ba6b0cabf0c1a0f9ca318e291b52172c02b88bf08565174261815d1ac1518e36481631c2a130c0ae8d5ea8c311741f6545f9b521b846d6545d9be2385c3068abea8b7055c6b646218b961882a2cd4591be2106c7005459883e10946f754578d9a) (ReplayFast.packedGroup 6 0x361430a86071a0e36b46ce8d97a45e34a2683ce3b1b5a13ec29a837f070a14e46b984f90672341a6c2c4fb03e238ec0018d950a6a14e492c8e270ba2365c1f8888b100236146b984f9241e23546d64d8583e249646cb8d85245e34a46ce8fbf1b5936760018d951c76389c2e883f1111a1fdc01581cf057e222c40085f91b0a015c94b82fb06a5365e92c8d971c4d07c6a34861103e2389c92c852d0a7236726ddd2591b3b481426641f1a8d238740f88d97884a383a0f8c8c11ae636146cb8d29237a36b402e80031b2a08242e881f105f63a026cbc8c11ae651a40ac8e1c9b0b37b40468d291b2e23046c24d979c76365c04692671bda000c6ca8d2904224cc46d64d979b2e18540468d291bda055c0b18d731e8638726cbc37f070a0cc4460832e9b0b055c6b94d61911a514a6afc5b30e7935461bf83850e420cc48da46e5800636543a987511bb202346948215040e389c6d68d85038618243728d510b8e178c6fe8e310a7a14b4707846f01e6107422b8aaa9abb15cc361918b12fe4b3c39b873901d210526a7c3b7072a15246a6d3590309352e1a5883c9a83129c28384cc88d3064c26784d1008e17b4234840486d71ac41b54d3f8de2454223ed17521be11f269ec497232d34ee34985e908e12d9e5b3834b16ed01566cb80549a73004c894445d9a72117478684571e15117622d845d211534e684f8f1708b2425269bc497284921861dc85670a8e2182233c549237e119c6924d31892e163a695c3d90a8a3d9a0d6c5cf035934961ca828a97170f2c3c24b7f87863e0a5b7c56721792da61e1918e96b33d1ca0e90628b77159c2dd4b1fa5421622567c6ff02952afe1e2913694e34ee41038215205129b612090468f5b1eb43ad48c78712231a4fec34f284525961db911492b30ed41ed48cda882163a463c00304d522fe1ad92068c5b0e7c31648b5a20e066a457c15d1eb922661cb920690c30e5c28a483da1ae437c961483b89fe1452248c549072a513a245c07b1ccd1216242848b09211f4e2c4884f10f1092e27f813104951f1e23383d88f53026c9b647a18f124eda34bc67f23410d561e083548c4313140c9461ba5321b9c3b64619875e064a301c79900ed17be88281828bd70e5c9da45d587723fa22ddc48d0b1916b62aa85750f1616722d4d4510b1d168e45792d089d706f40df87a488e70a8c79643ed8a9e117c4a2438b855e4fc218fc0a910c10b9608993ba85170ee41ec42818e0e044c5f9425d8c9e085e04f81fe841700ec9a341ada1ea106c0d641df8b6616ec348408380a603cc214808281171744311404d8742197c2a3875a804f01340018acf0f41000e013800328de3812001c02703be37740458e010006189c0b08d5c8007009c0018abf0b5a1834704820b1b76186a105c02700062afc19282bf1c16173444688b50e1a1bcc3088e0c83bf022c0ef408f80c629c2045c02f004e383a01fc08d1a5100a61d187d31289009e172803f0006009ca378899163e387a013c08b0006009c30c842f03bd009e0e080030be24ecc6cc8003157e18346e58325041607042f893b30c2e023c01485350a5a1d4c29e838b2376022c173803f0bea16b402b802701060cdc44994568417000c01f94708117022c6868003157e185404588990116000c55f85f10b5a1d4c29e838b0a6a14b40e091bb0c1a372c6da8d9900ae23346e9408b807e000c2f887530a7a0e2c29a852d0382186458f8d211bc651bc9d991bb085e387c6b09248805f166c3a24029807e03d46e48bcb1a61009e30b80030be216b40148027179600bc6af88cd200e378a013c0030be216b40138d2b200e082a01fc03f01160b94686408ba8de000c310944b0c3200fc2f881c1276610bc2198d0903be33f468f8d1108b608345c6403f8c9e000c55f803f0116102430c420b9a7a34b46a094291a6d022e0018abf28de1834376403f807e000c55f81df04161b2c10b860d0115085e3018280841700fc00181df042e17c40e0946f0ea614f41c585350a5a4ecc8dd820b1c49085e01f80730c9e000c55f86170d9e102400185f10b5a14f4296853922be18645bf8473278e1c2c803928483bf000c2f8804d0a5a14e44fe408f80e60e241c5837f28364f1a045c6cf0d96388201fc003085e01cc3278003157e0c942f885ad071214f41c5837706fe0e140e0915f0c3250ec26082f328de22649d9860d0dda1b3ca0d8b7e8007023c48f807109d651bc6e281c1011e4ecc2f785c924ce022ca37803f00e6000c69285ad0d9e36e422b946d225622346e781df278e0c7c6e985f90c3d077e5bc8d89088251a46e9408f811e36e4001808b0b5a00fca37808f1b8a1b3ca36912b111a256c6cc408f811651bc01f80030b5a023c6f9802d0baa115c1f6883d10b2077c3a6874f093612742c286c70f2e389a0efd46f007e000c69280f301ea353491f8d3c811f022c01f80031a4a16b43a9874f0d9e172c0ef8d9d041e256c145888b04ea2004a33845b1a72023c91f85b31a96400c6fb86c50dc237f20efc00301161b3c01f85ad28da44ac446895b03be085c6cd94630f8e17e46d594692515077e2d6803f0116000c367946d225622344ad84571a4a2e2c88485f728bd022ea37803f000634942d687530ea2070404581df1bea387c01684591a7e0974714860d0b8e17bc71585a31b4e)))) (q (q (ReplayFast.packedGroup 6 0x3cdc70041d7839a000400181d71af6000c6be800902c634120ebc1cd03864ecc0f78051000200fc0f8800903ae089c36393d104b237dc3668dee84b3084c2e4803904b20b246ba87f7111a46a41f885f71a4638d40ab88c11add0b2636385c90e9a08dc16485e70d2638cc22685f722363562164c53d0a5a1d3423782c91c521b3470342c98cbe32aa113c1c3276600240eb82130c522234895800903864ecc2e48ed502c6344a0ebc5c91bb6344401c8215044e075c37386e11bc637746f284570bee3cd20ebc039044e17243a68cbb27a237942fb81d722123cd46f3888d0bce1fdc6f186691ae9089e36393d11bca17dc36481d71bc6179c6f341f1800236d402881ef039a070c9d98db911aa00fc01c821309b217243a6874f230a20fc8959123111a141431485850d8e1e420f7c80d00a10736028808d09ae00040288b81000607bc0e68d7c83df000c109820d1aed07b68f184ce839b084c1048d9a80cf377c1648e1880a30144033803f0dd21d343a7879280cf014400087510e9a02340e68d33000636d46bd80671a1a36f41088b63083a49646dc41cd86ee0e149b392bf0b7e18d2045c34516e5019e0018db51af60b246e7405d800601746be8d910596355202ecd6305920b346ad40518006362c0008de1011a347c108802b00a2369402b805d00ce38948e288030fee3e4c7118e05084e107470984c11be5019e6f088c128b50176000808d00a236940018de11b16347c108837f070a354471288c11ada0cbc17f40519a3e476c68f88d509da51746f04031899617b4177871e801347ec1f44001807e000c3a78a05000217442e587711af646b46c64001800200fc18b81f10f761b94502806700ba002417d800300a200c444687f71d02364c01584e8806317ec3a6874f0062188a028ca05007e0c5c0f887bb0dca0004033805d001235840e6808b140a00fc18b81f10f761b94000806700ba00242fd81bb0fee014444141cd8dca281a045c3170dca28140008067039a0172028c03f062e07c43dd86e5140a0004033805d00121d3c5c285fb00061d1c312888b1126200419b8d530d3e089c7048d8f19f200ac0e7887b01060e64028400985f6019c001874d0e9e35dc6cf8da91b3206e42e8802b0d9a07b42fb808b0012223444787f710b23a0443d8dab046e0734441863b1b4e1b9c3498797089a161424c41cd8e9e1c9465f40678006083c10a8d7680bb000450286e5007e07c418b87bb00061d343a7805d1b1e36a42fd8057252e20043c9888b0d8e022a02ec001140a1b9401f80030e9a1d3c2fb806700ae4a5c02e88011af60be444586cd12b61e4c3738d8c80cf28142fb80010dca0c5c01f80030ea614f4296874d1aee367c6cc85d100561b34045888d0fee073c43d82bf046e019c69681cd1556369a033c317007e019c00041ed800635dc01585f70d9a022c44687f710f608dc2e881cf057e1ef46968067805e23146ab405d8bee4a5c400888b0e9a1d3c04580318d8e1e4a000c08d140a1b9401f81f1062e1eec19d80030e8e343468b8d091a46341467b81bb0bf61b342e8820901162234445912b0fee200444e8a6b19fe01ac018809f012607bc004800100ba073c43d8d01073208dc4608d27060e07b413c83d704ea474c15381410dce105469085bf24a6019c0238d1287af1d1c3a78c6718ae1dcc34f83d7110620ac37b8822860f0e6400481bb03d20c1c15784c916d61a8a264c63f0c7613220f7c0031a0a08242fd808b111a1fdc018806b111620042e881ef252e09d417d8e8123a6349c907819d1a0100c60018d050ea614f4296874d19fa00c40e6887b1a4208dc555c6e71a761a3a535c27b00b607ba502c1f1140a023468f4a0583e2381401f83170f7638840018d8b1b4a081c372802b1fb60cec3a2874d0e9e2dc45c18b8514d64ddc9d580f5105a2c643f081a91de22b32372c03f03e200bc372480d811a135a3ddc7bb1b8a36f44068425140920363dd880c940b00bc6e0480d9b8a000c6bd8d9904122e023ddc74d0e9e1b843c94771800617442e68d908dcb1b947028e130832109c6f984a51a3d1b96a2c84a509af51ac214842b1c01129603291d6862f0c5c01f445597ca20b218bc07111aa14d429c92890f760c5a1f4c3e9123d113e2a788c8862f00bc27c41f1807e181c2968539005e36ea081c0031b3235ec1038d0c807f1b9418b8e1d007e040c71386070229040e01f81031c1e10a491d8d2882070c5c70e803f03e238ec0018d950982130c71c8d651b1245842ed403f9bb2383c0468d29007e37f418b8e1d03e238ec67d87530e8e1d343a784d71a862e0c5c28a0516f2115422b844f1c62098c3fe86950d262eb45ab8f430bce1b6c71391871ae638e471b88d90de636243b8880d1116040c26f84a4940b00fc0468d2909ae350c0018d951bfa177401c81f11c761d4c29e852d0e9a1134237900504c62eb48958e27111a17e479a8d890d8e417c71c44d79c1e37f429e852d013e03d422c8471155500fe6fe84d71c4e108c01f44d79bfa135c694841d1c1d135e303852d0a72019426b920509a90c5e6838dfd062e108401f431783e238ec68383171c4e181c3a987511b0a28142e34d8589f614b429c85e109990c5e0018d951bfa17e420f83172351341e0f88d850c2a181c7138d071b3a10ac6cb4d9d83e2) (ReplayFast.packedGroup 6 0xedc1dc83b312aa294468289d680a30cec2b8839507b220b43f084a709f204ac028814112aa1eb4288892103060b8e3838cf680a315c419d84a709f215441ca83d9105643640e2801b004205140bb89170f22286c02887750e9e2eb41e8854105aa0b8ca1947758aa21e4c67e4051970629440ce80510ee9326e32790aa85cb292417a89330b72005401085c50e3e0cec1ca81c70382326c39c82e1175a33fc1ec8d09105a1c1c3f082e505ed326e19d8a4d16d7349c170c2e1144f0b8c87449bb85ea16e400a80210b8a1c7e38f812921d124861ca8d09149123be4cf894701a6241a44ec3a505010bd649988ef14920bd444e8bad0a9e24844c683a527fe26fa490c54f0596244a44ecbad069626fc1d2898d1a3e28f4974891285eb006c010814705ea1e3468d892106760d1444e89d292430bd41ca81c7038226ec513893d076a342449083d8944f0e540e381c1076e4b0c6848921905a1c1c3f093bb02263f0c9b642f58042006c0a382f513760cec44e89209377153c1ca8951076e20f464d89ba85eb289c9dd811305ea1c1c7c588db0f6a0f74010801b028e070c19d92810bd6274a513c0210036051c0e187e911b62514990833b25020a041d28b6a85eb070417a8d330676289c1db894f127621ae6ea886a944f153c1ca83d9105a438c513883d129e510c49d4d33838e070493944c9975a06aa178c707105a132417a4281838e0704178828105dd289e4c2886b144d34be697899294570ee41ca854f1455349e1dc8395038e07042a78d092656135a515cd091cee135a477c933072a16fc0db85c50e7a349c52683b911de2924515856b1a660fa469280291a1220ac2e990d90ef242fc31d87270e464c6a699c1c306762c6419a4d2f8a9e0b2c48d4d27926629346968d25105643646934d2d868a274a693ca2b1b02274a691c47f080e00025c1c5751705347e3c68f629a3715d494a4d138dd23a8a5c1c78d23012dae5c1834516d5342694e83d8975b05dc5d64d0783e220aa682c3c90386071c0a08d2e9a034f343cd4cff876e0ecc49f4cfd8ae2375a67dc5470b1533e69dd8cf7822643a23edd3e30fb532ee2a48928995704940d54c678f164a6262bc3a7288930562a38cb697cb00046d84bad8e9e0f448874b85872626c6053825889df13bc28746198ac61862490c92113612e0e4bd834512f126c64d8834b138d2de6286927096e31de4365858c96d7275c32f89d096c73f24744820720212d5e34583ad26f12c660e1801b0042071c0a38c1502952bde4eb897925fa272a4c4c989230e284a566c33d07b92ac641681cd8fc2438c0e649119222034c4d14aab832a06aa540c00122cd29fe0c391a294d70edc1dc8956940b005400f8f310ed603124bac015003e03046e886be80ff01fc9dc495b92aa0f344d549298736326a490c341068a26d2462c1750e9a0ebc887489d8b7e070c2e281c7065e0cd41e5873c912720ac288915a911b25d408b892091073f041ee487b8e723d9241fc36f065d20361e382a0900724cc053898c8e6b1cd41f847f78d661e1a3decab114fe2a0432e8a848f771eec7318fa102ba3d6a3ddc7bb1cae055c7b947bb82a6054474c4299853a0a6406f47b3802e003c06147ad925206623d1c55107e644c42868537099d1e462a680a911911dce1db91d526d508ce1198fe68ee31c6c9a7933689fb13f43a3c4930b1d1cc62a2848d289d1c9641883dc8dcb13fc2c546a3817e49d2314c7350e62171a312c4ff2319188e2b4936a8b930e5c85983da8a6b157c8c1874d02ee16048b384a90886120c29a822709721db22d0c3af0ac6048c8a045358886120c11391768a5b0ee4a0644e9845602cc071922289af0e542f78d248993044c7f840a389a2028c266446f8f6603f21f8c57b0f010fa61dc83d78722153c64d433f8fc2438c9dd91030eb10cde3c583a90ed10b262ba85550f060b243c243178d7a1adc2e342658056081c02b8af7252d095612a826507190c1e03b890e851f0a3c15442ff8e36489499b42cba6424a7a164c60b225a19043d14259822e0d2c990817e844f190430685c683e315bc02e41ef8fbe23440e641d787ee02ec23841cd9de2251404f80678c9e4b2a02ec3c521ba43644b187790196014634c92ce807f1d0c765873c8063151c2b38fe90b160d6c99f402f8a8e159c3d6401d80864302004c72d0325000601f802f00120004001875106ee1d341c28031001200040f78003070a0ddc1788c3b00ba012c0e681c3003a014403690ea80a307bc001838506ee00041788c3b0e9e32fc028853506fe14e403384f9066632c46328729067e37a2033c1ef0a6a0074004800100060e141bb82f11876017402581130e9a32f43a78cbf039a070c29c861300e2247c0119231167a4b1c3ef93bb023a2bea00ec009000207bc001838506ee0bc461d805d0096044c3a68cbd0e9e32fc0e681c30a6a0dfc29c8017003a019c7668b3d03ae12c40f88613258e1f7c9dd818715f507c61bf81ef0a6a1d3c65f8001070a14e427c8333196204d463241d78b420ccc8994067923e00e4258405183de2e0201cc107252500260f781cd0386014400081d71bbe37c49d98039111a019c4608d6b02ae346c0048dc080cf000c6c38ddf042617441f88e1a8073000c6c380391bbe084c2e8912b0fee073c03385e71c2a)) (q (ReplayFast.packedGroup 6 0x21021b5c17706d50956001825483af15840eb42ff8ab60bfa4d0c3911a9526761bc93da93330d049f249978aa233f24c0c55116f11fde1e787f692f315446a04039808600e24bac55f2305231e1bb88c6929f19dc985492f800635ea495c0031b2909161cc82448b6306ec2d8430d87760c320fcc5bf03f10d761bc92ea84fb0d7413e40d5999a0352491c5791f7924861da939e89ef4b6427b486d872221b2488c39125710a2614493e0918b0f2c9f6489d82ea49aa16fc00305bd1fe61de87f8911b0eb49ec486b87964f3a3e3c57b0c521e0a3ddc74d2821189e1d786010d1602fc11c862725bd1b162038be48d7f247c19a46218a8e2e7a137c22b04dd186e3e3858a85b3070c16c42c98f160b22248c74d27f507fe05481fe866301f42448eb88183030448942f5879e0e32178c54b281508862df85b90c6106961db93fd21f1067e877923482530cf4157822081870e541db856909220f6c0788ba48183030c3a680c1075a04a40d7910e82530ec431080c1075a170c2df81c50382186c1e683c9033e06940d1886b02521b1417886bf04e2193c34587bb05ea223444e8331133e4e64491489d943e4e6449b488d94264e6449747bb93f226644f583318ace2dfa17ac621066229342b38b7f05ea151450942f58ace2dfc17a43318c4226b44cf89971346159c2a283308e7f0e5486246bf8c360f341e4819f0346069409486210b8616fc36280c30b8a1e6439f888d2752070c80b8f9f20ce2d641848996825321ac06083ad038600540e2801b03821a041389379111a1b8437486bf0252061c04283571cd2259c24687ba8d7f451435f488da34225d2435c0c3146d20362a283911a79188606083ad175a186a094c3ad038a070434580bf04e103060948015003e030406286210c3623140d292a48c43005400f8129018223140619155018606cc00a801f0252031422180c1118a05d40c6818b0e9a170c2df8bad034a068c36280db0a81186e06181b286db0ebc2b1861a85d315248664129818606d409482a50186455446242c787363732094c0150036021406181b5036623140d185d68187006c2aa80c3118a0ebc0948f3106da064c0d482c7078e4fd41528c1c858f030c1d781290f1e1dac2aa8f3103524a641b6819313e20b1c26285ac858f008400d81451a5a0b1c4ed89571326287c09780ab06ae3b6a163cd2d05d20b1c4a842e99a5a272c4bc80ab06ae3c22163cb7307262632094c9f10186231409483cd078e0f3c6968a4d12a20f7441590dd2652274a094c0c30352008400d80c3118a0b1c1e581450f164fd40948c79129e04bc4888f268253030c163878b2342193c4f888c5079634b42ba93f502520ec41d7855507ba20ac41890dd0f620ba434c86d3091e12542ce880d0c42034c07888ef273e374449d46219e8e4ea4310480d927a267486b840713410ba6010801b028a34b49fa81c3101a0d4c174819327523e7c5ac8802901b070c80e90851e963ea413d8803927a04bc4cb42c781860b1c46241298186231409483c918ce0b1e1d889a7149a28f456c89508253030c63388c503520f4a061c9f10252030c4ba855510060b1c33f847709821d92163c12901863cc416383dd105a1f84437880d125626045c289b8901b4e244994803835615dc06185550b391e4604293d6858f34b40948f31018625d43a681c503560b1c3bec3a90dfd1dd61dc83b513590b96247938f271104a60d580c312ea15543a681770aee04a419d83dd105a1f84172838f0eea24cc6e68a168eeb4b34221915309661502172c12902ee1d340e281c7071a0f241ab412982ee030c2aa874d0b8616fc0e281c702522eb41c683cd07921b14696903905ca4212094c17712ea1d342df8015004217141d683a902520b1c7bb90391e12223415380a7015624ac6d8914b24621cf458c42c78042005409481c110063bcc76b82c7137d1c7e34592ca818706ac0bb859b0b2a1e2c3c7874d01861e4438f910f07521dd238fc1ab0b8616fc2e283b1079a0f240d1819f0d8a1cfc2418533126602a49cc89f90e3e271c9b28f20818705dc3a685c30b7e00540e281c7003e030406183ad16ae0e343be81a3259d1e460d58a1702ee1e2c3c7874d0b8616fc0e281c725961d841c683cd03461b149674775926627c44df80a9072a096238fc9eb13321a744fc46258386071440642e586de0ec41e6912d054e0b94345839507b6132641687e12712285a1b6c78f14090bd646283c905ea2742198c49705eb163443f87b521850bc68a2848d092e284a172c923125e1a7449b42cb8fc221d431242819baa43da028c2f50a0e0bd4499805114920b2c4dd81c3038e07041728a2b05020bc41b783310e7234ba178c1c114560bc44bc89db0b4621ac4e58b8313a10bc61ca83b3262e0bc468442e5869e25b2170c3c927450b2e17a85b9002a00842e2871f1492014444e893280a30bd42dc80150042171438f81ab12660bd419d805102ee1c840e282e105961d3c1e88bad05aa289a170c33b16d62922165c1c50382294448d854f0596264c1d2836d0f2200a464d88c880a30bd42dc80150042171438f893305ea01443ba82e50ae2129c27c879105c213223c8c3b3077229ac0a089da8eeb0cec1ca83d91a1220b438387e119f1014617282f5126616e400a80210b8a1dd4028871e8eeb) (q (ReplayFast.packedGroup 6 0x25a441185470b1a2d6411d80f30431063e03f80210d6a051404482a30386071448d88f726ee20ac41690e3230e241c9bf844311e64f741e3828d11fa4b5c09a890a828b01fc01091350dce346c0d781c70b7e1d3c2dc85c5079e0a1c04482a30b860a3c0d8818f03163fec0a289e72082243c97e8a10828b01fc0108d1b035e071c2df874f0b7217141e78287051e06c40c791350dce062c7fd82a303820514480897b136a277c24682f8828b01fc0108d1b035e071c2df874f0b7217141e78287051e06c40c791350dce062c7fd8089054606dc41690e3028a26320dbc02100fe346c0d781c70b7e1d3c2dc85c5079e0a1c1c783db076e25420a2d187142d02260608a4880ff008413a80c10b7e16e40e18015003607041308585036e245c5208971060e29443cb8327028a0f1c4ad89d716f22824044863300fd0c9e0e1801500360c9a0a2c9170b0a06bc1a189f5221e05141c7834903610d0e4fa827522ae0d0c4aa895b06922944147c0eb051d0d260e181c50ace0ee41ed882b01d643648bf82a0868726448ab84970ad2438439889650196286c415883321ba436442885910b1e0a3c52886c524fe1374517428f838607141e79352836f06dc4208260836f00841e6817701820984183828f0b0a070c00a801b0f2e25840db910f064f24ac1a18dac836f0aac1308585036d0a3e130858503660a3c1cb82610a8e161401080c10386005400d83cd060e1e5c1938145010a24ac6d68d29040e23d44b9848b12d50c9e2c28797079a170c2dc8015038a006c00f868f06924ddc1938a4513263bbc8294349872e151c41690e328160d2432f88f71326122e24b9426869320b4871882b21b22624522856707721de434c80eb20550c9e1ee937706962712183c02104c21614060919a858b0e5c2a384970cbe439a147d1cd04c3098414780c10f350a3e13080c10f2600843a783cf05560304193426184c244d40104261860e030413089f914a2291467b8a6b072e255c1ed882b105a437487190d7240e28c41628a1e84c3030418382ab06920984245828f064f0514028c05113e10a3e06080210b8616e40e0828f078e0a3419389eb13ea4b3c34689df0cba403a193c1c1069e0d5c7f14261804203044b88961064e0ee4130828f051a4b3c2a589668917005400d80850b7e16e40e181c10c6229c21a4c0210182070c00a801b06fe24ac6d683270687081c67c4327838607144b8896126ee33dc5d242c58a0e4b3213dd0c3025e4d72130c39707b620b487180510b92193c5b580bf147a481c50b41b7875606d2010c021055106363a783cb221d008601089f0828b05d41d5910e8043244c06082a5031a06dc1d58bad0e9e05d488783cb04c217142dc85c30b7e0c9c00a801b00420b143c68085028a0d0c13d893912be04bc0698f2684f701ec0e181c127723a1c72786df04f63b221a1c01b004205144ae880309150b163a781750756443c1d8839707b620ac86e8bad11e228dc162899f0e6224f2162c62312a109862e285b90b8616fc19381c3122e26ac4b8895513ae034c1a181e711063cf42b4878d147506de0c682a5018201440d88bad074a098412f8913126626fc791896d069213241ee418d949a27c406082a50eea06340db89ab12e20b1451d863d12660e549cc854907b6286c41686830fc24bbc9d3463d93560b1451d88f1143615144fe85ba858b33dc4aa80d3069e4eaa0dbc0c1054a1dd40c68015003606dc67b805111e20214162854b26861724383864f16d6061c699896d06b247d403d88e8858b251c23e899e836f4ddc41690e30fc220ac86c8397054a1dd40c6874b0d8e08dc477893302da4e6477893bb1f16251404f81130e0e174c3278d33137e1c2416288230c7a19ac44b8f23036e28444769431106a17f43cf48ef854a1dd447788f1817e1a0c5b548efa6ee20b4871882b21b20e5c0c682a50d8e08dc0db88ef133e28444b388ed0a8e50c487b89bb0b9217f437985d30d3e445c86948efa6ee20cc428854b0b7628da474c1c30382344c734418d854a1b1c11b80c1036e245c47488f9072e45d4415882d106643643f090e310a223bc0d7890f0ace151c430943121ee1de42e4858d09f617f438385d30de61a6434f864f0f3e225c33591e9030a23c41d58b6b030e063426894330a6214e406d8dc70346443a477c8f9122e45d441590d921ba170c2df85b90b8a33dc2b9832711e6258c9a8922d03e223bc09886990a96242c06d85c9258e3fb4327859b0dd533f62a8850d0b3933e60428d2899ef06a40284ccd8d624e3264dc12f112530762b9933c974b20ac9ee8938970b125c6a449b5802a071400d801f079e258482981cb136920163ee880496f304d42038a2e96e719742a583b90b912dae0e281c1075609c25acc5470b9113e6253850709f12d5e2b892f496330f342484ad9838607045b147b9810e5122201c6f108061ee2194c403155902460e9937c80b30ca4191838c801b0164048800c94db36c446a4a2b913622da513c4a922cd203e334880e942715dc0d54a05854644324e9c3af284127462ba85510c6a18c4286878d0b390c4618e83110221272e1d08dd50eb5224e1db91151126510a4ddc56707720d3c97342cb8596472241ac3b90ace20d24dccdbf246114561ca8514935b3dd40a88e9a934f29b477c49a3832a) (ReplayFast.packedGroup 6 0x2d34140828319290c7698e814f20010a160478bc680631c5438e8707169a02541c481a90392018c04780c107920ac40ba80b903b2406408f801f03f60ce43908737006232820e4caa5011f03040d48285011e0e9c1588125169a0a043108397013e0f240ba831d21760bdc19d81c905be094c1ee821d11d62d7218ec2b10e0e1c7438a9343196e2e841da8b6122d20c22142c0c1074e06a45a6812502ea0e5c04f83c905620d3c1428abb07ba20b440890e321ee1c1c85d82f703920b7c10e825304862a0a142c34f013e0f24158806300f60f74416883121c61f4487b80f70e0e032c85d82f705be011404a832710a903065a683c901820a145a6812505620e9c5e1833b063a0a0406087fb013e0f245cf807b26ea1f44392431d874e0ac40928b4d05022b02142c0b90f8d03061e4819d0d720c745a68803064e02e41588125074e011417b871d0e2a192c3ff838902ea45a401082810fce1a540d4883524120a1406086070dd520d65cc80208c970ac409283a7169a200c193804505ee02e40d08281035215740ba82a5106a351c11a90010c9608fc44348359d964dbc37f48038d720c740ce8b4d074e0ac4092828103520f240ba80b3012a3b2c37f8daf05be1e5417b871d0ffe0a946ec47ff852e0a840e282aa8d732d3415883a720b61ae405983268fcf35143f347fb874e0ac40928b4d0502327a3f3c0b5064d1f1e08f828e85034cdc38d9348847f1c1c99b8b4d074e06a409282b1094e12d45e182a506760b9c11f80630fce0a040318ce309fe1f1a3f3d33700c63c743e3c063054a340482a423f9576036482887c71f9e29f45508aa7047e15942a3933f0b151f1e5608547196e0ed4546479185621ffc17b4283969a04942ae838902ea15f40a09189094e047c2a0864b0f220264992939701ca0a0c3ca925d16651e4605c82608eff08ac1b882b704d6359c5024775a3ea2d9a119c443075e25d42d081750ab61d342a08a27060e08cc2558021050e3e3c209801e8e630f8c1f287d68e2714c4130848305fa1af4a1b46df8ab22fcc7c5811311b21f9c8ff46738ce600821a0c341068a30d2355c06b119d1a3e2aa876c8d1b110c0ba85810ac20ebc8a5937f01d61e6489692990d0a1bec18391448b7715142dd467182c2394a335c04927a518fe14382a08c7b08ac150463386f24442315c83310a220ac86c83b90ace151c5b88b588113197404446298ff6073a312c5e70c86008200ac0150f8d188e00a89b88a6b005429a4227802a089a18bc015062d171e00a8628859300541644201802a08022e2c0151f750c4e00a83128b87005495f45bf802a50fa27bc01509ed16e600a93388b2300545ef44f5802a13d2264c01516b5122e00a8c96870f00545f04349802a46ea1a1c01527e50c9e00a8dbe861300544624307802a39220a7c015029d0bb600a82ec860b00545f14303802a248a16cc01525b10a3e00a8ecc851b00544354287802a4a3a130c0151111037e00a80de847700549894221802a19c20e2c0150d55070e00a92b083830054955418d802a4af2081c0150e25014600a913e804700548ce4021802a171a00fc0150045006e9218768802b08ec4b681c10386008400a801b010a093411081030f1e040c130896d047607040e18021002a006c042824d06b216fc2dc86350d36063402881c5030e007a0e2c261169a0d62081c26112da070c0108015003602141ac8103050e07140d981b5074e1bfa0c6c26112da08ec0e081c30042005400d808506b2342c143859b0f2a06d41d3818c850f0d5c130c02112da005400d8261010a2b62130c96d069e27c200fc1c10042071486a8015003e2d3406293150a6e44e211dc96d0042070c00a801b03821e42114c15502c23e5a10cc15502be397a107c09b1ec508267428215204d081e374934a836f39d40db9025040e3b020dbc21504123a0a0d7d19f21be430a0d2c3910349063e057877f25a105161029028819b41fc80e82091fc503063ca862b06ad02262a585c880ff29c49dc8fc7041e402a010c1c3038a008403f82a30112051435a8219019a2504480897b13f20304221818f01960a344b1838727ba1fcc39087df11ca4bb449281c713c6360416c89c6831f08644a0862525ae271c09a89e28183008403f82a3019a25ec4b08901011203042e185b9038600540e0801f0d2a03144ef866901563bb478f8ef50dd2082478d40cd828a008403f86b5043229ac0c78089072e0a8c06083db105620b486e87e1019a06bc4ab899325da24dc0e38a310ada43e40cd89db01961892066c3970d6a086453583db105a438c41581c3038a06dc11493dd078e033457b422993264bf450f40cd82de436486e86b5043229ac1cb87490d8e09d44b1927f245a0c1406685fd104618fc352889f04524bf450b4219838607141e6932c836f251c8c3893a835f02249bb882d0fc220ac86c818f00fe008435a82a326fe06bc49d92ed126606dc14681c7129249f46c0872105b224fa0e3c1750d8906de22192cf0c4a4b5c4a6893f12921ca4a1841af80fe110c04493771056436486e83b9031e008435a82a3038607142b793dd033249fc0f883c7051a4b5c0db8135035e26120dbc9cf139a137443041afa6ee20ac86c927f077215bc86e819912c605bc41988511062202c1cb8749060604d418283091446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144a98a07122a122418f83ec858f0f8407e842d108a1f3a129c62104a60a1627d8507018228b2129c62102de0b1c2b782530c9606540d583af02ea0edc2aa8005000224549e08285145a15cc2538f25258e11a44158125281a2702129c3e507c6094a325c6c7058e1dbc0028a0b090e1e4c0028a0b07c2246403e864b011a3ab2325c919000a282c03e923b1d710b1e32582c714961ae43108a4f18ce1e2c38d89c1132e0e446a58a2c8dbf001450342c787c20f8c163464b800a192a060c56d0182464c86b46b99556188631085088c97121c24789048c43188448a45dd86fa0dd4164445f879e0b22163c3970a96117a0e8c721039304cc4364005800a24540e8850d02fa07242a885dd14960b1c3c78a19147e1886247831e8bbb284c2ce42c78a1a15440be83f3035615dc2ce9151058e3b7a0e4c50d0391117e32e845f240d00160028508839300144a9800503921422292cf63149d07260e889150aee14942a8859d042e28643aa81c925fa4e243f0882d22ea17743c689af1e7226522eec793134a4d544c5421787e61b7c383866f155a193c10b91a28b6b153c0b6874907ca0f8c2b58531904a0a0a292c52503a20014284856b0e920f941f1816d0a9e20943ef938927763bc450c8113013e4ada292ca2d000a14942a785088a4b0744002823f0a13254c1f6c1a9126908fe00583b9072e135c1718d0883a3240c0e8857507da249c28685ad13ee153c1d185510b3a1e344f681c913c208fc1f987e90dbe236c267c7070eb6193c33743ed800a06a44a1423f8746153c7788183013e044c1f641d193f608fc0e889f685bf1e4c4c041c987c20f8c24781c883a3101c4f2856b000a250c0d489270e920f941f1816d03a108fe4fd84cf130200144a182df13da00144a181770e9a08fc3ef87e521b2213c28485110a9a42f44f0899b088603ac98a87610a6914260b6874b07c20f941f188250ad627946d889e1091e02a4230423f800a250c286823f13c2110c1f9931523460b1e3af87610d16134c00e8534847f05b43a5823f03020b1c2b58113136e279438d90e8899f00144a185770f1e33f216fc1a9124d0016002850d0b5a0b7a25fc3af05910c7e1f083e32712153418f42df85be293a1c4c3f3262a008c342930f044d0c7638d943285bf24542b783c5000a15543a6850d032a49c43c78407035605d416f89630fe623943bc8a2d050a1a7451f42df81a628b4142c3c5026a44dc4ea89f3135243744d0882b1382259487e898e847f0f841f283e30a9a02a441287df10964e24230848f13d900164c08a4b047e00142b78a4e823304948744005847e001408c8aaa850720ac9bb411993e60edc1cb811923aa0a1208cc13102de1d2414187310a96438c1cb8a19023228b2141c3b7072e4e0208cc3f312f21c1c0c387570c9e47ba002c23f05be1d240b783e507c600144fd83c502321f5c3f691370505046649385570a1a152c4f084cf255e2344a0f89e4800b08fc002850d032a0c7408c81aa863b0edc3a4816f07ca0f8c41287d710561fb418e8389033104662a58557076e08fc002850d02321fcc0cc913702560e2418e882b21b212fc957805d14650e261f0815b02ae3de42198e58823320cc18e800b869e25ba002c2df0e9214340b785af001600142d5811307120a143f687ef21ba1fcc87187310f5e20ac472854b099e0e5c1db85eb0f5a50340b0811901821f6445d872f217e293a267c92707da27841f99139017e134c29b897d0e0e4c541d091ec87130b7c0aa815102a604c40958113071227cc3a4850d02de0f941f18397258620ac86c88250a86152c25f83e1255e0fcc89c892d1d4e12ac05a80bb00ca007a1c4c153026204ac08987490a1a05bc1c487310a960fb41cb92c31056143486c87a3097f28845078b57217d0fb63d189e08713054c098812b11c220b418e89fb13ca2d5c93f431d872e4b0a16fc74902de0f941f1854f074620943eb87df105623443f693bb0eb2044c38382850262054c96190e913c90a169a88199076e27ea11fc23f0a2215b414183b70f1a28fc14285c908860b463279314850b172432e8a188507101c4f2423f922a27cc3c68397076e1dcc58080cb072e26a436183db259e20b4871823e84a7152c32e84be847f28fc9038a1883a3153c29288250fd207bc9de89e0839319741f6410587960b22060c3e502621382047d217051d00ae015881d0372058c0af815905a20412022c57f275900d612982de806303040d481c900c6151c04783a7056204945a68281057e05d40188ecb0dfe1e5400180011256359417b8417006a1c1c0228e1d098214246fe8c950bba3da42c5884310ea1eac871943d03a101161d3812500621bfc00083c909f63d041fd87c710060c9a018c1a90392018c0478b4d074e04942ae8045006213ec141823f02823c7211fc3a70aba04945a6804507921f1c91880471a8e08fc2674283874e15740928b4d008a0ac401887150e3a02541c481a90392018c04783c902ea02e40ec9019023e007c0fd83390e763c72072cb4d024a0e9c82d825305dd011604a83c905620bdc0228253010e0c9c3c884d5023e16d4298801f046a03940d340318e2a1c7438380c1035207240318547011e2d340188285287a2364428858b0aca0a0c18e873919210a0e0d481c900c6023c1d382b1024a) (ReplayFast.packedGroup 6 0x221208dc2a304560eac1e681771cfa36bc58781c5053a0a6408d934d056614e473942cf8aba032c07380e101f2014497f402b800a1b4c36a86530cb617e439586f300560b3a3e3c32703b20276225809c86c3110c53f83608f874e8413f47bf880213e23ddc327051d1ee6974917317a11ebe97693bd17a11eae5ed85a3198d00fe6d7803e84bb15641f9915104ba3b7a337c7070c9e13ec33790228f47125c2468cc48f131e2424b8bd88def001486c83c3043e208c3bc8777048606fc37b86a105864c6a3c4cbdd17462da45ec477f868a4cca3b5c3b316591d668698a2b0e19133e26787588ec32d240978c728e4b484426946df84421dfa340c3ad059114d627c85348c8f0ee486890bc8c630f3489e43238646188608686208c571e240fe462180da052a2dac6810b021d340bb86010886131c99742938fc2438c7788293128916be2ad888c8b574404a1a91b28b53158c3458601088602fc11c84cb08e9076e0ed87bf0f71169631593768a1311e4792417d872a4ed2002c00502fa1422292c3cb0e720da200ac57b094e156c3a68765225a1c5c1b78375002a191c3c24471894e5052216d31d09020bf21f2c3ff08020f8e18b84f922890f861da9398863f025c00f4005800a0c7a03bc79b00ed0da62bf86de86cf044c30c43638ad61c121b0c55d088644e41f984ab08e2102c05a423da22a08f4415430f85c618c205ac0b50176007a171c5e10bbe274a16bc65f1395001600284ff0a06281c2038a2c801710240c6400586d224d4005831f05c600142b3830f0a8e240c2c58879108e0f8416b840713b90c3e2a383e507c61d2c2b387c306c2162c43a90e30eb221fc3da83671fd216bc2d585a5061e17ac45e870c800b151c2b38005137a0c3c4f240058e961dbc2b38005141e151c2da858b129621fc3da8b4d013e14942f589e4800b151c3aa83e1121a162c43c884705ae27fc00283f30f2a1882171c369145a292c49a82e30ac61d340ba8f250896104402842e3926a002c18f82e30f760d8c2a28a1886c7002c18f856706c50b8e30c809f0e9a159c0ba82e31b622782171c2e31205002e002800b14710fb630c8563244a274a17fc12505fe1862005c369126a10b42d48a4b149e24d44f983ed147e24540058d3687db1e248d083ed253116a61b48a2c885b28b4527831f085a24544f9874f063e05d41cb89530e4a27041a58d37147e36c46e18a1913aa12342d4472587a21c9419d834513aa0f4439c8a348e4b34dc3d48a3e8dbf1e0c3c386b10f3516d61f283e302de15a43e1442d8ad210b2284c005036910b60b783e307ca1d242a387d710ea33ea11ec2ab04790da649a831f085a14244f9812b026616d439285430a8e04cc095800506d21b7c48c8a1d13b200c44e1834b1a6e290c3a2879505fa0dae2c1817508860dac0eb84f88dbf04cc095800b0dbe1d844848a211a6e1e2450a47618e9a05d42d0876b0ec224723b5c5a10e9a05d469b8757148e1d862c182fd09f313e48b347578b024a9236fc00507c21dbc1dc8799122a28644ea867f00622704a068831108e0b5c97b8a0686d30da452586df0772245450c89c1281a1a5c4198a3f0e63214469847258aca0d8a36fc1fd149d0da6018886f13b10d8e2c5887f0f6a0f941f183630f860d9c1b086de86c70da41b186df80160f62310c3e107ca0f8c6fd8df90f8516d62b285450a4a027c5a68621061e26cc1e488fb0a8a0c3c04f8b4d0aba02ac2da89768c43027c2ae89c912060f24055897d0b6b2e541d58193023a0a3a292c54505c6240c47f803111f60c3e1c8834b061d142600281b2861f0f941f1861b06ce0da43e142e387c20f8c2a2848d05c509f613e830e885b10b44f944f989560982216c31f0aca0f9427088630f6a002c1ee41678226048c08e816702560a3a18fc00514710b8e3e98460858f1e2c89a4005800a27ca141c78b10dd094e40293c2847f438c3f093bb05c63e2a0f7c78f10dd03062b884f880bb07c40f7400584a62864163805d09f6001450389150182292c33f8f310f1e1dac8d0898f071e0ea449a80a713820d2c08b807d0fb605aa060c23f145a03041638283035224d42da85248507166c02e423f8a0e0172060c05d0a0e017427d8a2d0182254a02ec2c704a601740ca857714322e0c8c08509149e1e3c52585b50a9e08fc516405d92a60b1c1298a191706293c2b792cd0f1e01741418a4a858f094c0028a3f122a1b7c1638a071432125403e831f035618840ba8be4858f0014503891509f628fc24a807d085a0b1c4248845013e1f5445680fb01961c9496592cf0c9e4c1a392c25314311b7e1298a19147e245439287310dbe1254002807d0c420c7e1f0831e8e630014221855302ee15cc000854109f600142598a0722a6125404f82c68e4b001400093ee8d73110c2a981770ae648c407592cf0d8250dc279828580021502129c253050a28fa18fceaf2476422a142c31f0f1a265c1424531880a25e2142c31f050a00143c685750d623f348ae861110e10c7e298831f0aa20a143c792708c971534494453184a628fa18fc31f149e292c298856f12a514c62a589530e960f941f1816f0a610c7e0d48915000a281c18f89348c4314045164469876a24a218fc489063d10b61f0807d08590fb62f3866d0b8e3f32142c28507d90b1e03e82c687db)) (q (ReplayFast.packedGroup 6 0x205c2218573076a05c46e3869904fe034c5a44171843e45d441683b50aa60e5c7fd8b4d0c9e17240b885110ee62ca207bc443076a45d43ea882b1062205c3e881a915ae03dc8d19315013e193c49040f795ae087c2bb81770aa62ae40008af9144e01f407b80cb259e16ac16c40f78aee05dc13f80f70d32027c96787bf22a509162a98d1f035605d42d84067801a0ff464880a5048a306455c87d500ce0b7c5638ad70cbe1f4a033cab922ea20ac40b90dd088615cc3c48bd9168e087c069936b04fe144434c85c91b8e019a16fc78917b645d44168811043e197c44281710fa61812122c00d157202941228c1717464ba43d44245801a32441fe80a5048a1f540d483b5072e2b5c5848b0d28860b762888646848b1f540d48ad71612197c56b8921013e195a006c3fd014a003467486f50355003605283fd0aa632441cb8573088609140068789164a0f6c415882d03e2073460d8adf0e9e0b72006c1a915be0734416800d0c51091638980a507fa09143a782df000109160d584430ae6091216ec17505ba1502389cc9107fa029438987d5956245d2389c7d5014900360bb84430ae6154c3a786570a8202f405b84ab0e26102c00f4005800a00323cec0050f391f6600288268f4f001442d479f800a1e7a341c0050f4d0ff60528c9107fa1a0a375caff25fa2b5a1fec3fd1572331c1f08c188c0b027c5a68b2887fb30643ea8789157245d41fe882b167e437423e80d3032e332c097878d26da0f2c63443fd8a962ae42e483fd19ca11f45a443fd8c9e1e343588fcd26da1bac1e5860507fa27423ebc34518e51f560d48b0a8d07324434180a48fa70e5c06993688f9b331497e8bd88d071a0c3e68cdf0f120e5c1ed882d21c61f3e9038cc68f130edc1da8b248d072ae43c4868315711f363e681a916111f363e6839707b620b4871920703522bfa3e6c3b50f5306a456f4789998a0f8460b4743964207c45ee4709969207c467246f7983231cc1de93008d0745cc663447399c245cc665435f800211fa1adc65d091e232c369835f06b643b214cc3cd02ee1a0c1d2822b054639f42398daf118e02f40e2934d05311bd622185530aee05dc3418f231dbe4c5405e83ff000213e451382d9259d199603e94068cb701f487d46578aee05dc3a791670956110c8a991a308021c4a329d10712c516c622185730e9e15042218b83270a12cc8a9451987961e349b6436b8d860b0a16ec0bf047212ec8a942c381b612ac143426f8b3644d2105c20b018a47448a6424582ea02fc11c86f122a507ae06980f90f961f3486e884d1c5e4daa052c0a519b905c68718749281605c48db41cf872e0ed41ea882d0e92510c32f821f236205c628c8244814b338c0da81b31572324405281eb091a0dac0b84173854609ba0b8cab9039e124c24685470b020b742d884430c5220ac41688311022438c3e8940b0c9e05c498a8c0682e300142b085472816193c7fd809f0cca195c87b90d908860e5c3a483b5043e090c0dc86530ace1de43bb86990d421bcc37b914510b605c40b980cb10d2448407b82c30e5d194e98a8cb28c5345d49bb8c1a8b632ae42468cc6858701e42d841cf8926123416e82c319d2110c5e681cf17450b0e002848d0a8e302c6658a0d076a45d42b3934316b220ac2e990d90ef21ddc350869f06021bcc88b41eb957207ac97e82c306d74dfc66342c38a8e50ac97e83970e920b7460d8ccb076a45d410f8561196e465c5ac882b105a20c4290864f0cca20443e888231ff61bd404f92a901fa090c03c82c30c510b763a78cc70ac20dac66641eb85ba07aa1c5c22b05460f340bb874f0b061fdc3599395071a2374380832b0e850b7679c8bda83d72ae40f583970a8e509c67242d787920b163e3885483d70f4402287a90e422f6c1d58c19188e0ed48ba882b1062207c3e88b95059e0bf409587c7071631ca052cce319220e5c55c81b50366029424b848d0926331465785810886075c0f58c1701d648c48a58f8f228a0c9c670869918f2159c1a2870483d7110c0e7c3b505a22d62052cce3192206d40d981eb1572151ca1580a519c24bf4662914b0ca502962a3944305ae0b14026865f06ca0d3c1a588d711b2204c3d8885126820b7436b8d31014a17440e785f70a064592329cab925fa194c60b8cc522ea20cc428858f09f6140c1b08cae8ca7151c32994428ca30d3c1a58b64857b0af498e41eb99222ae467181b5036607ac32d87090ca22f642d28bdc8ca30e5c2a386508e134d548a58bd08cb70e5c2a3919b0f9e0e5c90385a511b61ed41ee8659869e2e4a0f5c3971572151c32d81eb0f1219463e786510b4a3124665834b1a6e140c3518cb28ca316948a18cca83d716040bb874f03d6305c5ec8cc5076a02fc11c856108862d64327941683d71f4c55c81eb17a22ebc1a58d3709f6140c3ea41eb83d6302c5f6834b1a6e140c3518c0683d71d3c2c0854702ee0ed465b8b590c9e196432881eb017e08e42b0941883d700148ba88310fa20eac3b78a0d187a2e54167870905fa04ac3e38c6910da07ac48847d38fa62f648a18cc48fa71f4c5d1914318151f4e55c91751066214469884fb0a061f4c5e887d586c22f323e9d143198d1f3ea138ce08e570ed460d465b8cb6337a0f5c1eb0e55196e2a3865d0b92194e1da8c188bf30eec1c542b391a6) (ReplayFast.packedGroup 6 0x160476f804723ca451434c86ad0d521de42dc88e702964bea174c2cf01860d84648802b001a2ae49bf91a518362c341748bdc859f003401582cf06c1030e015800d06c2324455c85a90b6a030a1f1c3951a99030e58580c316910e6688a8bda86c30d846488ab9073216ec663439990fe1ed41ee834f17210d860da802b001a0b0467242cf8cfe158c7fd80bb04f606ca162c02313a50b0631581b2857b12c400f421f90220e441da821f0582501213bc0b9003d052e1ca839115cd00ae55c802b029632340318c4517ae0e6413b89b1160d09de0a58ab904ee180a13dc58103d109de00683af02ea052c55c8cdb0e9a09dc24a827b195a110c0eb857f234608cc4ba81e9144e0c5c6e342778366052c55c800d0e9a00ac66d806317ae31141cc8c8d06960f74416881110621f443d883af04ee330c13cc583075e05d43a685a112ea289c1f1427787a2160c055866100da03e4369821d01961a6415e414b836a06cc648802b0296337c55c800d17b609243468cc684930e4c24b85450156198413b92c50a3a119442987b5102a092213bc39310ea21fc40887b5049301b41b291148297324455c802b0296337a0f4c3af02ea1d3429a414b98322f6c1da821f072644544168833102221440368d31198e13ec1b09022821b1604119406d81561984124402b836a06cc0868c8d1572018c006802b0c4e336c13d827900d90436006802b0c4e2ae413b81b303d20f346488799021a311c1c88ce5198e1514a13410d857e227432b406d82ea08ac1e6849101d648c4086814b25e229cc03689d3052e098c1a88651088909e62748b950c4505a603d834d02d109de0d993550055080e3438675004100ae66e81b30056324455c800d03d20aa466f879910de311c13c8353069640e2015cc911572003415481b303d2337c60c83ad076a00ac0188c47072209dc1ed402b876a080c1628c4706a631cc01587d726bd00ae0158c72858b0afc1ab865684f30eb42d485c904f2306c6058bed0ace203213cc2790792503441887d1172a0b3c1624279989230f42a28b6884ef20c43e88b95059e1f1c17e42259832331c1f08b0a83d316a43d1402b867a0e4498b883310a220c43d887d1105a206c69b882f055e125c3b783ad183228a42d482cf198e0bf4962812b0a36147c290886d12221e940f4822504ee09e401580fa8caf1dc4623432b86561c04986462987360612061c0c31a9d181686f93768b930ee439543e58e9e160c51383e488eb151c2c69125230d0b7e3f08fb685a30c9423a427d84fa02ac0548ad684fb2f440538afe84f7125c9ce42458d321f0a10dc3b7068a04bc0cb87f10fde437440c8821105609f20b8c3b704f500360068ce2829f023473440678ade0edc044854b072e172465b83db0cc6195441590d9217e48b42fe86f305a100360528c9115720034033814f02e2086c1228473222a0ace384882a848b2f749bb87431055086e1cb85751a360acc122882d0fc2086c9768ac716120edca2186c30a2245140658b00843705d42ba874f0aa6110c361821a856715d43a78553072e2c841db83db105a110c36181cd15ae05d410dcd5d0a82075c1614171814a053c033800d19222ae48a58bdb03521814415882d21b21f84976937f161a0ee45849443282616c20a7cab91922019c052800d029e05c4159827504361b1c16f92fd198d0b7e1dc839707b620ac86c8bd113062c842a5922d24fe172465b863b0bfa1bcc33182d18d4a49ec3ec421b87720e5c55c83db1062202c41690e31056436486e82d10d261f349038bd1167e197c4498963245a49fc09580cb0d321c8488982ab170e079403d834f04361b3482342d1872e0b4497e8c6901162cfa168cbb901162c82159cab903521eac375417199964bf45ee414f95720e5c68d83cf02e23d943e6814f05a21cdc122882d0fc22044871920717a20acc3d78afe856705d41d3803f043a0aca122c24507b50b461cb82df07b620b4871920717a231a464d8b3e82e3346c55c87cd03521ee4375414f872e1f3c46d87b50ca20f72033c0a519220034033814f02e206ac2d8869902e2110c35c82d1039a20b4302c3dd26ee1962168c397161a2b441dc834f0e0a144416885c88be30fd476f45c58e1a22e43d345b181d64b3a2d5c75122f505c605f81750aa615cc0b891b3060e0ff63a88a2682e308e427492cf01d201420a7d14b03560f3c2ba874f045605d41d580bf071a25fc15c83fd029e05c21fec68904e217c423b4171929e1712024c04903c1019e6488067014a00340b883fd035605c455c82a308e608ac1cb83db105616ac6658b3f0116453c1e38c688b571ad4239839707b620c43e8882b21ba0eac151822b0a96172465b864f140a231c04f80b90cca2d242d5914f12c60f1c06592b48b571c1c2b9855702ea32cc161850d030e50cc2a043fd998e0ff4239c3b9076e2d2a1fec39707b620b4871882b21b2152c90385c9196e28946708b470caa198c916927f011617f4379872f10d21e9a16fc3b70ed505c60b88245876e2d220b8ccc7072e0f6c41690e31a36481c66f4067801a08ac03382a316f9019e052800d1922019c55c40f78fae43f4623406783524d54033847307724e64663406795fe2c245b98b0c801b324405283fd001a019c60c824501ee45d441587430356087c55c91751056))) (q (q (ReplayFast.packedGroup 6 0x11ec32b4139890a04442c287450f2a0f440228585036a05dc2ae84f0822304e424285790b0a0bf40d381b50f2a0dec14d86dd0dc6274c3268110853718bc44a8320827322c4242829b0b0a18bc24283ef0f2a04e43a28579013a225419086dd0dc6120c2258449046a06d40bb83af13a629cc90e432186a619b4046832087df15e435883d107dd121624285850c5e1e6c0da82ff0cdb0d041a9902e8cb7476411346598bd629ea317c09d054901561158054885b050439c842c85bf438c7f782de85c71d4c8f542b98a4e13520fac2e30c5d006e3a691a10ac6006c101405583ea0ae402a838c85730ae40fb86de8caf1d342ad8f248ca3247c80a457b8af64e5a313c58f0b1a140c2b38cbe85770aec27b420d894e4b24900414586624c52066c0cd028a08341098fc6828b051480540c381863ea2310c7331a6a058c33845b18b6629ba29dc53b0b6118067b7903102a63e6a2e4d3d5202916c629c93eb0719157e2a385451821099e13391888a530abc08b9402828710ac20f8ea4827714a497940b7828604ec05b453587660ed454443f18b8e0fc2297c739066914761158b188a3741347a380f31d29145e64380a915e5133602090f284131db424f8202813b02748e640b7841202dc00f42f58e9e08ac17a44af895e08e2264c15320f9131698e86e11f1112be0ba8561017e110c69f40ef9e223adc0778f50886f3ac475a86c91d650d0621b834118bd10de1a0843688e7050c09d801e886f0d2c61643d597ea17ac6114399868a31ea058c0b106c10e2632e86d286f3129c2ae8d2286e70e04971436185620ce2198c6890cee0082104c209003d0b467fe82d085d30ee41e190988567151c2a28cd684fb0564839427784c212bc23f4269a0fa3ea40ac8ea284b30c9479984cc843f163c95080fc8413471c8ca4111881e008a04ecb950b0a06cc0888139013904465ca855d094e16140d9857d02ea08240d3837906fe15042258411003e01440884209972a15742538585036605d407080e704c20144088838508fd07ce01e861882e705cc31341ef816609da0eec2b70921052e2fe839721ee502c69e86f3114104b61cb942681ef08ac1518268813b098409f81c3238e0272068c2b7050d030e0a88f76805705d427a9213045a1242012c00d0056155407b8f310f1e009433f86970eca14bc2b98ffb0186020e98c8ede804b00940d5802b01ee00342b985550f1e16740418ab91e62009413e80c7025a07bc328814b03ba44b41b7837301a203ac35a821f03e5034613e814b0ca2172406892c11615052e0a58c3d04b22bfa0eec00d005603dc3c78ab91e62009406380830ae615542ce812d03de193c4c086790ca209f4104923111aa47f40ee8359011a39a4780848916f5087e075843706b23c0476780f31c7d08260a585c901a20f54960882d15be20447e241ef805603dc0f7800c83e72354150412d8ae61e3c798827d19062f0457892d10fca1f443328cfd18fd03465e88ad7175e2e8c2a684688107003407b8025234a06aa012cc91005603dc0068f310f1e4a648d0866d0ae615542ce871b0ca2087c0d4864f075e05d4363874d157226042c884bd098a1ab42258619013e4dec062872d004a17d423982b30726493c415882d1062437440887d101423f149a08247037a088c174833112c64d4499480d1025a1a0c3ce860711aa201c45287b703e61a9481382091d0a020c8104331967e199459d42e99996199465942b397a20cc45e6421f8f1e468433683af1f9a184426440f781ee337a10dc34b022e4e9207bc2b3035603dc221802b001a15541748c911572003401580f705660c1410f83b904360e6441687e116162f6c60c839505ba4a7a10fc21b02ee110c2b9874d161a2f74513821f0b621ae418386852629087e053839502da172460d90cb222a248428b882d0c9e1f8499b817f043e312210dc4430ae615543a6817704350c162aa878b06250ace648802b01ee00342d481a9060a2d245ed82b312c90c16221857302ea1d3463384bd0b590ba62d886b90d821aec2868388844b110c3a6821b8c021a2c8d540f799be331c55c800d0056324410d822501ee0ee49cc8b0a81ef03dc89a8ce481ef1d343c58b0d072a4e249cc87e50fc20d942398813105a01b40bb83dd17ba0d2c07b4225998e08948d0864f03520ebc22f81750e9a2604247847319ca32c4182865107ba20c43d886d70c3a2e42112ccc7044a0ebc22f81a908e615cc24782e9196214341b0865107ba20ac86c90dd16924eac9a89329245a49fc065812b18e61a6439091130812120c0fa844b08920144011943286c305d43a68305969215bc0d78c7321fa2f6c1cc8b9110621f4435742e9891e06a420b807d05d219441ee90c7105620c406590dd21b21f4432d809f169218642589351265248b493f8051025631cc34c872103ea444a174d3370e362d34092859b0e4908961d7845f19c9086e66f8ab91922086c112424581a605c210dcab900560c14006802b19222ae41748ce50ae607f43c483af020a2d2460c80d318e61bdc3eb821b0fe243743908819105609143c042e995720ba4182c30527823062182c1a916910ba6006878b19c90b3e32184828363188414b402b80563372061c4430df60c12015c2cf03620b3c061802b06c2324417485670772003433f855f1ff6) (ReplayFast.packedGroup 6 0x151498e872105da02ac33292a3043e032c03c807505fa04ac27185230946119423086610cce46144f48c011072033c3ce42ed856a2f1a16bc48d0aca0b5a15ac3890a8a2a9429a84ff091a15942c480df10820f441c591cd0ac607f42fc86bd0d6e1dec1a682ed0b720ad4101434d90ee1f7443a884d0682158c011816713a618643278203013e12a41a684628bf34d54246853509fe15142b2858910e6207c98e85f906ae1dc22fcc7210bf10e2e1c588408223004400780b902210e2e08d91cc87132a9429a884101be026c2c2838b0f36032434c8c9f0a8a13fc24685650b1221e43d8838919390e2e2a2853509fe12342b2858910e6207c1e88585239a0eac1c5820f06d21c8408d85f9980614d462f8c35026617e21a6c3e709a90a06158812505022d3204cc09906990fbe099813114b90d3691e931c83a7438c3f08ee681631d3c1d286ff045a0f2c158817726e607540e9823b064e4c7405882fc81bf037c1f7809b004a123487f887f0f6a4b941a68ba08b77182c01f423184621aa2248c34b1a6d0fbe561834d8136037c1a683ef239a16ec43f87b525ca15142468025194e1ca42488b6c8b0f0cec3b844918b0a00c40d943ef81be0fbc248854509fe46fc43f87b507724454541449181362ae21f7c3ef069a4c8c32c43ef81be026c55c84ff158215148df887f0f6a4dda1a6c0df069a16ec43f87b50eea0f721a6c0df01362a5c1dc85670a8a0d2c1c880d90c35037e6508aa501be16ec43c87d1091a1b7c5e342d7978e161c64f416b93322a6c08dcb950699037e8e6809b0b0a2a942dd887310ea4364871811b0f32037c4378585004a36042a284ff036600c462e83c518c222fc7f440df8b0a046c04d8025154a16ec43990d91b0212348e6854507de06cc0b58c5f045605d41e48491056e2e5406f82d687df046c55285bb10ea438c64e8c351e92327a0b5c3ef1805046e8e6809b004a13fc2a2884102d6046c01883c505d23fa20b5caa5239a1b2404d80250b7621dc3ee848d02d62dda1a6c2d7033a039c070826100a242020b5c4ff069a01ec0b581130c32027c10f46c9954a16143ca848d16ee0d341ac90788d83116c72146b38e5220a2326c6c104050f169b28c5e84970f14125462f8e4e1712145cd81165d094e1a5862e81370a2c35986c9085a210404d8ab32462101c095864d04a632a2375cbd507262d0c63785690d770edc3bf46b38516321a33cced9186118be1a28c288c4f03ac33c43798ab64aec00a429f8cc21aea145c84101360a2c04e829f10820de404d429f90f603ac93382ab053d0de635980eb18ed0a2e1bc86eb0a8a0a2c364862f072631f41a293171066214420386268c5f02745f5828b8d921514375828b2856027431746f589422092145c6eb013a15143648ac30ace163443f87b515060e4c533828a8dd70de46508545013a2f1c2b3858d10f21f4455286df8d5e2dda364c841281e026a35dc393189a0d9433b46b187724452354c3c723851a5e1a28b2e8d1b0ee45aa41df8ac646840ef810280ab000c02a468998a6461c5d9468396ce0d361a691f08cf31ad495a4521855e148496e4677a5a202bc9e446658a062c7c33246718a922c0a336d2e91605196e6119187174d099e3a685290896156c0ba82e3081e104401182668caf151c66b464d8a0632a20a2c44302890a061d482808be7482c32d455f8cfa17ca294c17528110e6e1cd852887cb05dc1f24373874a0dca072c38101c914d604e8024867b0cf45af4475872a34221bdc3b70f5907e614381f88627156c189409b880e0dec04d8ca909262aca216c34518dd0fb61da83b7164d0dee04d8379891a101c96d4321876a0ee454742df8a8e0e5c30d42b38a920e5430d41038752040c3b4426780a20fb20f9c3b50c99052e1d2835705bd026e420826709b2195c04e809b0abe308c15981f305f60c841bc83b90ace4fa4653858d224a052a1bccc1325fa2ea2190ca79151611d454741f383e614d4547856706410ace216809b03e62a3204dc09b231216141bc409b81360acc2a3809d0cae099c0f9837b105a20cc8718851281616342b38a870cd22ada1bdc48506f5026e13385850a4a0acc32b83b5013a099c04d81f31ec61ef45ac42b38cae0274133866d05662b148f38b9b284d19b613385850a4a099c0f98ac08caf1614336918906f306d40bb8378864302740f98a8914f22a2c1a283931a55099e13381770b0a2a3433881f284cf19dc0bb858504ce19c404e81f30642151455943218ace0ed41904267813a195c33b8beb090a336441887d11586099c0f9467782ee16143368671a31206d42b1874d094e11fa336c1f31549099e05582668cb316143cc886e8caf47340fe842d013511d62b384748c9b19a45ac4485876a44521f7cc9d16d232820f9c09d013612145e3865703e619342b38475193d07ce04e809b07de12142c293110c9a07ca32bcc87090b026c04e848505661936437834106a641e2317cbeb17aa16ec43f87b521862ef2159c2b30c5e50ac66c92fd19e918be5f4812d17d512161f7809b0b0a4c42096c54702590fbe04e82a7013641321bdc65915090c868cb839315050a6e1da9175222a2fa20f9cca3180a2f249328c8a822313d430c409b880e16140d984850b0a044404d879505fe06d209cc03b03e504460bb81110272)) (q (ReplayFast.packedGroup 6 0xe5c8ba8861105a13ec81190e3099d10b60818c7a87c7071c04d412d8772151c096848d072e15941ed8cb716b220ac86c85d324fa1de439187588603101c01241b9876a06e2121c85101be14d20ded3ef00e906e6242882b105a20cc60a8b5921b2204442881b88377140c3a341b98ba60e5c2a385670ef250c48df858d0d421a7c37985030e1a22cc45b879f113621640de81bb03720c0424e912101e2090a1d0c14307410f561fd8440877f1b6c37380c882870efc0a182b2877f106421284271d510e8675d8eae873f012c202438b80de051a15cc0db0571086642f82191eae056472943898c1600821a1c6870e2e274a0e9c3430d6e1af43bd81d286f30dc441f42d3873e19da104d3df1895066e3b4912d0bce0a32080c345020105be415851f210d04061dc82d2800b05bc00240ad8a9a0f8a002c39507721d2c692882d09d615bc1ca854d07723494464837b09ae20ac056810121ba00140cd41d3875a156c0e98208868715fc1e583ad0f0e0d0c2ad876d277e074a1a6c4a706f100561d680150cea16420dfc1bd037e208a19fc3a121c90b0624782c085930ea416443098d56120a176c55109a10b5e1d1833e847708ec92a42cf8906112c20584f4858b0ac417b42c196fe144445542b58ed244b42f386910c820b3a159d08d213a1084758429b86b21aa41ab41dd84560f1c0ee4253a05a40bc22c8ef6846b41c4784845920f107ee28888b483bf1d3c284857a83b305d41d582f482cf2e540289081003d01d601581d9239a059c03a809b0b0a009427f82c103be321c1a28ab31a6e334a0efcc59085a0a6a0ecc1d902ce00ac03a809b0b0a029427f8c6f03be07ec55a8c89068a34dc1078cd483f701d40b3858501360294637854701be21fc3da85eb190d077e2c2809b04a6029204cd053013208d20ecc1d9013607ec012802b00ea077c315834c8537316415a8a9c84a7059c03a84ff168631bc32b944683f7059c03a809b0682331c27f856518de321c1d982b31605077e03a816701360d040ef8c41190e26845a141df98d22cfc61e8c83025e15a41c8837a82cf21048e680310136076401284ff02ce01d416b41d980ea026c0128c8709fe159466b8c4119f60d2ca1141d38e221c5c18441678f4200ae176816703a600ac03a809b004a13fc0818c6d18b20ee40ec8aeb03be4cdc38d8a9d1a6234dc43f833b0f6a4d3c88a8bb683bf094c69b8a9c83b30ee42b381118a921452081c4ff0ace0efc39483d50a263fa2015c24903a601d40b3829b075e158c0ba874d0b0a1e648d09299058a0f241a682b10dfe19140ef81030ec6044412b81d9113a186401581fb1e890d3627f82d7990e334c559849118810b16643828108c90a6e12481d302ce01d404d85850f3221bc33880df0712449c14d41d380ea059c2b3809b058a074c289854719aa332427f90db08c22c142a3803123ce124462141d3858a01d40b3809b001a037c43990d91b02074c16b8c7918e2169462c42d780ea037c43f87b505ae32249728b8e85af01d406f887521c6334c02685a502362efa0e9c09b00ea059c162800d01be21cc86c8d8110ea335c0e98c590b4a31b20e9d0e30fc205dc6698b6f009a1694577829b17f62efc15890fd074a000c0e942c580ea059c04d82c50a8e464466a8cc9157e13fc86e88730b1e125c8f342c580ea059c124824b16822d142d28b3082cf01d466c82d7069a01d404d802502ce1d04162871b169a4c8c1b680d518de04cc3948f9c858b31044cc8c6e82cf0b5c1a6846700ea026c1c580250a220b141dc83c9006213fc6208ab30a5a0d2c415882d105e20cc86c881110361f74428877721fe1c84249811b02ce32a45ea8619013e127c38390b903962e3224fc9d3093e070620481c088cf0b5c1a6809b00ea0094643846505024c8c375446596862684620446198e20f566c081330d650e2e03a8cd905ae0d3403a82c50716092427f85d50e520a04637438b858a01d404d8389998e037c43f87b50a5a31021a6c07519b20b1403a809b198e13fc4308cd685db01d466c42d7813601d41628b03198e336427f8467069e2e32162c075190d0a6e33c8aee8493026c03a8cc6843f13d40c940df8aca1b9203ac29b1082037c10f91a50a8a026c03a802509fe15942c5887310ba0b1412492311eca04ac39084e48493092460f42c58536087c8e68545013601d401284ff0aca162c43f87b5076a1214a0690c317660a045de429b9082473410f809b00ea151401284ff0aca162c43f87b507ba0cec08d87710681087e2a2809b00ea037c01284ff0aca162c43f87b510ea438c2c2821f058a1e6c89a829b0cb50b1610f807501be21042a2809b004a13fc2b2858b10fe1ed443a90e3041e1a241a583dc843f01d406f88410a8a47349aa809b004a13fc2b2858b10fe1ed410f811b07a90ad669b8c7884932e9c1248a8c843f13fc2b2858b10fe1ed49729175173d033e1d286fe80f30ed4a064075856a037c4208aa5091a151404d80251e3a15942c7887310ea217442691cd05ae18ac03a92311eca04ac39084e30a462f1c05584650cc2327203ac09b01be2a9442082b5239a009478e82d70c5612342c788790fa201d434c86bd0d6e0b1432788cd178a1abc5ba40758136037c5528841056a47340128f1d05ae18ac246858f10ea2134439885d0aca) (q (ReplayFast.packedGroup 6 0x12a40fb8055044209aa005d1cd001621042c0817700ea00ac2b0811f07fa06e2005c03700ea00ac04e800b108202640bb86c501b20b2c27f809b15c2124456e40d997fa2b7c1dc8cba813702641658a54806f01d40158443013a21042c08099057e05dc2c2809b004a266427f84fd0f2e03641538dd920aa00dc25e8f7120ca0b347f240d9908205dc04d80250016026408d8bf107c62fda04ec841001601d4610809902ee01d4547802b180a0d2c69b84ff0d8a306a005c585036a21042c08075005605dc2b083fd0016047c0dc400b908201d4015800b013a05dc362802509fe163c0f4849701be151c677400b80ea00ac2b088410b02002c1e18567013205dc439887f21b21ed43bc852d0d320ff406c81b9a28a01e40c684090002127405d840122a101e676f80e7080201e206ccb6f193902768e68075005621040bb81b100ea00ac420809d0eae03642a38ac081b3210404c800b01be21fc3da852d154902760058841013202748e487df21b22dbc55e409d94ae01d4015884102ee1b142c28799088616040058099004a03644cc809d054e376482a91670a1e039c0eb849d08590276420811b153d01e6000849c8017210404c800b0eaa01d401581770d8a00342b284ff05d23282005c0790016142423480750056210404c82cb162e2bd433f8279013a06ec1dd407980ea00ac0dc88408017142403a802b0ab211a4420809902ee140c6518079106621440dd8cc107e6002c76f45098b0a06d403a802b108205dc0d884691082026403a84ff09fa328c2488cf28a0701d40158757108111a642080990a064b84234450380ea2b1427ec84109f701d40f4802a88d301d452c8469155109e642080750b0a37442da879880eb09e4420807501310cae7b286c3065501d68a5807487c7151c1a5942301bd09e62c281b507c601d413c884087c747341f1884109f60e742a391cd004a037c43a90e30eb6193c03a844307ca4c7a27dc0750a062d4c27e8c9f07220d2c1da83d9106621448e6850316a613ec56081bb080e32f227dc07509f613f68a58c2289f7327c67184ff00ea2b0469b8cef0e9e2564419885109fa32f422184fa8a07327c1c885850ad2268435d8ce30a4a31ea27dc1d709f31274666414587fa10240a244f58d8a0032275c4ff03611396294802486570cac31944e387562812267d0c90c5112a615188dc89471d2c3a48cf48777039c57e42e986960ed416f40a381b6028a0e9c2e9180a0eec631419b875a156c0e9819a80370eac00d432b8c260caa0f4c58103d112762c0849c828713ec0a141dd82f2077224fc1770a390e06113912c84ef05dc13b401b82ea006a195c381065507a62d081e8893b05dc27c4493934e0be2246c5c120a10a2e5aa828b1691121659a8b851671119e01891f717622ed42a38d3c857b02d415e44658dea0b5a216c5f301b50f7e26e8f98878b45c41ef400b8b020ff4005409d872221d443f87e10f6a256404e429d876a0ee457242979b02433c566404d9926013464742498e420d72118c17b0461039626080e4806300c442041b18d8a0092088d0df12c903960438f2e81c339bc91840c381860382018c07500620afc9bf8110806301d401891cd22860aaa018c3c5057e0444918824909b2161415f8111239a0e9c1e6817726c200c41ab81b101ca37ac8b48297085a0a72230c71d0e2a0c1a0d8c3810361092612481b983720092216cdaf23810f1615f80eb02210b664578e6481371b1404d4243813e49d20dec093003d044604c8840813b2b8c9538ba68133026404e8c0281cf110c98a40998132027461a40c3818605740ab8f5e81c3399c75181531cb5026608880990b0a11840da409980ea16140da81bd0062160c22181770e9e15842a08d4507a2090c07080e70131090e17e810f130d06f63a781bc822302741218585022201d2121cca1239a0f8c121426184c240aa121c00d1e3a01d4081824307864acc8098721078a1a641e482b12056067448f83388487151c0188c60841f1ca454f41b982ee1b12096c443023e4c548a286ab0dd904461d48110823f1ab422183fd05b206341ff9176814b04dc08f409d814a02745f741118e3621bc9e58798813b029454681b9014a05dc2c28c230a8e0e5c08883d1041e0da43cd8c1f0192125c34c86bd21ce197c5d3809d074a14d401f8565233216341d9887510fe2fd487187b5016243dc1ee870706764d5a088c0a518460e5c2a38c250ace0ee469e8c1f02222b8c0968ce900e904b61dc8c23174e4bf460a8b5910c20f8c3378c0e82230ee41cb85470ace34f48658ba7025a14d2052c0a502222a5c1da807504862ba43ab85a9189e2ecc24b9115106621440dd90ff0859090e54b8549072a43344ac8bb3048620ca088c0a5152e02941da84650a6a04446298b592332193c2469303188104462b283b518a62ba460a8b5923320f84088873f0e0e193c2498c4109f6044ca1993151875119605291f912b220cc4288c530a8e06ec06f842d860230ea13dc03b23c9029605281b980ea47346a2827a814b473423080a5076a2b04541854728862af410781b883e71e5484441b995862a0c0f981b8814b473421683b507c61614052856508ca151c1cb883a88cb1614052803119ea0e6410784ff1a6e33ba230d14300e910b603a858507c60294018842d0a8e) (ReplayFast.packedGroup 6 0x153c65e878f10de086c61d40c9819232040568afb072a08247988cbd048a30245588958848b08247988cbd1902019c65f829907d230ea064c0ad15f6019c65f8c8107724e6465440ad841215cc0338cbf190200040568b3d00aa07c441584af0d622f3a056c1a90411019e6408067041203243c6878b197232f455780ad195245cc29440c980ce02b4557806707a2082465480c9197a155444681fd05922f3c9a28afb18764e243f287e1102620b4a068365076a01b46048d1b197103266548aaf00ce032434c8397048a3d5465c42459ec6019e1228b3d00ce320214dc5dd0aea1d3c25e8c6703550916640844304122cf42ba874f25062bec2578bcf12ca20ac86e90d709c902b6104914b181206a457d8c81076a0e541ed882d039a0c1465e4067955e015602a8245195101566548209076e00040338cb9273202242478afb197a05d41d78105197e4f046048055179e08ac87e8b81011a0a6c341807b1d3101562b7848f076e08dc1c9866112ca015487088a9105a032c34c881105d6087403640678412019c28c8cbe80cf32a410483b70ade019c65e8f310f1e2f3c1c980ab12ca1dcc4158c090d6a437486c935112c61ddc5c0812b01961c8488990dd12c6032c00083b7015a2bec0ba83af011a146c1a7807b1f223a8a033ca0308fa019a122cc65048a302410483b70a2a32fc68d82c71972022465e4245848a3192298c5550e9a141c253871b266e36c42ec452da1ae110c27243d987720f62294c1a915f514966c08ab880ab1b1c02a45238e3640ca28ac56f035d0eee9bf82a4809b09ac1dd81b5059601340d982210c56145228ec13305a1013602682788a2b0b440048025005e07221cdd11f0735144e151913a8a1316dc6af45058f823f42281ccf124fe2d3a27fd0570d964162031c5530886018a27ec607253513ee01184c889eb132429844ef8bfe4562114c60104523d5c0ad8f6c899325e402590e888d31544792436997aa19b466b43299f6613247bf4285850a0ca47c381591cd90ca60ad81631cb90a167c68fdf02ae39c20f6c3ab280100260da8267036a157425382df080e0a14225841108f611e4028918903da31dc1a988550f2a030c1b7800883db06d4253855d04d6101c142844b02ee0b8c16f8141027e0d4c02881c308d20f441b485c709de07b4194446988d21e5483c819d1e9603cc0788ea30e5a3c22142c57d02ee0a1222ac0a922dd0f661c9845507b113ae342867284e30e542f78958833f4a1c1384005833e0012270c3b7239e44da13ecfa104fa3a6223ac47516ed0b161d282c489430bdc1588356821f043c0a34347869e0d1c62f449ba0de41dc22c8f0488eb0d3c1a28b6c88cb17b4347421b872a086a201c54f0e9205b44158465105902c63a780b12066033a19bc555066d0cf61cb83b90ad60d3c014870508ea100c93e416f825e2b340b7833c8933110c2b985f30905020e2a980832595125ea1a910085b3125c16c816302c2394224bce611f46057c7ac4491969e2d4c32e8b42870b0e1400182ee890b1ba4734446985960d2c13c82df809a09aa11ec23d03ce0b7a1b8c3712789119e0c1817f0a864c22227c56122a1100e31d86f30ba618ba005c00b0c050f8e005849a8777002c67543a18016333a1cec00b0a090ba60058c6a85bf002c62d42d1801631d2166c00b19090b2e0058c988567002c61f42798016312a139c00b093109ae0058aba8497002c606423d80162ffa110c00b19cd083e0058cd08413002c65a41f78a1a134a0ddcdc5042a34320dcc0eb035505ae1dc844e8287005c225840282371d443a98020821b0dbc139410388f6139a06fc3f315aa4c5206cc3a102860364159841d2125036621492f8813b3a2481780f51ded026e00582088133002c5cb4077801601da03ac2a3006e1ad407492b480c715cc2a04055877208f2026c00b00c500c61078ac2805f002c307402b8ada1dca005d1cd00ea00ac005884126fe01d4015817509d6026402a804d108201d4015800b013604341dc8567005e00c4233911510c220cc3988c50813701540268841005e00c403a802b001614d40b98103023630ac2d28c2e813300bc0188a95009a015442080750056002c2d2810d1531015603a802b02ea06c404c810300aa159c420802f006201d4015800b1866309c04d8bab170a043461b409b8236210204cc02f006201d461c4055805e00c4548404d805e00c403a8c54805f002c03a802b10824dfc03a802b02ea1b14017834b004a159427f804d07720b7c27e8cef09fe00bc1a58d371581013627f8565005e0d2c03a804d00aa33cca118cfa80ab13fc017834b00ea34dc1f18ac4809b00bc1a589a309fe13ec03a8b511a6e2982017c02f001601d404d802a805f02643aa8075005605d401784ff09e900be03a80990eaa0e7402a85470ace00c401581750016162c01788750c9e438c06c809d0d8a013204ec0550ace02643aa809d001601d40158031073a00bc32785470b160364439885d0496037c0ba80e70002160491891670256128427040df890a2c7206cc561075608ac05f8b9504e2110c168409d81321d5404e84ff00ea00ac0ba84f4809b01345e0409d81320e7402a802f0b0a2a8c32f8a7d0a6a05ac0d9409ba6fe210204cc4fd193d015603a8ca0806f0eac0ba84e90d6a0a8c11583c70b56))))) (q (q (q (ReplayFast.packedGroup 6 0x13fe212842719a509061208bd489df41a483980551d3113661b78ec489ab334c2138abc895b065420e8ec70b363af2250d0610b364142198c71b0661126e2508358892b37fc1b68e1088db11b4751907906da496483f4481892a120420e841b1d3912568348e99084641d2240ce9706da41b2236cea320e2107483c4459a1ae0e5c22c4465a26a300a22cd0dd08c910ce64e8bc70cc2321a218c41d0832425214cc0951721025e24d8299012d10862108782885b427c7a18fae87d73abc3608ebc87c742c41b690a087b30f6484b90a1083a3afa1ecc3d92122106475643d9832a015475c439d8aa20b7a17dcb8d173e2e845ae83d916ed00b6016903d2086107474742d58a3e14820bcc17927f1063624088c105f904b60c6812c84e7000487e424d830e054a0c8c46d032106b607b836f0a25064637180d882c315cc8809232812b2db43948ba080bf0e140124057a59e10b4966402d805a10640ca8e8a805b3a3402a903a800f001c735802d1f0a125c0ac8fce805b125c7e780071cd6015c7e5892f1af201bc17c815f02c63d847e4805f1dc2116407a802c80bf041c0218039003e025416a8495244100b60038e6b092e3f3c02b8fcb00aa0be401683e3095a215a02bc0071cd6125c7e7805f00ae10c47e8405f88320be202bc0570c2e001c24b80d880af001c73584971f9e015c265815f1ec1015e0038e6b092e3f3c7ea85cd00ae058c7e4405780de001c73584971f9e0dec30b92891f72093402b85fb194a222c448880122464a5c0af82fb1ec245b426c839c800f13fc2198006807b06a416f4007800e3b84019c06524b9001e7e5800705f213fc24b8fcf006611641ce886507d5001e0c8803d1f92017c7c292891f72136400381610bfe13520c8c43309fd058626c800705f213fc7e581611dc210e424084ef1fa1058626c8ee3000d017e27f849708723f442198fcb007a3f247eb91bd1f7217ec26c82f9000e1204282805f035a4974770403d89b2001c02f82f909fe125c7e7892f1af210e421984811fa23f2c7e985050b9e05842fb81ad082e3d84770888f007a024c42c801f021611fc1398191089a4f9a280c5710f8913fe17c84971f9e24bc6bc819506ca3f2c6db8fd089df14140d644d589023f4a256d12b07d5125e24b859b1fb1125e16f809b06b23f2224ac31905a9122606c804b02a5121e92880d888fb3a7474c836508363a6c2618e9688eb2acc5418669158111be0ca8e9a88cb20ac90f44458c1a50da216c5e31dd10e2637c8388885711bc1ee44218b761e12101c3ad04064b7a20bc4170c3d0f8e20b83e287d7105c1f5439d882e0e72139c41704e5015621080548853187402a44238846015220fc41f00a9109e2448054884b125402a441d883a015220dc41b00a910662138054870b140402a437b885601521b6c42900a90d96212805480f3156403c432b87060caa0a2c57f028905961a78164868f14c416f42d78ab60b5a02dc05b09dd074e5fc81d2866f0ddc1c24331866e0b7a141c04b080a12ec540427d8bc60e7a0cac41900a90466122827c811732740ca8cef01160e5c1a285eb0d7620f4415882d0a22337c40f90e327621c1c1418b110232313c0b787f92722307a08cc11904410a0e11f8220811732740ca8cef072e022a0cacc9d068a0654198828319e24ca486e87f3105623948dc850316220bfc772428386620a0c1104331993a313c1c88331068e33c489a816f183d0d1e62783bd193a4ca486e882b28190cc6110878b0117022c678407d80fa015216cc6ed05b22af2175cfa520f6056474e42d9a0920b6427f415382a60baa16cd0490d9a1b3c82e415382a60b62081c1030829068622281a11c963b3a189cda31cc10c16020821e85d70b644d6815502b2395216bc711261d0916122816326e10b4e9c382d302aa057c73142d39ef63d6c0ac8e5681b3036422080548593049c291429b890e01520adc42d060e036a0a9c15302b6055c72c429988b63ffa147c4ab09a90916757815b1cc5087e8798465080907ce33d818d023612b2017c02f03e507061a38474834303cc0788e3e8103020402a409789363bfc22b8f00803302d43aa86c7009a006410f8097034202cc0b341a1816a087c04b80470eaa1b1c02683c923a2215204bc0470eaa1b1c02683c9075e05dc3a68327012e02542d581c10342131a0e0c9d3038243ca10fc7550d8e01341e4826b0c32132c08e804b06da0a3c0a09277242e175a00cc7550d8e01341e48019001e04f414740b58cfe1d54363804d043e04f409b80b51e45087e3aa86c7009a0f2442a85a10e9a127210dc3a7043d06162ac854f07461f8487182d7030a251429b91788413110c3c592cd06260a6a09dc4b3027507c623d9188839b0cc496541c3888615cc3618f65090603a48e540c9894e4a1a056d2c106ca0b4a033c3b9281a20ac86c834b0ade268493f806706f5020e0418ffb092e4b3a053c4010385019e09587210182009202ec661091e1b4a02acaaf00ce32fc64083b9041202b457d839500aa32e49cc83db195220ac41681f10fc2073459e8cbd0d7230243238511253e4e9c5e7809f0e3d015664080ad15f6019c65f8209014e2cf402a80c9179e3cc402e8cbc8193320402a8067197e0ee41048d072229029e0568afb00ce32fc64083b9041203245e790cb014e) (ReplayFast.packedGroup 6 0xba110d2d3005d087e966802e841f15c401742078a1a00ba102c50b005d080e2a8802e84031e3c01741f98f1a00ba0fac575005d07ce3c5802e83c315dc01741dd8b3a00ba0e6c599005d06a62cb802e833f165401741738aae00ba0afc555005d05562a9802e827300bc5c58641047504ce2c9802e824710648574109805e110c2b9855307fe122a05fc02f1d26411c20c84a0812b00bc7fc803b094a454a037c02f0aa61a142f8401b805e155c0ba822b0756006c03788c3012a51140f780bf078e0adc1c6853906221a0c0178d5b1a22057c6ef859b1bd902fe30a9236812b01bc274805080df01c400d4049a4c2054a00dc02f00360d4c05f809503520124091899702910126017801b06a602fc04a822b03520124151806f0c4200bc0d4801b00ea451a037c3ab02a60724930926e809300bc00d8353017e025402483ab035205d43c982f500de054c0848f6480df01bc8a44123a6c609a40b1944c8187166c01740bf805e006c1a08351012a14342cd846c812b00bc1d5855700ca230a024c095009102de283802e812b04e49284049805e006c1a983ab08be3cc40d48237016e0254923842f07f20c94734826706a60d0401281490e820a6402482eb0bf6406a04ac02f016e006c1a983410756117c0d48237017e17d42d986070c22103401281490a1a01260a9804905d639a414280950ba23e9c750901b0266099205fc02f1e620c3c05f403180620fbc7d340bf817e110405b40bf805e143405bc02f00360d4c1a081731e6202dc05f81f5090102fe05b83530682181c24040b7805e0eac5ca821e803700bc05b81dd0756006c05f944500de07ba05fc02f016e07740ba822b078e0eac2d581a9172a0d0c0f0802f1e6208ac93080be803700bc2ab8767005e02dc79883ab03ba05d411583c70b560d0c0f0801b017f07e4101401b805e048c01780b706b20cd40ee822b078e0eaca2281ef00ca00bc1d59445049a166c308801a816f0f1c0cf802f016e1a0c1ac83ab288a02cc2ab81ed035205d405f80c308e614ba061c02f075602dca2281750352155c0f680b306b21a0c05f82f5018605540a9887d06550556137802e81870adc1c540bf84560f1c2d587931bda0e3415b815507160f1c19a80c30e7a21f405f4155805e3ddc2398fa901860554046850b065107165348a5b1342299205dc4ff01762aca0cfc6b50951048e0d49260816f048c05b40d1a2a600ba05fc60b054102de0178359033e05d41d580bf01a2071414880b7035204740e6838b066907a6341846c839b00bc05f817504560f1c1d585ab0c16073205bc3c702ea02dc71e832e838b08ac806910c81a300bc1ac83c704560a840688107040249dc223850123460002068c3c701a20cba0cfc02f06b205d411583c7075616ac0d49261038a067c19a832f056e18fc01783ab0c1607cc96f8325110207a20f9c02f0c16167c91385e903d325e47fb91350e79071625481c50cfa28120cfd2190d060d640f48637033e130c240419f805e041c0d492610456067c1c541e9805e041c0d49261045614340f4819f805e0eac2ab81750ae2129c12c819e83d300bc0d4838a83cf001c5b18205042239e20e8c6a10d3e17120e4c3250cd603620dac4430af207ca0d9c8cf001e49120ccc71d071100be01781b282231fac9b540e180fa109407e40d58aaa1e3c2ce40cd85b63bc205dc29b09a902d61bd83651d19018674890450832413a026c061009902be05780b51c060dec68a40b588320d9468e40af892a346204dc3b70222066204cc3e700e6185c06c408f877a3baa03bca63015e294a030c061032a107c8224061a0760d9481f404da07a413c20d9042808b142c938404187c2327a017c009036900662f2849a8017154428684c309661304982400983520b7c004802f0032002400580bb008201143a784f8808b00240d48041016a140a020c009035209ac0f48076807b3bdc81780f11e7d002e004800b07e6113c004402f80161a8c004400b801215840ba800b017e08e42c0915123660a0a005c009001600661dd82aa801706a4135807d011a026c1ac8e88801300f428281a904d6026c012802f00f60d640058009011a0e142878e9a801706a41d040098352026c0178359001609ac03d8009009a0f7441887d100320104022806124ba094c1df8096808b023c74c4041864a010474c8e89098a081c1df8e691d3e0cb422d8314808301848eb4019809a06a404d802f06b209ac03d80190f2a140c7518045087e010419291e10199011683c9071046a115c0a68263210500660d4809b005e0d64005826b00f600640229079205e10ac3738ffe808b06a404d802f06b2002c00c826b00f600241e48045011f3a247518e970dce115c74f404d83520b2a022c70f0272023a005c26b044201dc005848f059601ec86383dd0856032c417809f05fa1f7430c812b02260592017c1a9013100260d48099035200240d480e1004a0d44135809b008a147401740459e7248c40758e6f01aa0682017c26b00f60d4404d8895005e08f47ca8e7a805f0114363804d0eaa026c017404587a2011416881d104f103860d4826b04420264282802501c2123c15982cd05d20a5c09981c9041e244439081e71eca092a070c1a901360d44135809900f614148178e9901c20aa2282c1a90011140e3ca809b0e05)) (q (ReplayFast.packedGroup 6 0x9f423e40f1811a054c08c80d5083212ec6878d1100c503763e480dc81cb02dc18840d7a4ce01ac319405b84da40d402d40c9983a150205fcda30ec102ee0fc81f504d5025e1a58c86812b45f40ee4081876e1a3203fc395072e2c4a032c2931059013e229840280771ecc20a88cf0b664e2c06c86d100760582026c0ef01e203d4726403f822608da010c443183a0c2200cc0652202025411a40179f62106c7da400f855618f41544003801e0d6400b81ab074e049400182070c0e3fb49028018802f003c1ab8003016e081c8fe86ab01ad003e10380030266030c04680b723fa1aac30392050c6a07a42f2942f0c92069c65540038186000c103808d016e080c05d88d5001e12040e082b1002e0dbc1be837f079206ac5a68bbb024a416c25a82ef08fe096c80a851b14e9005e15888d5249a3d12007c2070002081c046800301760d5c00783c9001202dc46a81330186005c1b0819d088a0f240528177056208d4241844b064e049c15c82e7009e01340639229007d005e1ab83c902ee04cc103820324b6184400981a6801f01fc103808d000602ec05b8203035605d4092800f002e1844a34926d00260ae200bc00f040e000c0d580c3016e04cc04688d50176074c0009215169a05d41ab801700420f1c1b0838b0956018c7ee4021854a3a5200bc3a7024a2d340ba82b1040607b405980170e3a09cc6e3853d08f61124010841302ce0c641c692291a8e00fe28d82d8802f080c15c828f00d60a1c8e9400f840e023400180bb03560e9c0928b4d02ea01fc1ab82b1018602dc46a813304064404222860d08f2005c007803f0672074c1bf84bd0a82126c5e5813b018a096c74a403f8a120c6c01f926d069208bc3c8407f86ae081c0468003017604cc06180b7226a0f2c5c5935b051a1adc0cc818d035605d45a68125074e126c03f81d5200101de53a834f1549000e061820700060d64341808d08d9000e03b84c309661304001835701ca0cdc1d282f30706018a03fc1f50841000e03b84c309661304158807f05ee000c404806280ff0dd41bb806280ef496405b84c30982081c046915f012e0d641ab849b10de0b141d380c7010201dc723807f096d01de04080c7011a2acc03b807f91aa01fa03bc0771c8d0206040807d14ee2acc54185a314a5025e103808d001607a202dc09717a9015e22d824080ab015c02a80c31d8e015c02a841d018642b202ac3e705a2032402a8eb280af20240a880bf036e016c0aa84431e5207c40918f250d56015a0f8c1f11e51016e0a8805b036f387c6fa85e30b85016e05f805b211e10c4061909a80b7307405f81511012016c14c88090366080c8518541083212cc857405ba2be02fc0a8847b08f2083446a81b3214606dc20c90af0982130c8048f53216a409485b8f8100b643c42ed420d889211e423d852b017e054420780b7041a048e09190a2841b30740ee915f0bc649141818047056e0acc37c92150c721ba413685d71506123420c8492817f05447558ec10bc608342028203001e233c10780b7248e077437480be841b3484404844300c612cc166805f1d7905460a8820d1d7a0d94759420d81863b1a0a8c36d041a020411e80b711aa08ec8af84c3040613042598f7d02a20db41bd88091c0e407c17c90a9085a11fc2ed860d1e9e1fd48538801200508ee404823a847b0db41bd909e8477381c0f8420d86da423a0f8c4b300c5074e03e808114e906d6303821f08861a6c92b41a399422afc59b419f86b20d841ab4103877200a207bc203094e0d7a076c2030479033e0da8f2881934254168909e81771a0c1ac8480809b031c12b84ed130e033c1ac401380d6040a008c0c3062a00443af80bb0026019426684150b621b9c026401381762354008875f0bce0c540cf81cd0186000405780d922be43cc90884b9098e003c943847f08f21b9c00985d7035a00941c28ced151902ee008875f0bce0c540cf81cd0186000405d80af01b2457c2d390f3242212e426380c905c6103c23f84790c4a07e437386950bae06b438a81ed156606ac0f8942d06ae074c0f38a5314d2192c53240bb839a030c1064011862a030c00885b30bd20364032823b0829004e3fe86950c8648aa008c0c3039a0c5400982010db21b9c04680d922be169c87992110bb20a6c008800f2396036c46a841509fa0dc405d80ed0346067441b8152817703dc1b784a880270c540cf80c3011a03642d390f3053650cc009800f2202120c05d927705a50c5637186368623080c106430f88ee1174559904301e23bea182ca5f15924e6459b42eda0d241d420f907285d34d149c9417b82aa05ec88540c9841e032206ac4ef01aa107423740d59d2e106483540c984060322017c0d5005d0b7e897802e808b0114017400b801600ba168c4ad005d015e02b802e859b1404017416182c200ba0e1c1c3005d0826104802e85970c14017406780ce00ba041c083005d0b1e176802e856f13ec01742b3899200ba14dc4f5005d0a66234802e80c7018c0174297897e00ba148c499005d07de0fb802e850b1a040174283858e00ba082c105005d09e635c802e84df117c017423f847e00ba060c0c1005d09ae67e802e84d3315c01742659a3600ba12cc997005d094e4c0802e8497319c017423da4e200ba11dc979005d08e62d6802e846f43a40174235a59e) (q (ReplayFast.packedGroup 6 0x303c0c28c22807b4b94416882b094605b401dc3b5037e00cc66c8cd707d208fc19e8024806300cc64340298152109c066804118450086003800915a600640148007001a0784001802f00122bcc589829d25ca20bc3ee80331606152c65b8707004204ac01f81648043000c0148407000200f4010803a80530094003800d03c2000c017800904062bcc571893115a62c4c58a807f069e0a74972810124fa0d8c4168aed0e421c8c34c90e300662c0c2a582f10cc632dc38381d1057e0d6435f819d0145008600381772312007e20380f68033006403b8007001a00240f08003005e2a9452b8ac315820c84692802902d620b41018217047e0094559856b009d006600080270186006404680070012007c36e803d004a0e140e98021006100f60468007007a46241ab8060807b02340038069007a012c030c1c124b20352025c33505c21cec341924101a900f60bb835706b20f241ce84f106c1007e00c808d000e05dc48f801f007646241e481cd04ee13c40cf8488807702341ab81c105d60464078836d1d35007e04680d9001200941c281d3003e00c6559801100760faa00fc1e102ee018c2558401023e098200cc08d01860064012891f286e181c06c8a750066033a00cc007011a030c0a083570382035492c84f3112a00648af814f14e900660f0817b014d003605d81f9004d001e030800719d206aa003c003000e00f460e80950dba11e448f80610dc21b6446380d9101203b400c8299001a033c00f4019800e00f460e80950dba11e448f80610dc21b644638809022a03b4203840b001a007c328835922fa06ac2a092910032043c0cf401989b2043438581d5057607ba003c0ed007a006405d8407001a007c003835703821d040a4831300f600c2003c03d00c2006408a891f0006307404a80ed080e003400f81ab000e102c8be804b01b60b3c268855f0e2a13da003c3ab06b2001c04e81c92675027612d85c8800f1214003404b80c206ac1d58c1d012a00f48d388a323a649bc07181250391007e5bb8a7516362d845cf83970055006600c801f022a018460e80950c6a490437480110bca17841368aad1b8d006601e80c30031007e001891f00c203b401e8c1d015e03648af8001021217b4025820303560eac04e9261024a12ec08e814306b21a0c23f801f034239a420881c50019027660e94331b8e4cea025c04b1596149c04e411580c200f42d984090c0e000c06c8109840610141cf809d83da06aa030c09d054a00f4303840900c10276076803d054a03bc08480938406000c0d58093013a49840858621094e101c9d78358813b000c5a6835903b61a0c81a809d1505042e9bd8fdd24c2051c10c4093983a000c0d5880900221b8c36c840701b2082c20585e9169a046c5e983590de2024c1144109854a307440486c507fa04b2077cc1d00060252076cc1d000600ba071d33b04d20d641bc403d80061294046840b24ba498c21c84872706038c0d5917d03da09a4152868306b200f2071c08d0816497460e8407005e00340d58b4d14be2a944d08a96819f457c1c28e7e808f14f429f853708d63f74023831e818b011c0de4093828e080c0bc4035806a3caa038c0c32099016e1298027811a006600183d90032009c02d90a508323b0a02dc37b06ca3ae2013c3d900320f8c75f401984b2087c0d940179f62009c02d8607002e3eac2f180191ae635c46db8e6708323fac7d9405b8032005c7d58fb506da48ec7334019840e087a00bc05b004e055400b83e71ae2107473386070032033c31b405b802e10d402d401784a6005a02dcfb304a60652013c253004e399c1b6841d1f6a3eac12c81b2804f094c046401381a61192003c00703ce1824076891f012601c493383c7004e06a421a8ff523fa078c0008333002636ca013c0ed03ce001c48f9267078e038c049925900e208043718027018a016c0dc851280b7001c92c81e7004e016c1a78c8715e6327c2d18bc680b7031c02d40c5806e0312071c0e3255903160b98009018a1a0c1588f6b0435031606a805b080e031469c824c81db079c35a891e8127079c00386090dde177c7f580ec80d7006c0d5404d81de013476980f31c8900ce01984a524b2024c035840b046a0454085810900c3000c030410b8bd2089a084c0330276024c209810b00d608d492c84a5004e05547fd944b1a0604244334115983a0ff400180ae816b410c1ef904a812700cc92c83f30276000401984a502aa02d400180af00c61b1420084ab2202007c11a82c301260aa43738ffa816b000c01984a500c302d4030403382aa454401981150276049e06180d8822b3ca409d86070d35009e404861502c2009c085c11b07ea0002013ca6d123e1854093807102c2475c1fb80271f7e48c40318153123e01c40d582bd021604ca013c07102c2475c30a8115004e054c2218155085e054427388d482c305540388615022a4544001925d01b105460dd8496822b06d47f681150bbe3ca2093c12724b2049c30a81551e5245442ef8feb0bbe49a460e815503ba064421d4127804e054c0388155000e475c92e9150804f009c093400782a2001c10882131d21054e48f8c1d05110546003939b1d1104ee001821e826708649448620816b02d4747836d2085049e7948bcb01a1048e24780a905b60602078c0f1011a054c08c80d50832) (ReplayFast.packedGroup 6 0x30c014802480cb20ac97280508027000c64e8013166d011686e8471157e0092009c003000a30740438c87091e01940098bc7086602ac0228283226a1b0c64f869301860cfc4078f0f213e185c105841e808b0014601809301a60f040fd4013800a06ac0438c87091e01940b9807d033607cc62f8013025e023c00b87f102921f44022807680fb00140d58087190e123c0328c9f0a961974046807d012e026460180d306aa0d6c07d856d0d321f2c012857b21ba023c62f409987564cec0ba913505ea006c0088372812f0eac643874f02ea027c05c80b301260f3c36182f5003608ac03a80d720a5023600281ab010e321c64f865d0a960eac24780650e9e05d4046809f0172101c04983cf05ea006c9a682870655024e00281eb180502360d58087193e101c0028c87004a15b45a68c3500363d240888c0280cb0194643808780662dda032c005000606ac65093c11806113403284330cba021c64f4065800601943c9805a80cb30740018005091e11340d58ca12782300c0b983af010e2f1c05586530196019420382b5004a030c55f87ed0fe221343e887b108c603f404c86d680cb00145e380ab194203843e590dd0346019401240878e9a006c03a8c5f026a0bfc0124085800a33649e08c0e81073074378407582ea01d203bc07d01f501b6002817302be2d4c8b98ac880d30e5416e827080a74b94569404b986a4cdc008886e800b2a94001800500a62a5c0048a5701064cdc0bb806d15662af414f8a8300962a7c1e480690562029412a822d05921eea025c00500a62a5c0048a5700da2acc2a680830e36012c561834502fa135c415811321b208dc2924053800a012c56183b900da2acc004864b14ad0016001804b15862af452f805314ae01b455980770009014e0258ac30106019c54b82ff05022ae409a8a9e8097020c1988a970096297c02983af04de0414546816f153d014e0258a5f01060cc454b806d1566295c02982830c9e2a340c78a83002a066c55c81a5153d012e0018083066207cc0368ab3157a16bc0258a8314ae198454980ac8107000c55e806d15662b0444c88db0f6a4b9453a40678722019a03ad0fd0035015e0f98d82802b0eb40af81f3002a015c2de83810e6900fe1e88284806b30742218f29006a039c0aa8299044a020a01acc1d02ea131c4e9401d8006087c221927500de039c1f98035007e1d7c16b84d3003a056a036c03314e901a63a6877c807f080c01f4065816e11c2030c20303bd00560f9801480af02dc1a6405584060b8a029c1f3070d01460018b9c809f000c155404b83e607f2023c0030c6d010600182a8807f081c06f402d811a00b201bc037166d00f61a58c52807701ec09140358d164c52018c1ab05a604941a98118805f04ac39084dd01820092014c205004d008633080ab1242123c1c99115105620b441890dd10221f443d8806d0142038407c80fd0dae017411180530bee101c3538025114e44dc06e4019812e3102006d20906b1001e4048f3a8007000c0188c1d005e001c132800d140200cc0658b1b173e2ddc5d0860512c5003601a80070d6a30740068019029a4dec7ee80d9018a011c24140198062307400380950546492c008840b080e4974014400d8062307400386b5006a025400682a30456492c008840b080e00a46bf808525aa06b400d81b8801b001c2588031183a00d404a802f007600f4046801100aa036423a808700fa0084208801906b21a0c0068e9900ae39b2010c08d004a0e145a68020807b00ec0b98007096200c460e802f04ca102c2038019004a1a0c17d805103260e3c01e8bc7190e327c5528c3503961d7201ec83d14be2c8c01bcb5325fa2d0a01ac031035600c460e80950dc649e4374803d000e05d4930818b0082497401f835706b20f1c01b82b1006a0bdc2f086070c6a101c08540418d6a30740748075228a4dea01fc031007a498492e8031183a02543748620807b00c460e80950dc6001c01d84e30062307404a86e31e4600bc374860724d2024a01dc1ab0063307401780070d6a0994004937f1e7203ac063822100621ba4313940f052a175c5528a5700ee2b0c5608475020500c601880071e7200249bf86b5078a031c13a86c7007600f41ab81c11e063c0401f8364807b00c40038f3900124dfc35a80eb018e12c429380db0c46503c01e403f9e063c1c78285f70b9618ec8b18416807b00941c292c907a900ee00386b5183a03ac24184490a4e036c9bf8f39005e38b2018c0071e7200249bf86b501d60f1411080c7183a00bc78c8ed100623c5401d8f170dce3bea01dc5f71e1a001c13a86c708ea18ec2e580f30d4a390c93d808d111e105a018c6e30dd249641874029800e0a8c35a88df0dda0364008840b035600dc274801b029216fa010c3590d0641ec74d836d20e500660b9821a801b0d643418e3e800f0034010800703c2000c017801916c22ddc5cf83e122ea01945c6400d803201ec010816d000e00340f08003005e002425180290062300c4f78c9f1942153c1d183c30066321c28b8dcd03fe03343ef87e30fd21954331845121b21f7446d8f8b080e00942b587790eee20942fe872309b6137c0b485c48063128c0b692e500fe20ac41687e1271200ec6078217184500a600c807b0042001c00681e1000600bc004802900624b9403f882d007a)))) (q (q (ReplayFast.packedGroup 6 0x20ac6118f650d86207c12481d8802b004c00583b7002200141d78015177a05c428a80a317d609bc5d34015802a0bfc0058013004a161c27040158026002c0028341003613840188025002a309463e816f18a9002e0028013008a2d0c597806d013200a41d98ac9011200445a98b230d2e430c415882d1062206c3d8800b06a62cac00d902f002e092c0f98707234204a41318366802f2c9c5978b2b055e004c1c890d9075e1d340ba804505162d541e98647061a1a7416a87210da60874327853b071a46844e980c90dfa030c81b85328017004c0228005165e2d0c0148ac9218620c43d8882b21b20ecc0448b5300222c8c04c800b05fe0a2a005c045049607cc38c82df0c9e19d4369869907e202fc0a48016800b004c022800b056200645a18029159200ac5a9800501122c8c1f681d9010100ae00c8b4300522b24140800a8053011400980c5053e02a41d8808116460a145a9401980260edc00c80450112002c40481ab074e0a04014882b25ca2e7a014c013076e437440b90d7004a00a467a887b0af63b2c0158c228033004c1db800b0032335c1cb921f1056437440b90d7004a20240d583a70052336443d857b1d96303c015c699043a028c13f40198016004c1d4810519b22e34014882b25c9002e00c806b005e004c022800b18820e4490f882b21ba0edc0428c0f014600ac0cb802502561ce4060400b802600bc1db8019008a026406280890016314c589801b184626841a580a3006e0092005c1ab0032066c0228099005e004c00d800b004a00c462a8c250696028c01bc007015500c600983b7008a029c5f7940d005220aa017c019002601145a18b2b072200bc5a9819b01020c145aa83db003620ac59390d9264e099c012402f8026011404480a907da006c5644019808a004c00c8b4316460a7c052801115922d4c1d882970101006600c8bd51882004c1db8045222a20ac86e90d7069600a40128cd900ae21ec66b81cf181d006600983b7008a0314044801115b62ecc5f4839107b620ac00c803b17d5006601480128023011404c8013222a1984050882d1062204442687d10f62091c231808f00ba1b5c2e78423042a17dc6d08ca480170ebc082874d02620a04017400180021d3401b40018026004401280011686116466b40018026006404a80010022052401280450132002c5a980e7011242b404085e901f1002e1db84e101120cec005803c803300040088149002600940228027003200dc01883b709c202241a78b9e806f011400c8099000200440a48013004a04ac1f383af020a0a04040802f16562d541c8940d0ad6191c4168b27109a006c59186610142118a017c045002626842b68c550136029c5d9807517dd006600080110292004c012812b1686013c2708281003100460228011080e03c2008c011018608140e980e51d7100460038095004e05d40b98045094e032492c84a5080e11e40088436804f1d3c3a68060800300040138024800300bc00b80c3000201cc0098045006e02640468b4309c20cec0b180491db900de01780170186000403d8073002609142708b1a805f00040e98073002601140ab815907ba20ac41690d921c6009c01280bf02622d0c04c889916a60ebc082820707f62d541699327030e0474593828701a5009e0008007880e074a000c175008a009c0618007000203c4008802f006e011c07282d3086e11e40414037808a03c40618025017e0e1409880311d5e0ebc165402f9cc63eb4072805e800f01140178007006e013404c84a51cc501360098c6f068a13841804037808a00bc0038027009a01843a7804f013200da027c013076e011466b839711260f6c5ea882b00ea437460780a3032d01360098045005e001c01380c30e9a08e41408037013233640338c40806f00dc7cc4007804e004c0228b43013235a47cc80071f421a5c1a5803105022caa017c4a5005d00c65a18013008a01845a980050e9e0224591807507d900be0178131060100be01380c302ea004c0228b4301323abc1698d170232091409081870312132c1ee80ab1c8220b406580a121c62c8c44c8b5313a600c4017825123be0132013c045012a009c00b843d040a3ae4012809902622d0a01dc3af020900de0208075009d001601b8004804300ec002400d80420012001c0030019001e0018006812b307404a40fb86d20012007c003001d03e660e813881c3038400240f78856001202ec05d000903d660e822481e7000c0ad40f1884a0012076c165000903a622a800481cf000c24840e380060a42015c02b0009037e267800481bb0b04002404d809a001206cc5170009035e60e84ae81ab000c8ec40d39e9a0012067c2e5000903361f08004818b4e6400240bb983a08ca05ccc1d07f902ce00193a8815f4e2400240ad983a12f2055d0c7000902a68b98004814f4f0400240a5a5fa0012051c0d3000902860558004813b02a40024099891e001204bc003183d024e0018cee811f03f4002407b80f60012046c0f50009022e0018c9c80fb000c588407780060a9a032c00319a501860018792808b000c0028013169e4a0c5888175011631e40228cf10e9e0f2c14b8cef072e019403a8c1f005601840124065800a000c0228cf1011631e41e5829719de0e5c3a783b717ce0f6c97e882b19a64374296404580ca00a686e804521ae) (ReplayFast.packedGroup 5 0x3ca422285e7022607da00bc2350c1a00040bb80e301aa33d408d8034802b0ee49c9856b01fd004e003800500060e54000817700ca303c4ac882b105a43640088cd900d24c9c08b80251882101c11f834719ad00460018395000a303c4ac882d21c61f841da800107a200441428cd70a9e4eec9d883d702261c1c62080b10082052a008c0650002002406383c500ee03ec0f98efc800f00140008009000e002c0088cd905064d5407d40118002002c008800500060e549c9882f0fba005462080db0025005600092310256000c08b80ed1719004e00081770406002c0089439019220c43e8882d0fc200140038003072a004c778817f01c2335c08982070639004ea1c800100160f340048177078a43f43189267001d00460028003072a1a643618cd907724e4c415882d21b21f843bc85110ad6060c9ff80250226310425380b708c20b1a005c1770172452c13c8235060e094c0378060800f00040bb8065017209e411a830704ba01bc0494005800e000c05787e1105a4b943f287d1013a0e541ee83db07620012003c003019a000400480cb0372033c04b4005889a000442a800b011e001c002400b81320142002c009011e074c0ae8163040e38047bd8f0d2086041c3d980c70072097c1278ace80070004004808b15e6021c64380d9013215340548c9f0006300c3168bc7007e0eb465080dd0c9e4cd43839337186a2e241cd80df0fbe317c06590d923124c9c01240038002022c0048af3010e321c0548c9f000a000c08b804a800b101c00083cd246203ac045800915e6021c64380a9193e05dc01280051fc22e241d6822b093e30d46d783230c66193499b40058002022c0048af3010e321c0548c9f05063284918874d0fbe43646c08c5f027a04dc0018113022e30d41d4871b0dfe08c40fb916b2065000e000808b010e321c0048af300422dda000c1ab00060ebc3a681750002011422185a900c6082400280c3003a1b1405c80bb006a13944ba80f101e601dc45184eb0c2202d2002c74d02ea110c94c80ad043d000e001806101dd000e3a781750002011403181c7004a00145a9800b01e2035c0e1800300ee01c2005c0010e9e05d4031844303ae002c591836b008a197c0008013164e090c490400b8d460002002c001038e00940198b9f08b2004a001c74f02ea018c07880d7038601dc1c290428003004c022800500160edc0088c6f035605d40008171035e14541a290c30196028c2b68cd91056303c012874f103e44d41e78f650d86030c3908407008e00b41ae80f100060bb2008c1ab0026002c1db8011008a0224002801518f60e645f481710a2a430c06580a319ea)) (q (ReplayFast.packedGroup 4 0x2c0c0058b1507720224589874d013205dc24f82ad001a0e4457490fd15da0d1486188e315a60d5c415802500f603dc40f813f013e0c2c25881e5080e0244023814e801b0004002800900fa000c0038b0300162c541dc80891626127c156822b075a48c409583cd01d61d3404c9393105620c440f87b1001a2bb41a2830b0202079401282a10d321b5456984070851003611583cd246203ac0bb940f00b22674012800f0d320052005c005000200240038b03000601f40058b13014a022456d83b526aa2b8a005c00107a21dbc0028009000e2c0c03e800305060a145718adb076a0032003c00300020024002800715c6002c58a801112b2430c1c7807f020a2bb2008c005000200240058b15000e2b8c001807d02ee20c43e883e51e520344327809f124203840a28ada801700140008009000e2b8c001807d02ee1a7400580150361002e0018001001205540bb807f01ea4d12003c00101d6002a002c003072a00040048177000a001c0ce81b900b6030c013801300ca303c00886470ad6007c012401380f2127420080d1017a010c13d80b3043100460008009000e06e4002801119b1001e0018395000205dc003801300661b1411a80250d32005400b882d12b22d8200bc235000205dc05c86c500060e543f08293002e0f9417e831708ce) (q (ReplayFast.packedGroup 2 0x24001800500a60014000800900162c5403e8003000e2c0c007800d15c61a741dc808916260eb404c8177105620c486c87b1264e1b4c012864f266a103c02a8022801f026456d80c701d20ba4330882d106221343e887b108c6023c36b83e700e6185c0938f12801b0004918812b000a002403e8003000e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32928 : (runProg 6 (evenMask 217) (s32928,get4 s32928 0) p32928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7547,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),Z4570,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u106 Z1756 106),(R Z5538 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2590 49),(R Z6604 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3765,Z7725,(R u12 Z161 12)⟩,⟨Z1175,(R Z4809 u72 72),Z1175,Z1175⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2775,Z6812,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4006 u72 72) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5160,Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z5968,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2934 113),(R Z6984 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4334,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6364,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3258,Z7278,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7608 u104 104),(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),Z4619,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5583,Z1833,Z1833⟩,⟨(R Z2650 u60 60),Z6660,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z250,Z3821,(R (R Z7802 u64 64) u104 104),Z250⟩,⟨Z1200,(R (R Z4853 u72 72) u96 96),Z1200,Z1200⟩,⟨Z2083,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2083,Z2083⟩,⟨Z2805,Z6837,Z2805,Z2805⟩⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨(R u45 Z2305 45),Z6012,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2999,Z7032,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4398,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),Z6424,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z7345 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7651 u24 24) u64 64),(R u65 Z65 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨(R Z1870 u104 104),(R (R Z5622 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6723 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3853,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1315,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1315,Z1315⟩,⟨(R u106 Z2176 106),Z5788,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2832 103),Z6869,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z557,(R Z4210 u96 96),Z557,Z557⟩,⟨(R u12 Z1416 12),Z5281,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),Z6096,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u124 124),(R (R Z7110 u24 24) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4459 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5458 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6468 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R (R Z7681 u24 24) u64 64),(R u65 Z116 65)⟩,⟨Z1136,(R Z4783 u72 72),Z1136,Z1136⟩,⟨Z1946,(R Z5661 u96 96),Z1946,Z1946⟩,⟨Z2750,Z6768,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z341 103),Z3882,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1345,Z5111,Z1345,Z1345⟩,⟨(R Z2211 u35 35),Z5859,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2875,(R Z6947 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4270 u84 84) u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),Z6220,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3199,(R Z7203 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R Z933 u84 84),(R Z4519 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5500 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z7552,(R u1 Z11 1)⟩,⟨Z993,Z4582,Z993,Z993⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5548 u60 60) u124 124),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2605 113),(R Z6616 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3773,(R Z7732 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1180,(R Z4814 u72 72),Z1180,Z1180⟩,⟨Z2043,(R Z5723 u96 96),Z2043,Z2043⟩,⟨Z2779,(R Z6818 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4015 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5179,Z1380,Z1380⟩,⟨(R u106 Z2270 106),Z5980,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2953,(R Z6991 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z709 80),Z4354,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),(R Z5385 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),Z6378,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3292,Z7310,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7622 u64 64),(R u1 Z37 1)⟩,⟨Z1065,(R (R Z4681 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1837,Z5589,Z1837,Z1837⟩,⟨(R Z2654 u60 60),Z6676,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z262,Z3826,(R Z7809 u104 104),Z262⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4858 u72 72) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5758 u60 60) u124 124),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2816 103),Z6842,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4150,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z6028 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4411 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),Z5430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z6436,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,(R Z7352 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R (R Z7663 u24 24) u104 104),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),(R (R Z4722 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5642,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6736 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3857,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1322,(R (R Z5070 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u106 Z2180 106),Z5805,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2841,(R Z6880 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z561 u76 76),Z4230,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1424,(R (R Z5300 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R Z6122 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7120 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,(R Z4471 u96 96),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5463 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z6476 u24 24),Z2522,Z2522⟩,⟨Z3390,(R Z7501 u24 24),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7689 u104 104),(R u65 Z126 65)⟩,⟨Z1142,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1142,Z1142⟩,⟨Z1957,Z5674,Z1957,Z1957⟩,⟨Z2754,Z6793,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R Z3895 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,(R (R Z5124 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u99 Z2220 99),Z5864,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2884,Z6952,Z2884,Z2884⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4290 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5353 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R Z6264 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,Z7210,Z3207,Z3207⟩⟩,⟨⟨Z953,(R Z4537 u96 96),Z953,Z953⟩,⟨(R Z1733 u42 42),(R (R Z5506 u60 60) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2554 113),Z6528,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z7525,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7567 u24 24),(R u65 Z20 65)⟩,⟨Z1003,Z4602,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5557,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6630,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R (R Z7747 u64 64) u104 104),(R u1 Z195 1)⟩,⟨Z1184,(R (R Z4827 u72 72) u96 96),Z1184,Z1184⟩,⟨Z2047,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2047,Z2047⟩,⟨Z2783,(R Z6823 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z455,(R Z4034 u72 72),Z455,Z455⟩,⟨Z1388,(R (R Z5187 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z5988,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2978 106),(R Z7014 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z715,Z4362,Z715,Z715⟩,⟨(R u29 Z1501 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6392,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3311 u124 124),Z7316,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7636 u24 24),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4690,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1847 99),(R Z5599 u96 96),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6688 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z269,Z3830,(R Z7822 u64 64),Z269⟩,⟨(R u93 Z1281 93),(R Z4872 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2821 103),(R Z6857 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4177 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1408,(R Z5259 u96 96),Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R Z6056 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R Z7087 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4422,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6450 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z7376 u64 64) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7668 u24 24),Z88⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨Z1927,Z5648,Z1927,Z1927⟩,⟨Z2736,Z6748,Z2736,Z2736⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨(R u106 Z2185 106),Z5810,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6894,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4242 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5309,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7150 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,Z4498,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5475,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),(R Z6486 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3395,(R Z7506 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3756,(R Z7696 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1146,(R (R Z4794 u72 72) u84 84),Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5678,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2764,Z6799,Z2764,Z2764⟩⟩,⟨⟨Z357,(R Z3978 u72 72),Z357,Z357⟩,⟨Z1355,(R Z5142 u96 96),Z1355,Z1355⟩,⟨(R u99 Z2229 99),(R (R Z5870 u60 60) u124 124),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2893,Z6957,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4306 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z6290 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3228,(R (R Z7237 u24 24) u64 64),Z3228,Z3228⟩⟩,⟨⟨Z960,(R (R (R Z4542 u60 60) u96 96) u124 124),Z960,Z960⟩,⟨(R Z1737 u42 42),(R Z5521 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),Z6544,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,(R Z7539 u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z7582,(R u65 Z25 65)⟩,⟨(R Z1010 u24 24),(R (R Z4611 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1829,(R (R Z5574 u60 60) u124 124),Z1829,Z1829⟩,⟨Z2640,Z6644,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z232 65),Z3811,Z7761,(R u65 Z232 65)⟩,⟨Z1196,(R Z4836 u72 72),Z1196,Z1196⟩,⟨(R Z2051 u39 39),(R (R (R Z5744 u60 60) u96 96) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2787,(R Z6831 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z484 u42 42),(R Z4043 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1392,(R Z5198 u84 84),Z1392,Z1392⟩,⟨(R u45 Z2301 45),Z6002,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,Z7018,Z2990,Z2990⟩⟩,⟨⟨(R Z747 u16 16),(R Z4378 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5410 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2477 80),(R Z6404 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R Z7335 u24 24) u104 104),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7642 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z4699 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u99 Z1854 99),(R Z5607 u96 96),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6708 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z290,Z3847,Z7835,Z290⟩,⟨(R u93 Z1293 93),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2170 106),(R (R Z5783 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2828,(R (R Z6862 u64 64) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z551,(R Z4190 u84 84),Z551,Z551⟩,⟨Z1412,(R Z5266 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z7091,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4434,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5448,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z6456 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7489 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R Z7674 u24 24),(R u1 Z99 1)⟩,⟨Z1132,(R Z4767 u72 72),Z1132,Z1132⟩,⟨Z1937,(R Z5654 u96 96),Z1937,Z1937⟩,⟨Z2745,Z6757,Z2745,Z2745⟩⟩,⟨⟨(R Z324 u39 39),Z3878,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨Z2189,(R (R Z5815 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2868,Z6918,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z574 12),(R Z4253 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R Z5318 u84 84),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6186 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3181 u64 64),Z7177,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z929,Z4507,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z5495,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3412,(R (R Z7511 u24 24) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R (R Z7711 u64 64) u104 104),(R u12 Z152 12)⟩,⟨Z1161,(R Z4799 u72 72),Z1161,Z1161⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5702 u60 60) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2771,(R Z6806 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3994 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,Z5151,Z1359,Z1359⟩,⟨Z2238,Z5938,Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R (R Z6974 u24 24) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5373 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6354 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),Z7250,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z981,(R Z4550 u96 96),Z981,Z981⟩,⟨(R u106 Z1752 106),Z5531,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2577 49),(R Z6565 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7543 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,Z7548,(R u1 Z6 1)⟩,⟨Z988,(R (R Z4577 u60 60) u124 124),Z988,Z988⟩,⟨(R u106 Z1758 106),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2602 113),(R Z6606 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z164,Z3767,(R Z7726 u64 64),Z164⟩,⟨Z1177,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1177,Z1177⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5719 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2776,Z6813,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4007 u72 72) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1370,(R (R Z5162 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z5974,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2939 113),Z6986,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4345,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5380 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R Z6370 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3260,Z7285,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,Z7612,(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1051 29),Z4674,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R (R Z5584 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2651,Z6664,Z2651,Z2651⟩⟩,⟨⟨Z255,Z3823,(R Z7803 u104 104),Z255⟩,⟨Z1231,(R (R Z4855 u72 72) u96 96),Z1231,Z1231⟩,⟨(R u45 Z2096 45),(R Z5752 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2809,(R Z6838 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u106 Z503 106),Z4134,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R (R Z5219 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,Z7039,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z758 80),Z4406,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1510 29),Z5425,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z7346,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7660 u24 24) u104 104),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),Z4715,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5623,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1316,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1316,Z1316⟩,⟨(R u106 Z2177 106),Z5802,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u103 Z2833 103),(R Z6873 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z558,(R Z4211 u96 96),Z558,Z558⟩,⟨Z1418,(R (R Z5282 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2329,(R Z6100 u64 64),Z2329,Z2329⟩,⟨(R Z3049 u124 124),(R Z7111 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4463,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5459 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z6470 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7684 u24 24) u64 64),(R u65 Z117 65)⟩,⟨Z1137,(R (R Z4784 u72 72) u84 84),Z1137,Z1137⟩,⟨Z1947,(R Z5662 u96 96),Z1947,Z1947⟩,⟨Z2751,(R Z6771 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R u103 Z342 103),Z3883,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1346,(R (R Z5112 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2212,(R (R Z5860 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2877,Z6948,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z585 12),(R Z4274 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1472 29),(R Z5342 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2365 109),Z6224,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3202,Z7205,Z3202,Z3202⟩⟩,⟨⟨Z934,(R Z4530 u96 96),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5501,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R Z7521 u64 64),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R Z7556 u64 64),(R u1 Z16 1)⟩,⟨Z997,Z4583,Z997,Z997⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5553,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2612 113),(R Z6620 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3793,(R Z7741 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R Z4817 u72 72),Z1181,Z1181⟩,⟨Z2044,(R Z5724 u96 96),Z2044,Z2044⟩,⟨Z2780,(R Z6819 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R Z4026 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5180 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2273,(R Z5982 u24 24),Z2273,Z2273⟩,⟨(R (R Z2969 u42 42) u60 60),Z6994,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4355,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),(R Z5386 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6380,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,(R Z7312 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7625,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5594,Z1838,Z1838⟩,⟨Z2660,Z6680,Z2660,Z2660⟩⟩,⟨⟨Z263,Z3827,(R Z7810 u104 104),Z263⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4859 u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5759,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2817,Z6843,Z2817,Z2817⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨Z1404,(R (R Z5244 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6036,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u60 60),(R Z7083 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4414,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1534 93),(R Z5432 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6444,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R Z7361 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R (R Z7665 u24 24) u104 104),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),(R (R Z4723 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5644 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2726 113),Z6737,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1323,(R Z5073 u84 84),Z1323,Z1323⟩,⟨(R u106 Z2182 106),Z5806,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R Z562 u76 76),Z4231,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),Z5302,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7127 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z894,Z4478,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z6480 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3392,(R Z7502 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3735,Z7690,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1143,(R (R Z4789 u72 72) u84 84),Z1143,Z1143⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨Z2757,(R Z6794 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z3935,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z5129,Z1350,Z1350⟩,⟨(R u99 Z2223 99),(R (R Z5866 u60 60) u124 124),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z2887 u104 104),Z6953,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4298 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5359 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6268,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,(R Z7214 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z954,(R Z4538 u96 96),Z954,Z954⟩,⟨(R Z1734 u42 42),(R (R Z5507 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6529 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z7526,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7571 u24 24),(R u65 Z21 65)⟩,⟨Z1004,Z4606,Z1004,Z1004⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5558,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2616 113),Z6632,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7748,(R u65 Z221 65)⟩,⟨Z1190,(R Z4832 u72 72),Z1190,Z1190⟩,⟨Z2048,(R Z5741 u96 96),Z2048,Z2048⟩,⟨Z2784,(R Z6824 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z459,(R (R (R Z4038 u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1389,(R (R Z5190 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z5992,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R (R Z7015 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z722,Z4366,Z722,Z722⟩,⟨(R u29 Z1502 29),(R Z5407 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2468 80),Z6396,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7318,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7637 u24 24),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1848 99),(R Z5604 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2677 u84 84),Z6692,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z281,Z3842,Z7825,Z281⟩,⟨(R u93 Z1286 93),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2164 106),Z5778,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2822,(R Z6858 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4178 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1409,(R Z5263 u96 96),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6057,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z7088,Z3038,Z3038⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4423,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1554 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6451 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7382 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R Z7669 u24 24),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z4752 u72 72) u84 84),Z1127,Z1127⟩,⟨Z1934,(R (R Z5650 u60 60) u124 124),Z1934,Z1934⟩,⟨Z2737,(R Z6752 u24 24),Z2737,Z2737⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨Z1335,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1335,Z1335⟩,⟨(R u106 Z2186 106),(R (R Z5811 u60 60) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6899,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4243 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5310 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2357 109),Z6178,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7158,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R (R Z4502 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1604 u96 96),Z5476,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2527 49),(R Z6488 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3397,(R Z7508 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7705 u104 104),Z141⟩,⟨Z1147,(R (R Z4795 u72 72) u84 84),Z1147,Z1147⟩,⟨(R Z1974 u104 104),(R (R Z5695 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,Z6800,Z2768,Z2768⟩⟩,⟨⟨Z360,(R Z3982 u72 72),Z360,Z360⟩,⟨Z1356,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1356,Z1356⟩,⟨(R u99 Z2230 99),Z5871,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u49 Z2895 49),(R Z6958 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4310 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5368 u84 84) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3229,(R Z7240 u104 104),Z3229,Z3229⟩⟩,⟨⟨Z962,(R (R (R Z4543 u60 60) u96 96) u124 124),Z962,Z962⟩,⟨(R u106 Z1749 106),Z5527,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2574,Z6548,Z2574,Z2574⟩,⟨Z3465,(R Z7540 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7586,(R u65 Z26 65)⟩,⟨(R Z1014 u24 24),Z4614,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,Z5576,Z1830,Z1830⟩,⟨Z2644,Z6648,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7762 u64 64),(R u65 Z233 65)⟩,⟨Z1197,(R (R Z4838 u72 72) u96 96),Z1197,Z1197⟩,⟨(R Z2052 u39 39),(R Z5745 u96 96),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2791,Z6832,Z2791,Z2791⟩⟩,⟨⟨Z491,(R Z4046 u72 72),Z491,Z491⟩,⟨Z1393,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2991 106),Z7022,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4379 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5411 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2480 80),Z6408,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7336 u24 24),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R (R Z7644 u24 24) u104 104),(R u65 Z62 65)⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨Z1858,(R (R Z5614 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,Z3848,Z7844,Z291⟩,⟨(R u93 Z1299 93),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2171 106),Z5784,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2829 103),Z6863,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1413,Z5271,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6072 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R Z7094 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z6462 u24 24) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R (R Z7677 u24 24) u64 64),(R u1 Z100 1)⟩,⟨Z1133,(R (R Z4768 u72 72) u84 84),Z1133,Z1133⟩,⟨Z1940,(R Z5658 u96 96),Z1940,Z1940⟩,⟨Z2746,(R Z6763 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z325 u39 39),Z3879,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1342,(R (R Z5099 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2192,Z5853,Z2192,Z2192⟩,⟨Z2870,Z6921,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z575 12),(R Z4254 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),(R Z5322 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6192,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3182 u64 64),(R Z7180 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4510,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5496 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6496,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3433,Z7512,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,Z7712,(R u12 Z158 12)⟩,⟨Z1167,(R Z4801 u72 72),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5705 u60 60) u124 124),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2772,Z6807,Z2772,Z2772⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3999 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,(R (R Z5154 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2242,(R Z5950 u64 64),Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6975 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4326 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5376 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6356 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,(R Z7265 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z982,(R Z4551 u96 96),Z982,Z982⟩,⟨(R u106 Z1753 106),(R Z5533 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2579 49),(R Z6567 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,(R Z7544 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7550,(R u1 Z7 1)⟩,⟨Z991,(R (R Z4578 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1761 u97 97),(R Z5541 u96 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),(R Z6608 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3769,(R Z7729 u64 64),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1178,(R Z4811 u72 72),Z1178,Z1178⟩,⟨Z2041,(R Z5720 u96 96),Z2041,Z2041⟩,⟨Z2777,Z6814,Z2777,Z2777⟩⟩,⟨⟨Z429,(R Z4011 u72 72),Z429,Z429⟩,⟨Z1376,Z5163,Z1376,Z1376⟩,⟨(R (R Z2263 u42 42) u60 60),Z5976,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z2942,Z6987,Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),Z4346,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5381 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6372 u104 104),Z2435,Z2435⟩,⟨Z3261,(R Z7308 u24 24),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7618,Z35⟩,⟨(R u29 Z1056 29),Z4677,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,(R (R Z5585 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2652 u60 60),Z6668,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z259,Z3824,(R (R Z7807 u64 64) u104 104),Z259⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2107 u42 42),Z5756,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2810 u39 39),(R Z6840 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4146 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1401,Z5229,Z1401,Z1401⟩,⟨(R u45 Z2312 45),Z6020,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3012,Z7054,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z760 80),Z4407,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,Z7347,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R (R Z7661 u24 24) u104 104),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),Z4718,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),Z5638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6729,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3855,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1317,(R Z4903 u72 72),Z1317,Z1317⟩,⟨(R u106 Z2178 106),Z5803,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2835,Z6876,Z2835,Z2835⟩⟩,⟨⟨(R Z559 u76 76),Z4214,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1419 12),Z5283,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3050 u124 124),(R Z7112 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4466,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5460 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R Z6472 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3726,(R (R Z7686 u24 24) u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1139,(R (R Z4786 u72 72) u84 84),Z1139,Z1139⟩,⟨Z1948,(R (R Z5669 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2752,Z6772,Z2752,Z2752⟩⟩,⟨⟨Z343,Z3885,Z343,Z343⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨(R Z2214 u35 35),(R (R Z5861 u60 60) u124 124),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2879,Z6949,Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4277 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5346 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R Z6232 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z7207 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z936,(R Z4531 u96 96),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z7523 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7559,(R u1 Z18 1)⟩,⟨Z998,Z4597,Z998,Z998⟩,⟨(R u99 Z1799 99),Z5554,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6624 u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3794,(R Z7742 u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1182,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1182,Z1182⟩,⟨Z2045,(R Z5738 u96 96),Z2045,Z2045⟩,⟨Z2781,(R (R Z6821 u24 24) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R Z4027 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5182,Z1382,Z1382⟩,⟨(R u106 Z2279 106),(R Z5984 u24 24),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7009 u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4358 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6384,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3298,Z7313,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7633 u24 24),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u35 35),(R (R Z5595 u60 60) u124 124),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨Z265,Z3828,(R (R Z7811 u64 64) u104 104),Z265⟩,⟨Z1254,(R Z4864 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),(R Z6847 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4167,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1406,Z5252,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),Z7084,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4418,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2500 49),(R Z6448 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3331,(R Z7370 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R (R Z7666 u24 24) u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1122,(R (R Z4726 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨Z2731,Z6746,Z2731,Z2731⟩⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,⟨Z1327,(R Z5078 u84 84),Z1327,Z1327⟩,⟨(R u106 Z2183 106),Z5807,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2846,(R Z6889 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R Z563 u76 76),Z4234,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2338 45),Z6148,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,Z4490,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5467,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R Z6482 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z7504 u24 24) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,Z7691,(R u65 Z128 65)⟩,⟨Z1144,(R (R Z4790 u72 72) u84 84),Z1144,Z1144⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨Z2762,Z6795,Z2762,Z2762⟩⟩,⟨⟨(R Z347 u72 72),Z3939,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,(R (R Z5135 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u99 Z2224 99),(R (R Z5867 u60 60) u124 124),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z2889 u104 104),Z6954,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z7227 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z958,(R Z4539 u96 96),Z958,Z958⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z6532 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7527,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7572 u24 24),(R u65 Z22 65)⟩,⟨Z1005,Z4607,Z1005,Z1005⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5572,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6636,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,Z7749,(R u65 Z226 65)⟩,⟨Z1193,(R Z4834 u72 72),Z1193,Z1193⟩,⟨Z2049,(R Z5742 u96 96),Z2049,Z2049⟩,⟨Z2785,(R (R Z6828 u24 24) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,(R (R Z5191 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2299 45),(R Z5998 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2982 106),Z7016,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z724,Z4367,Z724,Z724⟩,⟨(R u29 Z1503 29),(R Z5408 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2471 80),(R Z6400 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7321,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7638 u24 24),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z4697 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u99 Z1852 99),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6696,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z282,Z3843,Z7833,Z282⟩,⟨(R u93 Z1287 93),(R Z4874 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2165 106),(R (R Z5780 u60 60) u124 124),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2823 103),(R Z6859 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z531,(R (R Z4179 u60 60) u124 124),Z531,Z531⟩,⟨Z1410,(R Z5264 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6059,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z7089,Z3042,Z3042⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4426 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6452 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7387 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R (R Z7672 u24 24) u64 64),(R u1 Z90 1)⟩,⟨Z1128,(R Z4754 u72 72),Z1128,Z1128⟩,⟨Z1935,(R (R Z5651 u60 60) u124 124),Z1935,Z1935⟩,⟨Z2742,Z6753,Z2742,Z2742⟩⟩,⟨⟨(R Z322 u39 39),Z3875,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1336,Z5093,Z1336,Z1336⟩,⟨(R u106 Z2187 106),Z5812,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6903,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4246,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5311 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z6180,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7165,Z3158,Z3158⟩⟩,⟨⟨Z927,(R (R Z4503 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5478 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R (R Z6489 u24 24) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3399,(R Z7509 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3759,(R Z7706 u104 104),(R u12 Z146 12)⟩,⟨Z1148,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),Z1148,Z1148⟩,⟨Z1975,(R (R Z5699 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2769,Z6801,Z2769,Z2769⟩⟩,⟨⟨Z366,(R (R Z3986 u72 72) u84 84),Z366,Z366⟩,⟨Z1357,(R Z5147 u96 96),Z1357,Z1357⟩,⟨Z2231,(R (R Z5872 u60 60) u124 124),Z2231,Z2231⟩,⟨(R u49 Z2902 49),Z6966,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4318,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5369 u84 84) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6350,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),Z7241,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z979,(R Z4546 u96 96),Z979,Z979⟩,⟨Z1750,(R (R Z5529 u60 60) u124 124),Z1750,Z1750⟩,⟨Z2575,Z6552,Z2575,Z2575⟩,⟨Z3488,(R Z7541 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨Z1042,Z4615,Z1042,Z1042⟩,⟨Z1831,(R (R Z5578 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2647,(R Z6652 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z244,Z3818,(R Z7797 u104 104),Z244⟩,⟨Z1198,(R Z4840 u72 72),Z1198,Z1198⟩,⟨(R Z2053 u39 39),(R (R (R Z5747 u60 60) u96 96) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2796,Z6833,Z2796,Z2796⟩⟩,⟨⟨(R u106 Z492 106),(R Z4047 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,(R Z5211 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z6006,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2992 106),Z7029,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z755 80),Z4382,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),Z6412,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3317,(R Z7341 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7645 u24 24),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z4710 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1859,Z5619,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z6719 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z3850,Z7846,Z292⟩,⟨Z1304,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1304,Z1304⟩,⟨(R u106 Z2174 106),(R (R Z5786 u60 60) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2830 103),Z6864,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨Z1414,(R (R Z5274 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u124 124),(R Z7106 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4447,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R (R Z6464 u24 24) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,Z7491,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7678 u24 24),(R u1 Z102 1)⟩,⟨Z1134,(R Z4772 u72 72),Z1134,Z1134⟩,⟨Z1943,(R Z5659 u96 96),Z1943,Z1943⟩,⟨Z2748,Z6765,Z2748,Z2748⟩⟩,⟨⟨(R Z326 u39 39),Z3880,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1343,(R Z5104 u96 96),Z1343,Z1343⟩,⟨Z2199,(R (R Z5854 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2871,Z6925,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z579 12),(R Z4258 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1469 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6204 u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3183,Z7181,Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),(R Z4515 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5498,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6504 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,(R Z7514 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R Z7717 u64 64),(R u12 Z159 12)⟩,⟨(R Z1169 u24 24),(R (R Z4802 u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5706 u60 60) u124 124),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2773,(R Z6810 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4002 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1362,Z5156,Z1362,Z1362⟩,⟨Z2247,Z5956,Z2247,Z2247⟩,⟨(R u113 Z2928 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R Z4327 u96 96),Z671,Z671⟩,⟨(R u93 Z1491 93),(R Z5377 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6360,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3246,(R Z7267 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z984 u84 84),Z4553,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1754,(R Z5536 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2586 49),(R Z6568 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,(R (R Z7545 u64 64) u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7551 u64 64),(R u1 Z8 1)⟩,⟨Z992,(R (R Z4579 u60 60) u124 124),Z992,Z992⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5545,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6612 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3771,(R Z7731 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1179,(R Z4812 u72 72),Z1179,Z1179⟩,⟨Z2042,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2042,Z2042⟩,⟨Z2778,(R Z6817 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4014 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1378,Z5178,Z1378,Z1378⟩,⟨(R u106 Z2269 106),Z5978,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2946,Z6988,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),Z4350,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R Z5384 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),Z6376,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,Z7309,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,Z7619,(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4678,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,(R Z5587 u96 96),Z1836,Z1836⟩,⟨(R Z2653 u60 60),(R Z6672 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z261,Z3825,(R Z7808 u104 104),Z261⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4857 u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5757,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2813 u39 39),Z6841,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4147 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,(R (R Z5232 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,(R Z7067 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z776,(R (R Z4410 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1532 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6432,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,Z7351,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R (R Z7662 u24 24) u104 104),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),Z4719,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5640 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z6730 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3856,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1321,Z5067,Z1321,Z1321⟩,⟨(R u106 Z2179 106),(R (R Z5804 u60 60) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2840,(R Z6877 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z560 u76 76),Z4218,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1421 12),Z5299,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R (R Z7117 u24 24) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4470 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6474 u24 24),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3385,(R Z7500 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R (R Z7687 u24 24) u64 64),(R u65 Z125 65)⟩,⟨Z1140,(R (R Z4787 u72 72) u84 84),Z1140,Z1140⟩,⟨Z1950,Z5671,Z1950,Z1950⟩,⟨Z2753,(R Z6778 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z344 103),Z3886,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z5121,Z1348,Z1348⟩,⟨(R u99 Z2217 99),(R (R Z5863 u60 60) u124 124),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2881,(R Z6951 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4278 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R Z6246 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,Z7209,Z3206,Z3206⟩⟩,⟨⟨Z941,(R Z4534 u96 96),Z941,Z941⟩,⟨Z1712,(R (R Z5503 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7524,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z7560 u64 64),(R u65 Z19 65)⟩,⟨Z999,Z4599,Z999,Z999⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5556 u60 60) u124 124),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2614 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3795,(R Z7743 u104 104),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1183,(R Z4825 u72 72),Z1183,Z1183⟩,⟨Z2046,(R Z5739 u96 96),Z2046,Z2046⟩,⟨Z2782,(R Z6822 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5186,Z1383,Z1383⟩,⟨(R (R Z2293 u76 76) u124 124),Z5986,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z7011 u104 104),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4359 u60 60) u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1500,(R Z5388 u84 84),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),Z6388,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3304,Z7314,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7635 u24 24) u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4686,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1846 99),Z5596,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2675 u124 124),Z6684,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z267,Z3829,Z7818,Z267⟩,⟨(R u29 Z1255 29),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R Z6856 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z518 12),Z4174,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1407,(R (R Z5255 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R Z6054 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3023 u60 60),Z7085,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4419,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1536 93),Z5437,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2502 49),(R Z6449 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3333,(R Z7372 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7667 u24 24),Z87⟩,⟨Z1124,(R (R Z4727 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1925,(R (R Z5647 u60 60) u124 124),Z1925,Z1925⟩,⟨Z2734,(R Z6747 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z303,Z3868,Z303,Z303⟩,⟨Z1329,(R Z5079 u84 84),Z1329,Z1329⟩,⟨(R u106 Z2184 106),(R (R Z5808 u60 60) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩⟩,⟨⟨Z564,Z4238,Z564,Z564⟩,⟨(R u12 Z1430 12),(R (R Z5307 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2339 45),Z6152,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7147 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,Z4494,Z907,Z907⟩,⟨(R u93 Z1594 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R Z6484 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3394,(R Z7505 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3741,Z7692,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1145,(R (R Z4793 u72 72) u84 84),Z1145,Z1145⟩,⟨(R Z1971 u104 104),(R (R Z5677 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2763,(R Z6798 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z354,(R (R Z3963 u60 60) u124 124),Z354,Z354⟩,⟨Z1354,(R Z5139 u96 96),Z1354,Z1354⟩,⟨Z2225,(R (R Z5869 u60 60) u124 124),Z2225,Z2225⟩,⟨(R Z2890 u104 104),Z6955,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5361 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z7231 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z959,(R (R (R Z4541 u60 60) u96 96) u124 124),Z959,Z959⟩,⟨(R Z1736 u42 42),(R (R Z5518 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),(R Z6540 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z7529,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R (R Z7577 u24 24) u64 64),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4610 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨Z2628,Z6640,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R Z7753 u64 64),(R u65 Z227 65)⟩,⟨Z1195,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1195,Z1195⟩,⟨Z2050,(R Z5743 u96 96),Z2050,Z2050⟩,⟨Z2786,Z6829,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z471 12),(R Z4042 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1391,Z5192,Z1391,Z1391⟩,⟨(R u45 Z2300 45),(R Z6000 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2989 106),Z7017,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z745 u16 16),Z4374,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,(R Z6402 u24 24),Z2473,Z2473⟩,⟨(R Z3314 u96 96),(R Z7332 u24 24),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7639 u24 24),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4698 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u99 Z1853 99),(R Z5606 u96 96),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6700 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z283,Z3845,Z7834,Z283⟩,⟨(R u93 Z1292 93),(R Z4875 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2166 106),Z5782,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2827 103),(R Z6861 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z550,Z4186,Z550,Z550⟩,⟨Z1411,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6060,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z7090,Z3043,Z3043⟩⟩,⟨⟨Z830,(R Z4427 u96 96),Z830,Z830⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6454 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7673 u24 24),(R u1 Z91 1)⟩,⟨Z1131,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1131,Z1131⟩,⟨Z1936,(R Z5653 u96 96),Z1936,Z1936⟩,⟨Z2743,(R Z6756 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,Z5096,Z1337,Z1337⟩,⟨(R u106 Z2188 106),(R (R Z5814 u60 60) u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6916 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4250,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z5317 u84 84),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2359 109),Z6184,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),(R Z7176 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z928,Z4506,Z928,Z928⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3405,(R Z7510 u24 24),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3760,(R Z7707 u104 104),(R u12 Z149 12)⟩,⟨Z1160,(R (R Z4797 u72 72) u84 84),Z1160,Z1160⟩,⟨(R Z1976 u104 104),Z5701,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,(R Z6805 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3990 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,Z5148,Z1358,Z1358⟩,⟨(R u99 Z2235 99),Z5874,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u49 Z2908 49),(R Z6971 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4319,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6352,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z980,(R Z4547 u96 96),Z980,Z980⟩,⟨Z1751,Z5530,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7542 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R Z7607 u104 104),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4618,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z5581 u60 60) u124 124),Z1832,Z1832⟩,⟨(R Z2649 u60 60),Z6656,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z247,Z3820,(R Z7798 u104 104),Z247⟩,⟨Z1199,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1199,Z1199⟩,⟨(R Z2055 u39 39),(R (R (R Z5750 u60 60) u96 96) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2802,Z6834,Z2802,Z2802⟩⟩,⟨⟨(R u106 Z495 106),(R Z4126 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R u45 Z2304 45),Z6008,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2994 u124 124),(R Z7030 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4386,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6420 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R (R Z7342 u24 24) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7646 u24 24),(R u65 Z64 65)⟩,⟨Z1113,(R (R Z4711 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨(R u49 Z2694 49),Z6720,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z293,Z3852,(R Z7848 u64 64),Z293⟩,⟨Z1307,(R Z4899 u72 72),Z1307,Z1307⟩,⟨(R u106 Z2175 106),(R (R Z5787 u60 60) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2831,(R Z6868 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z556,Z4206,Z556,Z556⟩,⟨Z1415,Z5279,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u124 124),(R Z7107 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4458 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5455 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z6466 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R Z7493 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7680 u24 24),(R u65 Z115 65)⟩,⟨Z1135,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1135,Z1135⟩,⟨Z1945,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1945,Z1945⟩,⟨Z2749,(R Z6767 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1344,Z5109,Z1344,Z1344⟩,⟨Z2205,(R (R Z5857 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2873,Z6946,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z580 12),(R Z4266 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1470 29),(R Z5335 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z6216,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R Z7187 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z932 u84 84),(R Z4518 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5499,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z6508,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z7515,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7722 u64 64),Z160⟩,⟨(R Z1172 u24 24),(R Z4804 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5711 u96 96),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2774,Z6811,Z2774,Z2774⟩⟩,⟨⟨Z406,(R Z4003 u72 72),Z406,Z406⟩,⟨Z1368,Z5159,Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z5960,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2933 113),Z6982,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4330,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5378 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6362,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3255,(R Z7277 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z985 u84 84),Z4567,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u106 Z1755 106),(R Z5537 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2588 49),(R Z6602 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7546,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32928 ok32928)
