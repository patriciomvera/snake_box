import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 19193389078) (lf 7379409277394614468624) (lf 19193389078) (lf 19193389078)) (node (lf 499757) (lf 882790748511567884) (lf 499757) (lf 499757)) (node (lf 141302345441489) (lf 101165136543766) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13745036271623) (lf 3342697) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919941079177) (lf 8264898033328603856920) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 972878684984377400) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 15973351534) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 107212584943640) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1360112928808026126) (lf 864777995511398430) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14966988999) (lf 7674593206973476683784) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 972874287541846052) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 98966046916740) (lf 864790095440904244) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 8264952088618760306734) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 1153012773467504652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 1098997068146311256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 774698305845559312) (lf 1400995) (lf 1400995)) (node (lf 21475369016) (lf 698140415546802196) (lf 21475369016) (lf 21475369016)) (node (lf 1876163) (lf 1107982275423682582) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 7379508360984463310872) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745221) (lf 1108016360619688046) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 118760409858116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 89620801486878) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7084333443002902364200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 8707691939896383438856) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259798) (lf 1153049058962374692) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 105558753935395) (lf 118208171548823) (lf 118208171548823)) (node (lf 7986274327) (lf 7896071253637961613364) (lf 7986274327) (lf 7986274327)) (node (lf 14564384969) (lf 90169483231246) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 1153051259327840312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 8264952072126085890064) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 1071941933532561430) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9003083047152732979222) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 783705503086960656) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 963853888913047576) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 7305586267904576503816) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 129756331606096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559497) (lf 92369916100648) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544936) (lf 1008898681950863400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309215443) (lf 1153035862943596552) (lf 16309215443) (lf 16309215443)) (node (lf 17248887001) (lf 1153022670817132582) (lf 17248887001) (lf 17248887001))) (node (node (lf 48932092846103) (lf 1008916280780783688) (lf 48932092846103) (lf 48932092846103)) (node (lf 11511056563710483300376) (lf 1008911876090331200) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827019) (lf 90169885884436) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 8707908145663846449220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 6346391613663047041048) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 2097307) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 107763280150566) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 734173610880778264) (lf 5167751181) (lf 5167751181)) (node (lf 103915728511141) (lf 7895981169550786134046) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443753096) (lf 135249057988616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 202317522337872) (lf 135255768875116) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 864785692092792876) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1153002877862707212) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864851644) (lf 1098979475960266808) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 119309428007049) (lf 1008923977362178134) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 698140414741495816) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 792724803814735892) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 1153055658985029712) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 8264852992934283558928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 1098963530625744908) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 118757322850326) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 40133852209157) (lf 3408241) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289447) (lf 774702703892070424) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 972885282054144068) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 107764488110136) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 1008889885857701912) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 7896107270340352737310) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988943) (lf 1153012773199069192) (lf 14966988943) (lf 14966988943)) (node (lf 16443662517) (lf 7969822192339821985828) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910035) (lf 107214463926324) (lf 1677910035) (lf 1677910035)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 7674728317161321299980) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 140753998577782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 6641611572038928285712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 96767426330644) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 7674728322658879438870) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 8264952076524132401176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852041) (lf 78074452492296) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 135253084520516) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 107212987596830) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 7379508369780556333096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 7674728314962298044424) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001705) (lf 972874287676063782) (lf 17249001705) (lf 17249001705))) (node (node (lf 711652314142883974) (lf 963875884313002048) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396180759026647062) (lf 8265042163909842763828) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123709622395033) (lf 107761669537806) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 7896071233846752313360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 11141341222) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 107763145932836) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 6420223629252828135454) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 90169080578056) (lf 128107668906181) (lf 128107668906181)) (node (lf 909359) (lf 17181573200) (lf 909359) (lf 909359))) (node (node (lf 936845489248256140) (lf 783720904101576748) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864788446778294416) (lf 7379481350381815316524) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327672078421) (lf 9076770936559321677832) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153056760913527000) (lf 7969930279830390702118) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48932092846089) (lf 117658683621452) (lf 48932092846089) (lf 48932092846089)) (node (lf 101716973658265) (lf 109956800544840) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 107762072190996) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 7379409281792660979736) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687899719) (lf 891802896575283236) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 127554489745446) (lf 7986815079) (lf 7986815079))) (node (node (lf 774698310208405636) (lf 878297595049787416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812916909) (lf 7379481342685233922078) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 6789140484234552836104) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 17181818990) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704458261) (lf 864786796906020910) (lf 5704458261) (lf 5704458261)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419007622332438) (lf 101164465455116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25636552814) (lf 936856486444400708) (lf 25636552814) (lf 25636552814))) (node (node (lf 7969822186296669536392) (lf 6420151563962208682000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 828747552714588168) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1071953478270435348) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 9003074085033454960744) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 756683907336044560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 134150485868566) (lf 942181) (lf 942181))) (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 6641611576436974796824) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874311) (lf 972886381565771846) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 127555697705016) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 783715955963707422) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 1008893184392658974) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 972874285662797832) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 7969876235535350530084) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563219) (lf 1008905283517022260) (lf 2080563219) (lf 2080563219)) (node (lf 3825623079) (lf 963865983540887598) (lf 3825623079) (lf 3825623079)) (node (lf 48934106505241) (lf 1153035863212032012) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 783705505637187600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1044920335634071572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 1153029266813255702) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154485291) (lf 7896071238244798824472) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 7231790284410349322248) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 127556637229126) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 774711505823563816) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783081) (lf 8265006128515753967656) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436416017) (lf 1153029265873731592) (lf 5436416017) (lf 5436416017)) (node (lf 16577798329) (lf 140749300875302) (lf 16577798329) (lf 16577798329))) (node (node (lf 963857191877664902) (lf 1008911880586788928) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825639449) (lf 1008905279020630068) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 127552879132686) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 8265042144118633463824) (lf 6912598055) (lf 6912598055)) (node (lf 55530505150469) (lf 13288824902) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 900827137522073616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 756691604454309918) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 107761266884616) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976937) (lf 135254426697816) (lf 7449976937) (lf 7449976937))) (node (node (lf 3422724115) (lf 864785697394393132) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 8264925065921484406828) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 9003074032256896827400) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760108089528) (lf 1153040263003439142) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 84122774184073) (lf 117653516222499) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 8265105225299742343240) (lf 12953526441) (lf 12953526441)) (node (lf 6510321741) (lf 127553281785876) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 1153040265150922822) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 8264852997332330070040) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 828753601303609382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 17181229094) (lf 7449927751) (lf 7449927751))) (node (node (lf 94567463469188) (lf 864774695835664408) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709976289488486564) (lf 8264925058224903012382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 8560027915313891016712) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 792724804888477732) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 95668450983982) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 963864884029325356) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 127552744914956) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552814) (lf 1044943977013116998) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269907) (lf 684626313297985552) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1044920334828765192) (lf 1466523) (lf 1466523)) (node (lf 193520556802128) (lf 8560181044298291658772) (lf 193520556802128) (lf 193520556802128)) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 972862741193359374) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 828759098526203926) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 783709903683698712) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 1071975468972752984) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 135252279214136) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480967) (lf 864777994370547742) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 7379472340983537303592) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 7305739390291907379208) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986798679) (lf 8560262117887677497380) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838725143) (lf 900825483422752832) (lf 5838725143) (lf 5838725143)) (node (lf 7986421783) (lf 8265105211006091182126) (lf 7986421783) (lf 7986421783)) (node (lf 53332287234073) (lf 8707908114877520871436) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 8560226100085774745656) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 7379508356586416799760) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 738675561106538518) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8707836062781040951318) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 734170311808974864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 8265042148516679974936) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 8707529810309797806088) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 135253218738246) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844559503) (lf 864783498371137576) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 8265042157312772997160) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206673) (lf 9002902895471056437256) (lf 15101206673) (lf 15101206673)) (node (lf 17248985273) (lf 8560118003799113007142) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301653) (lf 109962102210632) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 7896107289032050409536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 8707836058382994440206) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 8560262135479863541828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583082487970) (lf 963849490866536464) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 97926681115943859833552900) (lf 15838961772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 135250937036836) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 963859940119330832) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532865973856010252) (lf 7084324430306089467934) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7969930299079227113608) (lf 127552476479496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657385143260479568) (lf 134155988795496) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161191059) (lf 94568939421740) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 810742496564248620) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 6051198665889813790732) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248919773) (lf 882806693846089784) (lf 17248919773) (lf 17248919773))) (node (node (lf 119307280507017) (lf 123156241842260) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 1008923970718318676) (lf 499763) (lf 499763)) (node (lf 761933) (lf 135249863294996) (lf 761933) (lf 761933)) (node (lf 3178789) (lf 9076770976141740277840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 7379454317788934766616) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512007) (lf 1044926383417786406) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 13960085584) (lf 6912794663) (lf 6912794663))) (node (node (lf 17043571204103) (lf 900827138058944536) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488437388) (lf 810734799982854174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 792724803009429512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 963877534318641198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 7379508373079091216430) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 135249326424076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 1071971072335528016) (lf 17248821441) (lf 17248821441))) (node (node (lf 156136825651220) (lf 6346391609265000529936) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575917) (lf 10403020812) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 8707908119275567382548) (lf 141302345490641) (lf 141302345490641)) (lf 3408175))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 19193389070) (lf 711647911062257680) (lf 19193389070) (lf 19193389070)) (node (lf 12953559221) (lf 972862741059141644) (lf 12953559221) (lf 12953559221)) (node (lf 9445746397716005191888) (lf 107762206408726) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 22541129293831) (lf 3244397) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104447402149) (lf 6420241640352802766872) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 1044936279022436408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 16376004724) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 963853888912908312) (lf 87420906365067) (lf 87420906365067)) (node (lf 1360147563759878182) (lf 7896071241543333707806) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 16040730823) (lf 7969741112153366380552) (lf 16040730823) (lf 16040730823)) (node (lf 13724904574675183108148) (lf 1044931881579905060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 98966248267908) (lf 900818892459933748) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702322458773) (lf 864786791067549742) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 972874285931233292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 140751985311832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 774698306382430224) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 10403086356) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 140749300744214) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 810731500911099928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 127556503011396) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 107212987531294) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 7379481348182792060968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448841) (lf 9002839845076273135624) (lf 5436448841) (lf 5436448841)) (node (lf 17249001717) (lf 828759099599945766) (lf 17249001717) (lf 17249001717))) (node (node (lf 118207768879239) (lf 105564055699520) (lf 118207768879239) (lf 118207768879239)) (node (lf 1396146674166186006) (lf 8265006135112823734324) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 119311441666201) (lf 91268994875406) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244301) (lf 1153052358839484472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 7379562399781945344016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1098963531296833558) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 91270471270436) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 783715955024183312) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 1008889885857841176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 7674521149379438624776) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 92369916166184) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 797232803100295312) (lf 8265105207707556298792) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 8560262102494514708488) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 7674728331454972461094) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 10939433036) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703145) (lf 963875879145603136) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 91269397528596) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 1153051260133146692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 6420178589958019465240) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 747687708499165220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 108862791794726) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 756694357796782104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8264916051025648255006) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 17180983304) (lf 1663051) (lf 1663051)) (node (lf 202317388120144) (lf 17181802604) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3556941843) (lf 810743601377476654) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864357) (lf 7896071249239915102252) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788998) (lf 90169349013516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753864720572) (lf 1107986675215024184) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 828746454143238280) (lf 5829855753602429288464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 828759098391986196) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 8707908156658962727000) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 6420223621556246741008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548469) (lf 1107970729880502284) (lf 1548469) (lf 1548469)) (node (lf 1153045214564909264) (lf 127553416003606) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 774702704428941336) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1044942876092203076) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 108863999754296) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 8265042151815214858270) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730767) (lf 828759097586679816) (lf 16040730767) (lf 16040730767)) (node (lf 2007269) (lf 8560118002699601379364) (lf 2007269) (lf 2007269))) (node (node (lf 2080579607) (lf 98966985932852) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 900815588086579246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 7969876222341210996748) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 7084333429808762830864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 828747553519894548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 8560172038198548529174) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 7379562404179991855128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 81372987424776) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 17181474884) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250851340) (lf 963877533244899358) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524526761) (lf 810740297540993064) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436448785) (lf 7969876220142187741192) (lf 5436448785) (lf 5436448785)) (node (lf 17249001689) (lf 1044931881714122790) (lf 17249001689) (lf 17249001689))) (node (node (lf 7895918115861830975622) (lf 963875879145463872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 98961684267060) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 108861181181966) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 8560181070686570725444) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8265006115321614434320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1441947) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 108862657576996) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 864770297789153296) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 6641584558137745408030) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 91268592222216) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 127557845188696) (lf 16040943791) (lf 16040943791))) (node (node (lf 936845489248256136) (lf 878297596391964716) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 783720898263105580) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1153040260990173192) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153056760913526968) (lf 1153035864956862502) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330428896601853558792) (lf 117660831105100) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 963880277192048712) (lf 12416622761) (lf 12416622761)) (node (lf 999920077649821850) (lf 108861583835156) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522845) (lf 1153035867104346182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 711652309108768792) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504451858498) (lf 972867689868099620) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 130853024677926) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174300680324) (lf 810737553325326360) (lf 79174300680324) (lf 79174300680324)) (node (lf 130304007577741) (lf 783713201681711134) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 7231862342004387381256) (lf 1663115) (lf 1663115)) (node (lf 13651122103080490516530) (lf 135256305746036) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 46732801155093) (lf 900815587817930787) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 94563637755948) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 108861046964236) (lf 119311441748167) (lf 119311441748167)) (node (lf 25636552814) (lf 1044942877501489220) (lf 25636552814) (lf 25636552814))) (node (node (lf 972878684850667656) (lf 6641512492847125954576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 882790748243132424) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 140749300727828) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 1153055660864077932) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 756683907872915472) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 96767426281486) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 135249997512726) (lf 827427) (lf 827427))) (node (node (lf 79790579942186610048679940) (lf 3195253) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 7084333434206809341976) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 1044943975603830854) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 129754720993336) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480971) (lf 878297595452440606) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 963857187447930910) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 1044931879700856840) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023543) (lf 8707745998485074772004) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 1008905279020490804) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825623063) (lf 1008901980485681198) (lf 3825623063) (lf 3825623063)) (node (lf 53332287332425) (lf 8707836057283482812428) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 1153029269094957112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 7895990169053459496976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231119024) (lf 1098963531162615828) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 7969930271034297679894) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 98966985793588) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251147) (lf 8265006119719660945432) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 7305577260705321746440) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 129755660517446) (lf 7315742797) (lf 7315742797))) (node (node (lf 97316511015053) (lf 783718705078321192) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524493969) (lf 900812289551695912) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223377) (lf 7674737322161552801800) (lf 6510223377) (lf 6510223377)) (node (lf 16577667257) (lf 7231952430489609371686) (lf 16577667257) (lf 16577667257))) (node (node (lf 963857191810515078) (lf 1008911876090257472) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 8265105214304626065460) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 130851414065166) (lf 680011) (lf 680011)) (node (lf 3522833) (lf 8707800059272789360708) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 79170474967056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 13959913552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 107212048007184) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059428) (lf 8264898036627138740254) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 108860778528776) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 17181638744) (lf 7449976913) (lf 7449976913))) (node (node (lf 10109185075051545919507) (lf 864785690951942188) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1089970077883973778) (lf 7084360466799689891884) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762089264516544363790356) (lf 1153055654153191432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153055660596461752) (lf 1153049059096592422) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 101715094462613) (lf 117658683621460) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 117653516222540) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 129752305074196) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 1153055658313941062) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 6420223625954293252120) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 882796796832153638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 12349472824) (lf 7449927719) (lf 7449927719))) (node (node (lf 94567664820356) (lf 878307490654584856) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707655931444491223180) (lf 7084360459103108497438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 8707601867903835865096) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 6789149506826970382372) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 107214061273134) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 1008900880974118956) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105569) (lf 972891880533196880) (lf 2105569) (lf 2105569))) (node (node (lf 1269899) (lf 684626313834856464) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 1098963530357309448) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193520556769360) (lf 8560226080294565445652) (lf 193520556769360) (lf 193520556769360)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 1044920335231418382) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 882802294054748182) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 7895990173451506008088) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852101) (lf 1098997066737025112) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 17181376568) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 11745222791) (lf 11745222791)) (node (lf 105015105872015) (lf 774711500521963560) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065127054) (lf 7674674271766769500168) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 974935) (lf 8707836070477622345764) (lf 974935) (lf 974935))) (node (node (lf 87421443301523) (lf 900827140743299136) (lf 87421443301523) (lf 87421443301523)) (node (lf 3422871575) (lf 7379562419573154644020) (lf 3422871575) (lf 3422871575)) (node (lf 12691760790363645214744) (lf 1153051256375050252) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 8707800052675719594040) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 810727102864588816) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 882790749182656534) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1153040261929697302) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 734173610343907344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 83568521478168) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 9002677715489687502856) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 17181491270) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316510998665) (lf 900812295390167080) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 92364614500392) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329702032) (lf 9076689871766028861448) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443580633) (lf 8707691956389057855526) (lf 16443580633) (lf 16443580633))) (node (node (lf 48929945346069) (lf 109956800512067) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 8707908115977032499214) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 8707836088069808390212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 1008885487811330064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 15973179502) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 17181212708) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020005381) (lf 1008895936393117712) (lf 3020005381) (lf 3020005381)) (node (lf 97318390292645) (lf 7379472335485979164702) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 129751499767816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317522370664) (lf 135255500439656) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 12013723795) (lf 963864884028997667) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 792714907673067532) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248919741) (lf 891813893100847160) (lf 17248919741) (lf 17248919741))) (node (node (lf 119309428007063) (lf 123151745450051) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 698134917183275016) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 17181081620) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 1153040265822011472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 756688305382555672) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127008023060679) (lf 108863463579718) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 14496956504) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 107212584878104) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 6789149491433807593480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675403390463279188) (lf 9002758795676143108132) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 83572884127876) (lf 1008901980485435427) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916265447573) (lf 810743595539005486) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 17181016076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 140751448440912) (lf 3162371) (lf 3162371))) (node (node (lf 156136825651212) (lf 6420178585559972954128) (lf 156136825651212) (lf 156136825651212)) (node (lf 532541) (lf 738675560435449868) (lf 532541) (lf 532541)) (node (lf 123709890961617) (lf 1153055654958497812) (lf 123709890961617) (lf 123709890961617)) (lf 3457327))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 157232243326990) (lf 711647911599128592) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 108861718052886) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 40133315338247) (lf 3285391) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716705222823) (lf 6641602569237720039448) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 1071957876786708536) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 16510222454) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 963877532842246168) (lf 9731956875) (lf 9731956875)) (node (lf 1360147563759878158) (lf 8265006123018195828766) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14027382927) (lf 8560036922513145774088) (lf 14027382927) (lf 14027382927)) (node (lf 1675403389523623988) (lf 140749300858916) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1237015) (lf 98966985867316) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 864786791604420654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 140749300662284) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 140753327489132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7895981161854204739600) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 738675560972320788) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 7305739397988488773654) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 810731501447970840) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 76974940848136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 129755526299716) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 89620801552414) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 783718699776720936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 1153022668803866632) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896681) (lf 882802295128490022) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532435) (lf 105558753960000) (lf 118208171532435) (lf 118208171532435)) (node (lf 1396180759429398566) (lf 900818886621462580) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 14564384921) (lf 11812323342) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 1153055657374416952) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 864770298393133072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 1107970730551590934) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 11812503588) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 878297594512916496) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 8265105198911463276568) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8559964864919107715080) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 134154378182736) (lf 909419) (lf 909419))) (node (node (lf 936828446616682632) (lf 1008898686447255592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 6641611587432091074604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1089988771729391762) (lf 8707836055084459556872) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248755897) (lf 1153029267886997542) (lf 17248755897) (lf 17248755897))) (node (node (lf 48929945329673) (lf 5637767235) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 1008911876090396736) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 11812372500) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 1153055658179723332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 6641539518842936737816) (lf 22542605918217) (lf 22542605918217)) (node (lf 125357547602052) (lf 828752501791981604) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 114360350015526) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 774708756306296856) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 6641611579735509680158) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 6125057697579801018376) (lf 5167996939) (lf 5167996939)) (node (lf 1990771) (lf 134156391448686) (lf 1990771) (lf 1990771))) (node (node (lf 5704425491) (lf 878300895061114926) (lf 5704425491) (lf 5704425491)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 91268860657676) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140753327849660) (lf 140749837828152) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 972861642219094152) (lf 6198790635077291409424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 738675560167014408) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 936845489449074708) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 9003074076237361938520) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 6641584550441164013584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548461) (lf 698139315632504846) (lf 1548461) (lf 1548461)) (node (lf 1153045214430691536) (lf 129752439291926) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 7895981166252251250712) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1098986071620747332) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 114361557975096) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 756694358199435294) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221931) (lf 86867056361502) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624729743) (lf 882802293115224072) (lf 13624729743) (lf 13624729743)) (node (lf 2007221) (lf 9002839860469435924516) (lf 2007221) (lf 2007221))) (node (node (lf 47830836387863) (lf 963869287243235380) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 900815588623450158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 8707745985290935238668) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 7969876246530466807864) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7379481334988652527632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 882790749048438804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 8707745990788493377558) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 864774696439644184) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745161) (lf 6051198663690790535176) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 114362497499206) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851336) (lf 1008895937332641822) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751783085) (lf 8264952085320225423400) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 8560172030501967134728) (lf 6510223433) (lf 6510223433)) (node (lf 17249001657) (lf 1098975077242667046) (lf 17249001657) (lf 17249001657))) (node (node (lf 963857191877664914) (lf 963877535526600768) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362543157) (lf 963869282075770932) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 114358739402766) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 1153030369411907652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 900799095412162576) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 12349300792) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 114360215797796) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 7379454321087469649950) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 11812274184) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 129756868477016) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845489248239752) (lf 810742501865848876) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 434227) (lf 783720898799976492) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 8707908112678497615880) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 8560262118987189125158) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10330573028832560988180) (lf 123156241842252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 1008916274136842312) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 114359142055956) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8560262136579375169606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 711652309645639704) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027664485213765386246) (lf 1044925283906158628) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 134151559610406) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 864774695634100248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 783713202218582046) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 17181868148) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 900827139535339566) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593337364) (lf 963864884029259820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 114358605185036) (lf 119311441748119) (lf 119311441748119)) (node (lf 3129462) (lf 1062957276011003972) (lf 3129462) (lf 3129462))) (node (node (lf 972878684850651272) (lf 7084234350616960499728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 891797947497889800) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 7674674278363839266836) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375401)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 7895963147455695224848) (lf 303139) (lf 303139)) (node (lf 105565935485086) (lf 828747553117241358) (lf 105565935485086) (lf 105565935485086)) (node (lf 942183) (lf 17181098006) (lf 942183) (lf 942183))) (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 7379481339386699038744) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745223) (lf 1071965573368102982) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 130854232637496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222795) (lf 810737553727979550) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 1008893184392724510) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480043151502) (lf 140749300629512) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986896983) (lf 1153029267752779812) (lf 7986896983) (lf 7986896983))) (node (node (lf 2080563207) (lf 1008913530995081268) (lf 2080563207) (lf 2080563207)) (node (lf 3825524759) (lf 963865983540953134) (lf 3825524759) (lf 3825524759)) (node (lf 53332287332377) (lf 9002983962463372509196) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 1153030368606601272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 8264925050528321617936) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620096901296) (lf 1107970730417373204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 8560226081394077073430) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 10939367491) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7181017131) (lf 900803493458673688) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 7674512142180183867400) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564993069) (lf 130855172161606) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316511015049) (lf 878297596123529256) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 900812290088566824) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206729) (lf 7969885227341442498568) (lf 15101206729) (lf 15101206729)) (node (lf 17248985321) (lf 7674674288259443916838) (lf 17248985321) (lf 17248985321))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 900825483691229248) (lf 4362543129) (lf 4362543129)) (node (lf 190221686292554) (lf 135249460641806) (lf 190221686292554) (lf 190221686292554)) (node (lf 3358995) (lf 9076734940747651481668) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1105927) (lf 3211609) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 963849490866470928) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 14496784472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 130852890460196) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020038157) (lf 89619862028304) (lf 3020038157) (lf 3020038157)) (node (lf 11068532857727317475340) (lf 6420241643651337650206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 114358336749576) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944145) (lf 129757942218856) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 94568939356204) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 78074720927756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985325) (lf 1153055656166457382) (lf 17248985325) (lf 17248985325))) (node (node (lf 119307280507029) (lf 117653516222531) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416524441) (lf 123151745450060) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 130851816718356) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 8560262142076933308496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 6641584554839210524696) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 891803996086911014) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 13154779204) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 900809545872900120) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 7379508364282998194206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 9002749773083725561864) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 7231871364596804927524) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 95668451049518) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 130851279847436) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105537) (lf 1044949474571255888) (lf 2105537) (lf 2105537))) (node (node (lf 156134677839884) (lf 7895891089861657165840) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548349) (lf 1107970729612066824) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 1153035863748902932) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 1071941932995690510) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 936845489583292438) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716705222793) (lf 8264925054926368129048) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 1071984265065775208) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 108864805060676) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 11745353871) (lf 11745353871)) (node (lf 131404458745999) (lf 8264916056523206393896) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770662473870) (lf 7969822176946659196936) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880279) (lf 1153040262869221412) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 105564055633984) (lf 118207768879251) (lf 118207768879251)) (node (lf 7986372647) (lf 864790089602433076) (lf 7986372647) (lf 7986372647)) (node (lf 15101272279) (lf 81373390077966) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 1153035866164822072) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 810727103401459728) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 972862741730230294) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8707908120375079010326) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399558) (lf 878288798419763216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 963853888912982040) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 82472499068936) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726061) (lf 118761215164496) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 900812289283219496) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 1008898681950797864) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (node (lf 16443580601) (lf 8781478932684030279718) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 109964249694280) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 105558754033728) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 82473304375316) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 9002983993249698086980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 1035920284480454790) (lf 8265105194513416765456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125357748953282) (lf 16375832692) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443547845) (lf 11812519974) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489029) (lf 1008885487811190800) (lf 5167489029) (lf 5167489029)) (node (lf 97318390292621) (lf 774706002426953758) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 130851011411976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657385143260479568) (lf 17181769832) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161207443) (lf 1008900880973791267) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 7379562415175108132908) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 6789068428839538032652) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443613373) (lf 1044936280431722552) (lf 16443613373) (lf 16443613373))) (node (node (lf 101715094446217) (lf 123158389325908) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 792723704303091732) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 8707908152260916215888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 756688305919426584) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503909063) (lf 118759068229720) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 15570698344) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 89620398899224) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 7379562407478526738462) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415751) (lf 7231871349203642138632) (lf 14027415751) (lf 14027415751)) (node (lf 1675403390463279156) (lf 1153012775078117412) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 98966248267922) (lf 1008901984982138926) (lf 98966248267922) (lf 98966248267922)) (node (lf 101716973625493) (lf 810743596075876398) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 8707601870102859120652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1044953872617767000) (lf 3187075) (lf 3187075))) (node (node (lf 1279072875734794252) (lf 6641539514444890226704) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4094074925) (lf 96767426265100) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 91269531746326) (lf 141302345474265) (lf 141302345474265)) (lf 3506479))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 105014031999119) (lf 7895918111459421437968) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581245) (lf 1071941932861472780) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942040) (lf 114359276273686) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 40133852209159) (lf 3375473) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824393) (lf 7084324427007554584600) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 891820488761327684) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 2097328) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 1008895936929988632) (lf 87420906365063) (lf 87420906365063)) (node (lf 1360147563759845390) (lf 900806791993557022) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16040845521) (lf 9002758780282980319240) (lf 16040845521) (lf 16040845521)) (node (lf 2007283) (lf 7231952429390097743908) (lf 2007283) (lf 2007283))) (node (node (lf 17044108140563) (lf 98961147322420) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 7896071250339426730030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1153022669072302092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 140753864360052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 8264916043329066860560) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 747682760227078164) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 7674674279463350894614) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 7896017195049270280216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333810761) (lf 7969624018563054534664) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 134153572876356) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 86867056287774) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 8264925063722461151272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 7305793433487435923464) (lf 6510223437) (lf 6510223437)) (node (lf 16577896633) (lf 936845490657034278) (lf 16577896633) (lf 16577896633))) (node (node (lf 118208171532423) (lf 107215269298240) (lf 118208171532423) (lf 118208171532423)) (node (lf 1396180759429398550) (lf 900818887158333492) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 864770298930003984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 11007123492) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 101166076067876) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 810737552788455440) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 6346436652957855711262) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1153003977105915912) (lf 114912455598217) (lf 114912455598217)) (node (lf 909415) (lf 135253889826896) (lf 909415) (lf 909415))) (node (node (lf 7674638247921714299016) (lf 1008913530189774888) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446912512144) (lf 7084333445201925619756) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 64327135158341) (lf 9002983960264349253640) (lf 64327135158341) (lf 64327135158341)) (node (lf 15638143161) (lf 1153030367398641702) (lf 15638143161) (lf 15638143161))) (node (node (lf 48932092846101) (lf 13086916684) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 8265105220901695832128) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 101165002326036) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 7969930297422576746566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 7084261376612771282968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 882795697320525860) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 118758396592166) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 783715955561054232) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 7084333437505344225310) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328511995280900106) (lf 792723703497785352) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986913395) (lf 135255903092846) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556974613) (lf 864786790262095907) (lf 3556974613) (lf 3556974613)) (node (lf 64325524299813) (lf 900814488574951468) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713788950) (lf 11812306956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 134156258083004) (lf 891820490170613828) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 972878684850667668) (lf 6346364587667236257808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 747682759421771784) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 972874286468104212) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 1153051261475323992) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 999903581552459918) (lf 7379454313390888255504) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 10403037198) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 130851950936086) (lf 843877) (lf 843877))) (node (node (lf 40134926016521) (lf 3539315) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 8264916047727113371672) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 1107993270875504708) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 118759604551736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 774708756708950046) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 963857187447865374) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 891809492369981448) (lf 14966907023) (lf 14966907023)) (node (lf 16443547829) (lf 1153022670682914852) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 963869282075697204) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 95663149383726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 7969930265536739541004) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 783705505100316688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 972862741596012564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 8781532967083465801750) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 864774696976515096) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 6789068426640514777096) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 118760544075846) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1225023080250834952) (lf 1008893184392585246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524526737) (lf 7379562412976084877352) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 8707745983091911983112) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577798361) (lf 1107982276497424422) (lf 16577798361) (lf 16577798361))) (node (node (lf 963853893275631750) (lf 1008911876090232867) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639465) (lf 1008905279020564532) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 118756785979406) (lf 761939) (lf 761939)) (node (lf 3408145) (lf 7969930296323065118788) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 900799095949033488) (lf 3154452519) (lf 3154452519)) (node (lf 46734412128261) (lf 13154607172) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 118758262374436) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 900809545336029200) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 756691603917439006) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 101164197019656) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407344877742) (lf 134154915053656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 878300894926897196) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7895990184446622285868) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 1153049057083326472) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019664322756792) (lf 8707836071577133973542) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10330573028832560971784) (lf 123158389325900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288604825) (lf 1008916274136907848) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 118757188632596) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 8707836089169320017990) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 7895918115857467949080) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 1071946881670430756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 135251071254566) (lf 7986864231) (lf 7986864231))) (node (node (lf 94567664820362) (lf 864780748853870616) (lf 94567664820362) (lf 94567664820362)) (node (lf 6936768500368374268044) (lf 7895990176750040891422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 7969732104954111623176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 17181884534) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425477) (lf 95662612267043) (lf 5704425477) (lf 5704425477)) (node (lf 93091568025196665124454420) (lf 1008900880974053420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 118756651761676) (lf 122610110881991) (lf 122610110881991)) (node (lf 3129454) (lf 140750643134532) (lf 3129454) (lf 3129454))) (node (node (lf 1302683) (lf 7379382255796850196496) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 972862740790706184) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 7674737328758622568468) (lf 193520556802136) (lf 193520556802136)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 8264898028930557345808) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 882790748645785614) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 792724803948953622) (lf 942187) (lf 942187))) (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 783709903146827800) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 1044953871208480856) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 134152767569976) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 864780749256523806) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 8265105202209998159902) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074081079438) (lf 7231952413996934955016) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974963) (lf 1153030367264423972) (lf 974963) (lf 974963))) (node (node (lf 47830836371463) (lf 900825489529700416) (lf 47830836371463) (lf 47830836371463)) (node (lf 7986421799) (lf 1008901980485746734) (lf 7986421799) (lf 7986421799)) (node (lf 48933972287513) (lf 1153040261258608652) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 7969930289725995352120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 7084360451406527102992) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 10403102742) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1153035863883120662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 117660831105059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468875) (lf 900803493995544600) (lf 3154468875) (lf 3154468875)) (node (lf 119311039013063) (lf 8559955857719852957704) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693645) (lf 134153707094086) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697059465) (lf 810740302842593320) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 7896107275837910876200) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027399313) (lf 8560181037701221892104) (lf 14027399313) (lf 14027399313)) (node (lf 17248985305) (lf 7969822193439333613606) (lf 17248985305) (lf 17248985305))) (node (node (lf 13745439023113) (lf 109964249628744) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 900825484228100160) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 17181032462) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 1153035866970128452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 1006706695) (lf 1006706695)) (node (lf 783718705347707014) (lf 1008885487811264528) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115941660810297348) (lf 15570526312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 963849490866135056) (lf 5167521805) (lf 5167521805)) (node (lf 11068532865973856059404) (lf 6641602572536254922782) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 118756383326216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726417) (lf 130857453863016) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013707411) (lf 107213927055404) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 810742496027377708) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 81373255860236) (lf 1761367) (lf 1761367)) (node (lf 17248985309) (lf 1153056755678101542) (lf 17248985309) (lf 17248985309))) (node (node (lf 101715094462601) (lf 117660831105108) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845361676440) (lf 1008923970718318668) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761941) (lf 134150351650836) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 8707836094666878156880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 10920724715757726105608) (lf 7084306412609045069848) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503794375) (lf 972868789379727398) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 13288996934) (lf 7986798631) (lf 7986798631))) (node (node (lf 17043571204107) (lf 900803493190197272) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709974640019669132) (lf 810734799445983262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1153011673687425032) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1108019665060905138) (lf 7969741127546529169444) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516071190661) (lf 107214061338670) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 7084360467899201519662) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 134149814779916) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 1062963873080770640) (lf 17248821441) (lf 17248821441))) (node (node (lf 156136825323532) (lf 8264825971336519286800) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362575925) (lf 698139315498287116) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 8707836061681529323540) (lf 141302345490649) (lf 141302345490649)) (lf 3359023)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 21475369020) (lf 1098963530759962638) (lf 21475369020) (lf 21475369020)) (node (lf 1990885) (lf 972874286602321942) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521225897) (lf 7084360455804573614104) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 1108013062084804712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 114362363281476) (lf 15638012073) (lf 15638012073))) (node (node (lf 6420178585566483398790) (lf 900827138461597726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 6641611585233067819048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 8560117987306438590472) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8707908128071660404772) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301511) (lf 107215269232704) (lf 87421443301511) (lf 87421443301511)) (node (lf 7986372631) (lf 864790090139303988) (lf 7986372631) (lf 7986372631)) (node (lf 123709622509721) (lf 82472901722126) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 1153040264211398712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 7896017190651223769104) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1044920335768289302) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1153049058022850582) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 756694357259911184) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 1008889885857775640) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7231799291609604079624) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 127557308317776) (lf 15906676909) (lf 15906676909))) (node (node (lf 114910844559501) (lf 900827139132686376) (lf 114910844559501) (lf 114910844559501)) (node (lf 7084346957107568115856) (lf 963862685006069800) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 8560226073697495678984) (lf 5839167571) (lf 5839167571)) (node (lf 16443449529) (lf 9002839861568947552294) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945346057) (lf 963880284506996808) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953443865) (lf 963875879145537600) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 7674521155976508391444) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 1153040265016705092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 6198817661073102192664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 109964384813188) (lf 16510050422) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443547813) (lf 101166210285606) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674757) (lf 1008913528579162128) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304007577771) (lf 774706002963824670) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 134149546344456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 202317522370640) (lf 130857722298476) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 864785691555921964) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003799) (lf 8781316788803793485836) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753864851676) (lf 1071957878195994680) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 119307280490633) (lf 1008923975214694486) (lf 119307280490633) (lf 119307280490633)) (node (lf 172627352502314) (lf 698139315229851656) (lf 172627352502314) (lf 172627352502314)) (node (lf 1843423) (lf 8707601874500905631764) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 1153051260938453072) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 7895963151853741735960) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 882806692436803640) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 15839133804) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196806) (lf 83568521404440) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 864777994974527518) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415695) (lf 7305658325498614562824) (lf 14027415695) (lf 14027415695)) (node (lf 1675403390463148084) (lf 828759099465728036) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 810731505810817156) (lf 1008901980485607470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 7896017207143898185774) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 6789149493632830849036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1062968271127281752) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 7084261372214724771856) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 828747552983023628) (lf 499765) (lf 499765)) (node (lf 141302345474257) (lf 11812388886) (lf 141302345474257) (lf 141302345474257)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p30842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4282890c04f22410a36340828ca2431324231511f8f42206c41f90b8a23b10ec33a855908e1446e189880ca233078414e80bca22f21fc34a42dd85ce0b741f95115a07a20da889c2eb01d9444631d8694a21f1a54886d09910f5428621c86490a96115a2c0c443096a42822bfc57f0b7e1602885c54d08ad442632e90a2a027110480951078cea15842385105a1ca017443f910381321e7e431879ea203076403580baa1131a2403784829137085484447e78fce1ea644d87a8a1ff18cc31390fd8ae2120a87dc00f001606a287cc00b035543de10b826904a642ac04c438f8a7218121c5c38f07c60e2a87ac5e308ea15e281dc07b207543ce0d085e50af943c62ef8608a1df00fc05a801501d943b60d88dc7038a3a3a0d8c1c30392373a0d6c1b1002e06b2875d0eb21da39441378e90a1db09cc13a8e46a1d733646678271199143a66558cdf06d23322873c21d0092090a3fac88d0fe9033e28d8513019e047a872c66b0d29438e330824aa1c31a9c36750df8226009a12fc41304bd437630d861d0d9d402e8058304a1ab206c44047f3a1aa1fca3bec77d10f508b610a8035059e08b286dc15502fd4366064811ea1af032407650d5914622a2869c21f0d16097a27dc40f09f543462db85bb0a25183619b83d1017d08362f3820c8c1718342db860aa19f22c440cc3df104e2062866c3a7219722ac403c89d100d432617882f9057603aa107c413041d431e0338559087619a434a887b113e20d423950c587a210aa861c0c901d5224e4508892a183088415d8026a14f017485350bf881e10aa85ec7990efb1df441a846ea177006431b50b98cf211be21d846ea16f0c5c36750b58876019c23850b38e0622563ef8885910a2252858c1d920ed42be027817aa15b087c3438636a1571f943cc456d82ba15b42a247db8fb642a6450879aa14f10ec2378097214b20d444f87989097227442550a38882132c850c04508c5427e00487d9113e1dea84ec215206e08c222ac43908a9426e21d846aa133227c41a50979c8a39f41338e5ca12b0854116509380d602da848c9f50332278a847c07b0a29423621c863f093a11523d1c7a30fb9422e16f83f28c0b177c30246ef8dde172a844c3610c8200e411750878c7e128434a50858572033408f508382aa05ea079c1a10bca0842077c0ef001a03ca840d07b0bdd41fe0c58200a0fb17c483dc41f20f321b443788228b6307bc10644fb85720cb419244f789ee16c427d44358b9e164c2f544338f221f420c1c7630eca1bb432b863682fb05f40078182852f0874021865f06fe0a5c12440bf886a0f8421940bd817e002c05e507780d602f283ac04f08bd1e062a185050af51dfe00487810efd41ce2f890718ede41be7fe88649cc721a43dfc89d0f7d37f6329845c9b53195414186a0851b087c146825c9b3f413c3ce48578c8208b2406c21f0d020a2412d4787913e21ea042c78710ae166a041c155035d001e442880c800b016402d805700aa00140038d9f1bfa37fc1889046800b020c042805b00ba015c02a8005000236ac73b8e630622087c12f82570c361894332868104fa3ac472586410d2a21f43c087db045a0b1416786c11d65001e094805b00ae001c73285051b45001e094805700aa411c0038e79062236b2003c055208e1a34221812100b6015c0038da9095e120c2f1857309fa141460785cb0bb614ea003c055043e1a3412e90470106021402b906f06260c44144827d1b6636c40038da0a0df04a402e8057209141b6220821d00a2009a835c65908b9419e83386948f171e2c44b506989fa14042b985ca983b30742e55067a0c221f2832c66100a21182831c8631061418645087daa0bf155c2cd505d8a9a2ada0abc15707e51f8e026838302fd001e333863f000a0004003869501b22204116878f8f1e1f8a068c1f301a10c26187830907e5413e44288568f2f1f5c2f8879710e11f3682787cca0b71b0c192505990ca17c26d4cda91cea0c4473050578d16097282ac21f04bd414e0ad81a8a0a305540d4504f914e2192826c23505dd412e28585111d59412673c8da50a0a39da107c5e703de04741075047843e1a3412f47a391361e8a822c4070861001e3338006a08716b47f8504182e640fe41787b9910a1ee2441c89b110540f6450882aa0771a3412e484d914e213281cc7c310cd214e45187f290a321bc42947918f22214281bc83110c61f8281ac69f09c121562cd882b11422152819c803113a1f12818c3d10d3e1d42003c007000218fc22a8695205f20ac450887ca05b0cc4813502b91161b7a814c2b906412296370888b914a229c44347938f26222a813c3cf08553fee1e28ffaa04b088411183f2a0470ae417a50218f261ec4095501f903e1f0e45187c2a03b08cc20482ee9003228c400501b888a111c2e550198a7e159a80bc2b908120fca80ac29f068d404e32e84628fcb227c3f250119fee1082807c8b1201b106c412c797104921ce3be88730c31402e3b79009915a1fee44687fa8fef229c3fb500782aa009a802c1ef041d400e40e9001914e1f327ffc8af0fab21bc3ea4ffd914e22927fdc40308553fe620482f09fef2294453881c8f2b0fec20f80d5104607ec3ca87c89feb03540fd812b0f5f1f0c45187ae9fe7174c1fd81f89fe302cc0f64fef876a10827f6c4e90a25) (ReplayFast.packedGroup 6 0x47e616d83f2a02b0c542119014a3ef00ac09191f580ae0b0c8f9d0a5012947c603680baa127076484951ef80760d84117510189aa010c14d91009087212c42151ed8cbe09228dcd1b910f946568ca80b8a3d716dc2be51e9833a057a8f3c06b03ae02ea8f2c06d23b1478e32a8246a3c300f432691df06c220cc3c7822ea3bf153422b51dda30e1f628edc64d212a40dc22b51d98d0209728ebc66104914756867876aa3a7198412351d1a30a145a8e7c2e3048d47360dd91cba2a6156c042c085107545a60a780c3006645a28e4c06b03ae02d28b4c43b22d2454a8e3c0430485471633691c39136190483351c1807610e40a78009228946fe3c6883f08e546f60368287016946ee2f18578a373418411751b780de130405c51b58bce16c28d9c7b90fbd46c602284cd017146be1d581e6a35b190434a51ab907a21fc8d4c66d1dfd45c601e9171045d469e336826d04a5469602d826d22ad464601d9190a29f18fc8a788a6a34716dc289515380ca454a8d0c7f50f69467e2f7881510cd46761608636a33716fc2e28518a333170c2e48514a32f445416151958b5a02d28c9c41108614236277908ca323153422950ef85d643ba8c7c429068d46362148348a317176c3af516b807e45aa8c4c40f085d461e84c90b8a21f19ac237863f221d3bfe31f86948d5b172c35686ce961318f434a48a7806e229a44fc64908ad22060c7818b16111eae3d588808f071e0c07e47a9913e3bfa3c1c7a90f054616143806d1139460e0378878a2f719ec28b517790ba145a8a8c5e70415441e2788454a20b193c35050f780d606ba7fac685090503fe12987e701fd229e278908c8ddb1d4c3768750914716fc2e2851491431784802489f9e0609ac778489d86261a1c12d40098f720022447c5e720092236346848290f319fc241475d8cae1d7243bc28504b921be02d90f690db1264882486388023fd2430c06922f5217e24a915090bb19ec28d485b8876441a42bc21510ad08ae10a822a846308541184229842a08a2117c215045d114e21c845288b310e422c4471887611c2129c21704a511ce21d8472904f12848bb47d7904e1f5a3e5c8270f951ece41387b2902f21bc40b481b90de21b23c6c81b0f191eae40d87aa8f43206c3d0481390c6204a3c4c8630f1120f6431883c908f223442347ef911a1fba3d8c88d0f61200e44e8802902b228c40a478591461e12422c8a310892106453884082a7229c0a94805914e2012273c8a109cd1dee44f877a8dd7223c375461990f2186242cc8770c3116d643085b4908721742da484190b216d240bc85f0b69205642d85b489cf210427348139086139a1efc81707bd204640983de8f6b20541ef478590220f7a0a9c7b502a500263c280088f071e0c004477b8ef600223c4c78900111e363c680088587018c16150ff80f243fa844c4432111422e24b908a84bf087c12f50e3843a438a116c647045915b6223856ca173019c85c40f383de03ca44dc271113541d62209074a0d711048354dfd888237f26d4c6811b51057e0f8815e84b7087c12d4259843e0962125c21d0495092610e8248848b08741224247843a091a12bc21f04ad117e220845e88cb110423244838886120a1a9c22306a51516223854484870874121420b83de082a108c1ef042108260f7820888bb110422e518180ee415a2bbc6890aed0a3603b828c819b0884066480d80e62032823c07b208d4196220906488d719ac21d910f08d541de143813520ed45fe0cd8026a2d704ec05a42f9894245aa179c2f307ca0be28bec5bb0a3145ee14e81350169442e250910aa2f304d488c51778076442a41ac5b70b7614523c3c66b106a1e1c87251758cb20dea8b9c15b035d1f263e483df10de205a8b8c35502fd1fae40d87ea906b10ec41a84710aae06ba8b7c045099644028b6c41707811df6335877ca2d700ec843902f221545a63bf8836a2cf17142c1516585f603f28b1c21f0d16096282bc21f20ad21264518848a21710e431f910aa2c30a1481d50d580b61a5486a9156a2bf407c20c51538876454a22bc43908ad033635580cca17b19ac85e515d8246025a8adc07721a54566335846ea2af00b40e28098a2ab045401351538ab611c28a8c63d21c9453e81790e4a1ab43543d0514983ba452287ec07921f9143e28785ca8aef110c03c85770905146e15086a08a2f145c2e0851aa29b19242a887008f4b227c3d2514b83be452602080baa243194c8905147818203f2407c8a7101e0f7a8a2c14f0376153401d8172a28707142a7859a907320e41615141a27a025289fc64f013544f63d0881b107e11b621d846ca277077c02080b6a077087c81d513983a202ea89bc78b0e0144d639480be88c71104231513388de20e607e87a9107144b62e285c10af120ae41588a100ce44b2230c5c50af10dee220804b08c10dce1bd837307e5083610690d8a1fb19fc22184bd21f92036188880c861718a43158026858719c423740cd86160b7c06682c2871f176c1c7508b80ba447243ac4b30d4120c645088750c311d76360875d2115097610f825c8f171e2c4185131a24a18da897d0a9012944b641b90b8a23f447c04a409d803a03c204dc6a70d81000604d8001013944ae0e98082a24311048905129821e052a893c7c30f9d449627486aea15342a441551238062)) (q (ReplayFast.packedGroup 6 0x45a46144c258b8e170c0c2857b184a319c6348ac118d6099c64b4c699926099c6344c6798ce099c6454c259862099c6124c7385ca4b22613c5c70b8606142bd8c7718ea31cc6138ac18ab615340dd8ac0a6c742a48ab456f8cbe15ba8d9c64b06d246ca9b0c655052a1a82237c48d08dd4d7e09e935d807e02e29adc89d0a314d561888073113a4d529acc265012d4d5e1b4855117554d562e485c323f6144a9a7d00308394d0625284ad191147ee03d91faa487006400d867b268100260048172992306fc2ad9242990f321c9a7848b09423242643cc8719161254644534fa69e324a9a9c6210c46009a9a8c659008a131c2315319a632313a9a7c489192d4d363ba8430a697188436053498886144a9a3c4c10d414d160f881f3088201140134a1f949a038450f533f83e207cc5fd906d267d31061468c4088a740f43bf816508a51c1e3838762a6871c1c37b53418c9e0fc42e386a70c6e1cf439886f6a67f00ac0188c00810b153404247a3913e448c61740e38f46038a989c3e707e24914989804d07114cf63a1933b8e7a1d8a99cd339092e12346445339990e128c6484bfb805e00ac5fd4383809a0e0a99bc557265d4cd60708a18a667196404d533189861172899c06322654cbe02e8470a65b1a9c856532b8a6e0532994c1f102f54c9e0f881ef0ae206aa992c23d05dd4c8602e826f26414c8e134932183920262185c1f103e60c2a98fc3e70b7a1cec3a08762a62f4c5c116531d943e035c5b3531b80b206dc049531998a2122c62b53178fc21e7c0025315a62a01440228be4a62b2fac0218c66a62707c40f98247043a188401353118cd6429a042c559010a4472987c07b04b90dfe1bf8244a61b03840fd530b8ba64992984c1a5034e009a977c5d310290e0e1c192eea60f0afc1925305811604ba981c5e50342082a980c5e5034216c297fc5d325e54bf62e992f3207217ba97dc5d325e64be681c85f08f671ecc43845c18b8a17042be52f784060b663e685ee85ab0b641ed82d4a5eb3ff4800876f04061b0c07a851ca2cf178c8b3851ca5e7100406a81fa9f933ec469f848d1f914bc606980f502914bbe32f824a86df0954151432787ba0dba191c32707d60c8a976c5e3033a16942be52eb830a03d410252e9834607aa973c8ab0ed94b9635892d8a5c7103c1a152e187a64b7e3ba842ea05b103c81652dd808202e296dc5ab0c0d4b662038764a4e3176c2039270a5af1ddc2ed8606a58b1c6c96252d588060f1421752d380e6095a968c2b1049e0c0a967d03b0a2d4b3627580d08857103c19a842aa597034c16852c98cb6091a7fdc40f1ff51bc63788544a58f01dc82852c583321dc47ff8204a0b703d482d52c3901e1fc416952c18e1a0e1a3fec7fd06094afe03b8256a49f0f4492752bd8cb609123fec7d50ff94aee1988430a573101c3ba925c9ff70cd47fd52b785620b5a95ac81f08354ace3b992b18e1a1d8a950c4eb25414abe3c48618a55b0cec955c3d3251d4aa64288566a547039c951438f8b560e3a953c3b908354a96364876ea547039401352a1820a034294fc65908c54a7620687730bb61d8a94dc5ab25331dcc9425297900e1f4294ac68704b14a4e1328f2aa5230f4c217528f8eea02fa946c233070d496e202832d24b50e9612783a4a5170f4c05f52898a7243c2943c7790b564a162ed927aa507176c92f45dd8bba167c30352818b3e181293fc073004d49f6364902aa4f7177c30352798ef249de2ef85390bb61822404c7fb101149d61e380bea4e7043c27d52718ef21d92815d02b0edd49be3bc84308f6b0d3412787b50ff60c0a936c71b069a4752935c40724b9494e2099252a4d31db47ff8202a4cf034c11282eea4cb059c0fc5263871a0fbc1785261902e22ba924c0e12491497e2ee859d0c0d497619a925b881e10c292cc71b0ed949262259257249213da92bc3fd0baa038492ac17103f9494e08588a0a4a30f3c927c33d017d49360858324a4971a0412c5249908e1f1a428c851115d491e32f82448f7b1f0c3de52458caa0912921c05b092e19e404c90a508e121560e3854d0076215422b52418caa010c12351838982460a43ac65310e900060e191ef0fb6000291fc03d241a40dc850500780e2401a91ec67904a548ee320802f0f361e6483087e510ae08bc8d383fd056248ea002c099000a000291dc05b234e0d3418287fb0f6948e632a86a0a21700b48ab90a92215227e2a8889ea46f048485352358f3e21fc919c66d0d2948c63369086a45f00b425191dea45b0d84114522b8fb608ba14cc04d053145c63269170a45317948025227808e06021c0c04d0702436a912c04d0cbe0e0c1245223909e158a910c04b08bd487e01681c310d94876330805108c9486e0188098a433172c0ac8544a40f0c44903515d8056015c8ae52178ae212c4446456f85220dfc124456b8ade15ac2e551b3a36608ba88bc79f222d485632984c506f5484e02790128a1f0a0c8ec450d8a1a143a14cc2990caa48461be8248a41b0d8c906520f8c9a1152906c64b045d441e3269106a417131435052098cfe1a82903c139068546ce8d98172a40b19cc1295203a30e1e62855c67300b6049c17f80972156094a900c13f069147fe06182ff01f921de17088770c3609248fec3710612095a170c2e106f2090a8fdc68d04b5) (ReplayFast.packedGroup 6 0x2f844ad839517d1256e5f08be70e620e845fa478d810a09843c6895b17ca27460268c7292b7187439881d30b86171c0f79051035a01e42bc478d810a09841f385bd0f1a1edc99e8be48f6f0144639478d810a2fac3c6873d0e4a2fa45f3839717e91e363c680850c3a2fbc5ef854d00762fcc32490a1105e22143d1873117ea1b9c37d47a3810a09841f383f117ca0e2417292448f1b021430e8bef04c212142448c2917d90dfe62c861d010a09840f881ef1822089432d8c7305ca01340058029048a0d541bf878d262a2fc45f78bdf0c7e12848ef854d105e1ee4827914517c206a40d981b520bd1e3662b826d18910dfe62c8c110cb60984172824506aa2ffc1bf861d18e6014402680290016012411280850b86171c62e8c1520ae15f43db87a30f1a306c60c8c0d183e305c9a0895b22451e8e61f8c3b184230f46228c430c7e48bc2a686e7226d1e3602b878d192e32246018c2f19364d0409181b7225e1e8a3c6c78d0aba327c6478c350c7e48bc4add03f22891e363c682190436256c20092c28f1b1e3461a89d118151e3602b81ef17b630c46198c2d17ee4d04891854b0872030c4198b1303221e325edc9d1180a3024600934122461b9c3c549d1837e015c09180c32382322c64693412286367c04a47b78b86171c2be8029262a2fbc5ef8bdb17c22f745fa8439228a15340a780c300be15743db89d10ef5304660892c8982b4d540398c2a982302146328c1518ce002c0398c11187204840918c71180930e6130861d010a319462e8c39182a325c633807b1926156c24b8c6d005e06fc02c914098cf098430e808518ca317461c8c1518da00bc64b81bf00b2170c2e39057193e15f46338c6b0f3202542428497111a324a635c2612132422c81d8c9298cf02146328c15024231ac6088123180a318e17580ee98bb07c42e185c703de01dc8c0903b0af206ca615c13918d530561398c4697ff02145ff8c1518ee482260acbe918f62fc25ffc08518fa18741308c7305ca0134024800b0052014444e8c5d240e2f8c0428c7d04c2305463c805717fe325c6418c051916128c0e480c3024602548fa879919261e948b291fa97ff015c9a0827518562ffc63f8c81038a209c091912e98bb31f4130800b113a319a30ec08504c20f9c1f88c5d0c3a318c32d8c7305ca013412283890e7631f49aa8c8698fb31f45f88be704d62fa2643c5c918ba318c1308c730016170c9ad4c79990a09d464e4c15983609d460a4c638c3a317404282610b92170c5f2935518f22fa463d8c6317e131e662e8261010a18745f293550b92170c63c8c63241131e662e8261010a18745f293550b92170c63b8c6398ea12f428a4be598c62f945f3826317d1187662e80850c3a321c3a38c78990f09841f385bd0cb60b941bf918d0ec531e613085c90b8631949aa935b0b8617248478c6498e307cc889461d8e8e31e417582610c3a002c6398c5d010a31c46324c7984c218740058c7318ba02140f980f118e21d1c6324c7180e6051230ecc5d010a09841f385bd0c3a31c463982e500920dfc3b184290682043c0a24c718e8e09840428c65113a3174633c5c30b924d5428c461d810a098430d861d0c9e196c632825b0e8a0cbc6334c6598f2321c5f84c5da3b214dc63892c923b204fc1308c650cb631cc172804d18ba1d1c39d931298bb0984122835503e607c4836933f189e315c611826d04ea12946248c4d20ae0dfc62f8c5d0dce227c3c5c78b229931969649243259209846324c71a59209840058c7318e131963a38c649823306c1398c10987330fc1398c38a59302145f151d9810a2f8c13092c90cb631cc172804d048a0d241e383e707e20e2439d8c4d04ea315a63ecc7d23b14b261308c71a4861d1c2678c6598ea318e632826f04d2318a632cc7104ca3192921cc4704e6315a904cc8304e6319263bc27518ed31e69048c7904ca31b2904c26d04e6318a8eccc8304da31c2643cbe704ce2f9263ec27504d231e263dc27104ea2f9263bcbf104de31b263ac681220931ae0f981ef0622047a613c1d101692b0632d82ed048d0c2e0b88994810b0984560808523ca3122042c085189a0984131830a97fb2ff4138826b18c52ff6632826718e12b060428261189a315c138830b988e2ff4625408584c2170c2e38ac1036a07740f081d718ea309c10f9057268a15f48ec830b111a321c61b8c5118aa308c6278c5f00ca0212185c0a906160972613cc6b184d31d6034806d00de31d4613c2611896309c5fe8c4698eb170c2e492430a3931ae1f385bd26792b0656081f103de30dc634c06b03512ff60218c7295832ff401f8c4b0082010c022826115820f9c1f88bf9188e313c6118c5309e231843aa838d26ae3172560c141017a134425d8ac09853193c9044ac18b86171c0c2857b18a22b0462a4c258e1a0e325fec26107ce16f46128c4b17fa02d46148c690d820cbc99e82610616096c6138c4698d307c40f9935298cf0f9c2de86c10cae1d8a614c1f103e618bc318802697fb01bc625886117fa4662613cc4904ce315a612c26118e6312a5fecbfd0282312a609c7430ec52b066118ac1189d2ff69a8818504c2170c2e380bd016a121426884d309760154034806d0af64ca46138c250cb631cc12382ed17fa322c6188c931582325a5fec2170cda304c5fe8c7d18f6))) (q (q (ReplayFast.packedGroup 6 0x338a9b4c04107094d9e1da83b315014d961fd841ea67f0fbc1c647fd8d921ff27afcf5f07f6107c99f881ea6b71c4c3b6530795c6319458a50ad87d20d3c86f90049ebf0f3438692e1081604847af82b926b608cc64c832b07d20d441f182ef0d7e1af407590c300424c1c856831ea6b73d7c1e683fb083e207440f90011ffa1f0c8e783b3183249645eb85a5262a2c443b682010e2606141d0857f2076397a7afc3cd0e1a3d7c119838b02c20fec9ad535f8d6249f29adc41f103e1f0c9ad91da9ebf0f3409083471ebd4b0e20f881d103e3ff43e192a525853d7e1fd841f103e1f0c8e792c30766093c79186c9252a3d7a9adc5d703f14d5e2f1888c83bf1d4c0ef90eaa6ab14ac5eb42c1858244926d8cdb10af530762958c1ca6a711d426c5349a4fe306211cc23907154cfe3e1933ea68b2d449a0cc65172d4cfe1fd91db183231945b7533d87f63062998c5b90af5076e0ed85b0a65311d428b5327a07615fa991c44b09ed4c867ff8200a63716b40f45317844a0e2a82dc76f20b6080a98ac1a118b94c4e15e83f2a2ff067c8bf530d80d202e2982c23f0e1e0e2a810d0210fa540662c49018a1bf046486f52c7900a1fdc12783b3258d455608d9154a5db07c41a790168753168c0f5430186020f741d441178d361c3c3a74111822e0442970c23d02ee0e2a7a5cf4b1c6e0e547ce52c98fea1f1a963c3a507ba0c02961cc1917254a7e11e90c2a51b436400590d68f171b9c3c5425b80ee096a93fd01f083d4996801841ea487400c10152418d3e478a85dc5a1217548f6562819914e148c61f783e5070d04460888026a45b16b43a946f786a21bda3c5c78b113d25861c38389009a091a4afc95f12c218da90bc3b5151d482e2049017204a0d4431b4db18b8a144a190c32124160c926d1cebf1c9a099c7324da19b4636841338db0a33b40948ce83f2a41f01248f1520b80e60972904d01f0841481e6d291f996622e2496991f3849e39728f7c35107e5477e07d8202a3b730645ea510fa21e0e328ecc3f3204a0af431b51d3888a4d228e7cc19167947069a7907ea34f10241b891f8a34b012c232518d999a39748b8c06d04ad09ee3d887ef025e09ec069822505ed45961ee8302a29f0d14743514586923a1a8a1c37105ed44de1a38e86a25f06140f351238092473a889c1990401443e1f782f6a2170bcc17b82b9068d441e03f812ea207178c28c50e381b24c1285dc4750afd21de13f887682e700e40b94bff89a62ffa589c4a31625423e02d9322a117125c990505f806a4c5a82ec4a1221520e60318838a0af12448a7503f8916443a81bc65d08b92fd63258bf488df01742374d9f8a864bb2650c40725c1327e016931a993b0ffc93240058056001264dc26b24613266204928c992f12b48d24c95807248b2649c6532415323e01a9106991b00f48ed4c8b8096444a273c43d09cd204e21e8812991310046354c2d881630b2605c06f1815321e01e920e98eb0a2463a4c8580ce48f2641c079264d21d633f88749903128c891489f8076227a0e9c1d3258d0b8614882e098ff01e490b485b80ca216a450c411114131762f38c5c8497196c1254c7d8cba301a63dc05123a531e614d9240911b01ec4464c7780a2438a637d0011ffa31ba638c411260131be3b682010e2606142be4c6d8ba2149c2f84c6b8bb24c32633c3f9083131962eb92f298c740047fe820107321db260cc5d918313176209811d042131162e985ee98873ff43b74c4187661082004c0c30066002261fc18d040130f60868144987717c483988650d86400427d80f5040530e62f38c35821a4012619c5ef186341bc3b64c2f8b0e4062616c70d0ec130ae203841125c10f8e1f783e304660bc2610c321064a032493f4c1f8a5604aa60ec12b0f5a40041014c1b80e6434a60cc0d703f5305e036828701713056021829318e5092e02482ed0495304e12f85b0982300bc320886c82e7153c1b48172813b011c04e9226981b016c8d34c0b89764d7a604d06122e1301e0278464980b194c2c04c03807a193422b4c018966118a5ffc681051e1a825fdc06b02aa07440d74bf797f2048c6074bf586d208ba5f9c65926612fc66278c550912314249fc1f103e624fc49d802697bf193401e8bde97d321f48308be5807a193484a493583e207cc4998935004d170e14185c297c3006c85d4bdf88aa40dc84a4bdd898a4a7a5edcac10386440c3f04b13838a4172000c64d00012b0632691ee92b705c40b489ea8f471a0c870478d8c7e11522e4c4af253d0dfe1bf8c4a8b870124560437f98b202141bf85c30b922f9439e85c30b9202145f287430b7a0f9c3b145c98b8609841f385bd18e601342e48c130f45172632782e50e1a09122e1c2610b92170c60a8c7517d21e345ee8bda8f1b09845f48b130f1a1c4c398872512b631cc172800b26252f6e589826117d23254042861d18ea2f6c64c85c9182a16f42e185c7183a12143c68bdf17f631bc5f0826f037e31046424be98d022f9e189825897c3015c6038ca1024647cc88e4bdf8d0231cc005825c9627170c361826118ea30542e48b1317bb12e428c4b1384c230545894bdb83e60bac631813f09b2012c0784b138b92170c361851c92b731bc650826f0e6232123c6c2610f1a1a0460a85c90b8640ec12c83130a391e360428be70f1a) (ReplayFast.packedGroup 6 0x27344e78026a6fb2bc483f8a9ca62f10946d2465f870a197c1c450ad8e26160a682c5e721591ff607d87fd23bd072e1c3865b12c1054e3e887bf0395031e205870d02a6031c20080d505624c5c9ea8d04818f031c065815316ca4d161fd8c1d883e1b76961881c82a7031c5c483fb02a6207c20f40c78eea032c063840b0e1a1d843b186b10b9a4df45b780d70a56032c5b986c90b662b8c6158a8f02d24edc3e087c71ffa1e4c36e45b381f63072063c775018d054e06587c32689031e0658b5101aa10044bf897b08161c341aa81210ec21d8c5cb86b10b9a31945c987c10f8e14ac3d887f5108e218c27c812f09ee0b5c16a85b3018e015c017844d07ba08941c5838702c20fa4216834304c208bc3ec87a50ef604040c88152a6fb100406a82b126fa4b2416b423982ee08e29ecc07103514c5e20087c10fe207d498b82d09a0b10041c38389044a058468281f4a62f058498b53d78bca08429eac34b101d4f3e2778c86a7971b2418253bf81162c9a9cec41120094e46298812e911f03d4447537d880231948ed52c39ffa4a92682d2c905a133ee1388f2a99cb33ec67282711a094a4e3e387f505a9482e80091dea40f4e446678e5f04da3a421f1c1ed03c616940d940cba40e032c1958409057208cc177870d07c60f2c1198c9907160d3c9055207a40e0fec96152078e1a4efc1f180cb04662acc5e085d9240e2e2494993698f824004107907f1609481e9df870d1782035c2ec80cb0466481c949d3b702c20f2c1c55207a77e1c345e0852b01961f1c3d8812b01ea03ec58285e7240d482e023817aa40f40141f483cb193147e629d8ec89d270ae419582f08d3314ac93e43e3a77e3d7c4d889b501960f24119870d19324b841c5923117820d440b0852b0bb2035c5e293b70f8e211c1f186b10d7e1af427b863708ca112c34c8bbb016616b423b84dc87c74efc1f4870d019608cc204812107c60bdc3b3832b218616dc80293ca8197032c9df83cd23f2481c40f87c31d25481e9df80cb07560f3421091f9978217645988ab3178a2f0404581690a56035c9db87af025d1ef63de81cea31b175c8c64e9387f63a4c2eb91daa3e700fc9be4f03a0761472673cb31171247e490391f301f6095c5828c21833e454213dc27b1e064a4c689427b99ce09b41398ef081974efc065936704f62cc41fd8419203e473a13dd3bf18424f3c065936726d21024386827b273a4bb474b8c4d058a0d5435f86bd05ca0bac1c58e471ad2192c01a82310fbe221437e86e71d3205ec0098041241619f4875539d8ece1734210881f0f863a4e1fd91db03f230640b48abe84f71c3415c840907d20c5418b83871b4e3a5417282e308423a4c6b4882102460494368827aa6d34f3c10793bf01964d9c9ce8ab3160a4da40c58e0127a701ac8295367a6ce2cc41db8ab2819730849e793bf1ebe2cc49ea93bf1ebe1024090870d25c23a5c5e0852b01ae17647468d6927a614ec17580eb0b5a083c3b380cb1d1e2c145e285b70a963a2425792f4a7ab4efc7af8bc10a56035c2ec93d318c6083c58253d38f5a1f0409781f700fe023c0b081ed0b5a2eea9e7cc21277e04841a353ab8bae0fec8c6c16903f1441e1338e5e984304848c6910718424eac9df93cf273b2cc49ce8ab2a7570ae49d5806900da0c7a610d3bf1ebe463488392ed05721c349708bc101ae26c44da81211ace03ac61090c3002a4f46366825d063d441e8c683e90826441c9b493cfa6ce39ca9b4d3bf02422cc455993691609441e8c6841307d24efc2048f5f178a2c142eb870d07122f040b080d703ee1f043e390010f6208040c28199178e035c2d281eb0a56441a1bbc3ef06ee0bc28c6d3bf231a39ca9e6cb2726f62b4a9e5cb8926f62c128c6d18d1ebe4d9a8c6cb31171246348f953c984ae3c8a9dfc3c7277d339e673826719f14f1e232921d00960bba9c3c409047a4e1a9e2c411085d1b763868c2d0d621b7434893850e954f0e00b817aa7831a1c367471188121c4435f8760a77f1dd49ded28f081210bc1f493bb88121c3461682e5070d4ee61758760a76f035c0fb53698116062c1db8e0126d2333a9dad0df22a11c262a0871d0e121bda990d3210edd4ece73883971d354eae20493a127554ec6569907f15014ebe2d2857ea75b122c69953aba64a02d29d4c44b1f5d37ae6f581b71c454e9e2d8807120094e967fe9258a74739746d282ff1d014e8601f80b4a3ab16dc2dd851c87230e448ea539f88ea178c289518d849a09648c6868104ea39f26a7cd4f1a1136c62f18db0a73b022c1db8ccea73722a492c5399801a047a9cbd0fb00d602d2004c54f00114e5692c819926414e4e9c9826f04d2390a9c9cccb04c633229c8d39104d609a466c53919cd209d466551d5872e0bf48ea538f8b4a4dba9b4c40900d64da405a538d9e8234241378efca71709c47215369847a4da29c4c24f076e33ea9c3c03f05dd4e163898770a70701dc44e537980e24212814c2b9063e40a407a86c326f2080a9c0c325063e1a1c9bfc06d04b93ffe7ff92a4a6fb0054075537b8d92477c9bccfff0edd1eee40287baa6ef152c7c95375849e2e4a68acd1522e23cc29b6d29526d94dce8b19295208e095c969807722cd4dc6451857aa6df458c823825700ee15fa9b6d04725a6145a6a7ccf704ce353a9b5ce7122e2)) (q (ReplayFast.packedGroup 6 0x1daaa20c71d0a8215e2610d0df1842009a292c525025d50ee15883fd0f0950ae268913aa833178ca0c9102a83b0ec41b6537d8b4214ea904c3bb24123272383c40d0e0d4d2620683f287830ffc1e09422a4cf03ec60751cf803e006408f5033a24e3272447d26706d50e9e1d883a68deb40cc64e42af87fe059ca0e8c9c84ff1bd42a1835283eb09fc15781f526922cc20fac20f15a607d40638b2d07fe0ae4196840f239e416c3e0427f855e07d4a159441018e09fc5d183fb083e031c40f87c318322eba13fd37d075a0fdc20e881f0f8620747fe9001081a0cac15c94231ce60f5458a82030ede03d4361832304fe0bbc069888ea6fb0cac0638b0507fe512c9be83d51ce6318c3e0943aa897035c5e0517d8b6e45f2a24c4bb016d43369fa871b031e4332a23c0d717ad510e06b8baea883083c15753cd803a03aa82dd0011ffa416a983c11d09f51ff629d8514855f0abc3fe93cca4cb0fdc20f47fd855e031c9328afb1702477c3e787c3018e2ebc60c83db0ff949960fa82af07fe4994a159307171150aea1581f4a4cb0ffca159441288649948ef5445903a107aa21d42b28820ffc20f881f0f86508c58a5441960a477c3e787c32877508c5e2542b866e0f4494751db87fe508c8ed534987f6031c596841f103e1f0ca118b40a6830fec9a442af855e031c9a08b8117120fec98353e1a7c2107aa04d18d17614d069a29340a7631f0ca115341855e031c5d18bc52342508a983c41f103e1f0c958d423172d4a361fb8c1ca04f087410f82a4855f0abc0638b2d069a2c9c1ff81f5080a1dd46158a81167a473c0b383b10f8a200c1b686f90ec21ac434c43c182e24ac201fc03f01d50abe15781f485a3104481342af866e104420290c483eb07d4a1581f5163a0b44203877506b107d6157840103ea2cc420f881f0f864d020fac2af251a0f0406a8401083e207c3e181f502c2319440e900127620f549839113040206140f385a517b10f0658280c7080203549be83d507825022916d0011ffa080c3b780f5245950c60778d7aa763035420080c726fa4ec457d8aa92007400c9b253b181aa100420f881f0f8631940fa816715854df65828ba3156641fc0b387cf0f8607d295dc1711aad48b63618328855f1dd41574b3981de359a157c2d1080e4a341ac8ad3018e2cb406a8401167a473c2ec86b90a561f043e387c510c640043fa8847100603d416b84f9055e0f7427192bb281e101c1ac8b3d0802103c1b686f90ec61d842db8b4124922ce478193b1227e0f4c916534198ca2d0295dc17116814a3610782d0911f30640fa8167157d0f3e402880f07460abc126831e86b3103c95d42d1911e0b44571937b16a10b461ac82d117121004a1d42d186b2223c090834502420ac406380d51ace4a346d280fb15f62c14a18881f05a2319a1acc88f018e0d6457d8b8105621ff21acc359079e4d04447940f15e10f3e1ac888f164e4d043e0900126fa0f3c3ba9420a87b05c41b6488fa87a223ca15cb65018e2d6c1ff841f103e1f0ca118b7285a350ac06a840105a207d2a1ec88f018e50f45d193e3170150f6447943ca87f1b7420c543d87fa0d645c4943b883e207c3e1934086b303541588358a3434b0c3e04359a86222a495242d186c20d648d082d0a8570ff4a15543782ce05c456152c9a56e4b24635488f911e50dc58e5439869a1f24635488f8822031c06a9437165a2c9c15886c928621fe4447543787a250da447c88f060950de3ba9435880e4f12a19c6b9175d50c620087c310a61e140fa835b05a150be34f82aaa7b74f6c3e2542d8d9249b2a15c7c10f8e203c3fa83dd06ae0b42a14c71b219a4962873c655049136166c290e71e09509e8938202a84b1be43a6542387fe175c0b881f8a843048407793e91b0d507e3e181f8a3af01448eb541d8f8a200c1b55407881e10b23e8c8030fa14fae1db83af15514da61d783b317454ac6819836ca42f0bd4178804923d9441e00f801101d53d7e8838e908197102c95840c7818e083c0654d7781aa2d921e0cc630f8231945e240cb819635dc9f583c102424fa46b38349079635a490b8f5f1aee0f040638ab317824da46444f5fa42e0ed49ef940714e135de063880b881e1bfa382c16919551bfe20583c725bd0f069f5941d1ebe2c140658f5f16ca03540da835502421c341e68d771ad2359c1a482610782202c4498611281e3192308c7050c221bfaa0ec0c72837103c65054198a3a11d429d54178d521472a0ac00b02f5504e1c4804d070d03b600a800b01d950460e58760a81f318c3e0540d807e305aa05c5ad09c1197e32f80430709502609080ef27d235a2a03cc631039400e801907e9e073c0c19454058a5603640975403a4b22f1aa00c6550ca20e2a9ffc47526e3178c9b853fd831e062c58b53fb8d8603d419152cfa59e0c8a9fcd00f0edd0afe15f92cca7ef1e4c36d5297a52e0e8a32fc3850cbe091a9fac71b0ee14fce36586cd0c6d4fc6361876ea7df047462e93eda7a201dc18f439f8eda0e7c10053e5808e01241c553d1a7a20c9219fccd91996099c66440c7818e0f2c9f280cb02420cfc9f593e91acd4fae065812101dd4efe9df8a9ca7d3035406b8b6ea7cf2acc0458b30a7cb0f1c0635217a42e2d929f1c6dd27bd4f86621881ca7bf0fe420f53dd8fa24f6e3df81cca7ab) (ReplayFast.packedGroup 6 0x32966548ca51ada048c66a4ca5824a049c6524cf180de010c05c4ce98f9a0802654cdad1aaa04a465442d985b20802672ccf11de633a4133827319c93bce678827504d63392674cce904da3bca678ccf11df2098c1378ce49df33ce41328d1e99e33c2c77c826919e13d367a6904504ce09cc681504599de09b477b4f4d9e32350c1328f4c9a171024025804f221d33e66858f231e5609d467c4d0ba08a344c1358d0aa08b09b41348f5c9e7b120c31385449c3f06842d1857a9bcf098c7224ddd8be21f341014ce7a69e080a635c5c50a392dd670f8d11036e379a593c595149d204619c80ad0286142c0a64809821a4c0a3ffc017001606023fcc19904091fce644901f27bd1f4695b87f325490f7e07086b9252632221e7c0e106d71ae49644343a7ee22b20fac3df068607d4596836b251607d41e78b5b068630d41ef8b2d15f60dac92a8aa920fe1f3c3e184e31702103c08782b9063e093494b83d92811138e83f87d30ff61b241279165252d0f3e1a181f507be2cb41b583cf25162aa21e7c1f508020d0c61a8afb20fe1f3c3e18c6b175d0dae19d833516b62e0420086c9049e0ac418187f92866214c16b80e1175d07d6408928b06d60f3c4088343186a0f7c92d925510121b24127817d286e07d21b5c81125160f3c4088343186a0f7c92a8407248e05f4a1b836b044e37721b5c36b15c50f3e4088343186a0f7c1e7840525160d345699255150241fc80087fe879f0d0c1ef881125160d3461a83ff24aa1f4454084e3081e043c1e784070ffd20461ef8343186a0cec19a8ce710222c9c5a883af044e101c92383d31e1d2c9e1ef8343186a0cec19a8ce710221b243da83af069a093c1d28b7507a616949b78e5e8f6b1b243da4811963a2c9c1ff82b10d920d34936943b10222d0c45487f910061dc41818713072e0f4c2d2874d0df250f45a04ce7a4aa1f44673880990122bc2673c3ff0d92339c3da836b86d62a3a3dac3ff0f69339e3da8ae290130dac54e47d195a62c749988b2686ff16f4972837e86870f7c0798a41142e20241d780f3141229041a1834d0fa2103c822436b869a059c1b5929704ca054a3e8c0f3142e28d4364824f074a4a5c52e89f70b4a0f4c9b78f22868703cc5048a1714820d0c196840f144e089c1b58ca113ed0dae1a683ff02ce41fc3e8836a868703cc520834d142e28d4127929713ee03cc50b8a3514820d3436483a514ba093c1a183d30b4a4dbc79e8ce71e761af4367871f289d4a5e0c5929690130f7c0798a1714820ebc2f383df041e03cc520834d0822285c51a86c9049e20221efc3d107bd4da63648e0e986b179c2088c348fff1f043ff936887bf0f7c05f536987fe059c64e836d0b9a1be43b15297a52e41fa998c6c9069a50ec15888a90f9e4da21efc0f3067a4cc45048337144e0cc451a82b10d9229041fe834d07be20643c287d511624da63fc877106060e84100533187a250d2971c34d28754a461138ba2a4ab4fac59683b115012f6e0188bda97c3473c5f08636a49701a49cc80b6a47b01dc82a516ba2d64f62913d3fd2479482e9b48b2d075a2cc28f9cd67199a048c6d251dba3da092432d8760a36b010c05a516b803a005c08f4be197c2008408f51458a22142c26b50cb8d7e1c2c3b0500f82b61bce37983529bd3046c19143a58e364fd486583a49abb0ffc2eb925499cf0f4c65083e9017e4eec19b83eb080e496c358876119ce3d0412b917100ee078a673d22505ee489c02393cc98cb403c92c48098b6240140c280f50746202418345b3a52a3d020efc2b1285903ce63280f30b66031c5d781df26822e8a2d9c0f3289a31940908d5d080a339c92d80c7165a2aa40458b810d92093c68a8e7119c6461477441df818e2bec5d794430b66496c5c040f383be03cc1fb841f103e1f0c8ed4d778b8250626aece87041e0d1a673c4112521138e540818b15a50f0620891b481e731945e0852b081a2f14a268b3107fe306406b87c10f8e1f2c8008ffd0f6204bc095807f27ce023c07a8bbb0b5a339c15c80f3160a08040c281eb07560d3488983c1178e1be42f1847526621d8a079c5d5082603cc5e3853f0b6a138c2f38f030d864fd2673cbc10a56035c1ff8c190f8e1ec409793e702420d1c67341df83be4a2c063817d286e37120facde9252a37820efcc65065a10140fa944d1aee0f4c615920b069a0ebc8a291f322d6077c37c93b91ab9077e0b081f507fe476c8b587c50df2200c3b0836b05d60b9413281df249635fa905d1db23e61f043e390010f6204bc2958b9323be2c428f9d1db01ae1f045c9920b162145168ed8171228945ae8ed83c1228b1f045cb920b162935de19681f5018e05f4a1b8d7719564efc364824f1baa4a546e14d7783ea04848b88d771b86355c06b93749aef47cc8b54c6598ca5134090841722893196a2680c71aee2e8c0638bb118ca2aa40be81691bb531960638b5b286603545d88c650f8e1fd416a87b1165a0f4ca108baf04de501295ec2271cb53616971842e9aef5134063812103ea4af41a48b651aee089c6c252bd83ea031c09092bd16e605c41d793e9284203bc1e9817d1ac14af6a2681f5018e089c2038e5b248f491c95e876082a7062c0a98200a89f19ec3a847b585621ed2a26c26103e9512e07a94188c4b189436046778bc631ba339c6730cee)))) (q (q (q (ReplayFast.packedGroup 6 0x27409e81410c161aec2968523167904f633e869d112a04f49bf869b0aee0f7c04e8feb0e621cbc1a383490df61f7430bc6171f2d1f7629885231421185e71983951e9104f609e87290e5e3f4209ec7290e5e1c9439886390d36195432786530d3a027444a8fbf090e2ccc3ee88830fbe221409e86170d77050475e46178e521cbc32a864f0d3a3fac44a809d0e4a1cc431c869b0ca63efc2438b330fba220c3ef8885163204f67bf8f811eca3c0424383631ee6184437e844b0c2e1aec16282cf1b0604f49ae4b338e521cbc39287310caa194c1ef8fbf16663c0401e8f65241a3e02599c89507be193c32a872f1666050409d8e4d1fae08b46c74b338e521a747f58b19a1960d2244ac6530e5e1ca444a8fbf0e521cbc398869b0c9e027444a8f9f0d3a2ccc58c8b35093e352a59acd3d091a3f1c2bb8e33072a40ec7a44b339a8a12347e785771c720e5481d8f4e96331ca43978731013a22547cf83df1fd61a7432a86390e4a2c646a38cef06c600f41178d110fba1f7c44188850c221bf422586170d760b141679201194d2c66394872f0e621a6c04e88951f3e1a74246946c912b0f7c04e8feb0d3a194c32a869b0c721cc43928729112a2c646a98cf71a4a2cbe01e854b06c651a49064b198e521c9439886390d361954329869d1fd602741ef8d31112b125c2518f151f8a3e4c0e4802f06c608bc3ec87df0fc21f94442879f0dfa185474e857720763d141ca805b0126094c09082fb068e386a416c895045d1d7e7238e5f04ca333a37dc2b90d3a193c32a8c0b0a06518c17b43df813a3fac34e86530c9e195434d87310e4a1cbc3948c2d21961d7c2ed83df0df620b458c8b2f07723c32597cbaf01c2148c22586b91b1a3ecc9008f6c963314b42c98fc31fb63e0c78e9415059e480429d8141194d20b64168bab01c2148c35c8d9b1fbe48047c2482d8772089c78746fb8df62d641dc8e9a8df71bec5b78b570b260ee47cf46fb88961bec1dc8b5b0b263efa37dc44b1f250f7e1ef8b5316c22d945af859308963ef47c683631e210f7e37d8b9f177a089c1ef46fb8df61ae45ce8bc1044e164c78e46fb8df6112c5ce8bc1044e164c78d46fb9f763c4c2c99290813b3fac34e864f0caa1a6c39486fb165e30b48658b9b176e2d745da8171044e038435c8ddf013a35f237dc69d0ca6193c34d87250e5e1ca437d90cb166a2c64a388b328df71ca439787250e621a6c32a864f0ca62d5431c83b90df620b4783822721961d7c2ed8b68905b1ca439787250e6218e434d86550c9e194c5aa86fb0ebe176c5e746fb877217a47cf8fa51f263e847878f6526ee00f41138457105a20bc44188850df6185c35d852709ea3e746c3813f0a753c361138f079e1a3c1c2a58f0896ab30b48658ba716aa2e94a38c6b91f8551be93f8ff2a8db3f442bb903b1c760e547a85377a6ee3e92691cd170a96348a7f5c64f0e4a1ca4a304d0184c63402676cceb091233b27e1cfc31fd54b763ff92dca6bb03b49ae442d88064f9c216509da13a11627f0c52d0a6629327cece4d1fc20d8c7ce54159e3a09bc7cf4fe7802e50527e1cfe70a963f0aa35c40327ce10baa34c8950c21519e0fb9465a07217b278bcf1709123c52a31c3e507c21a7427e85050a023c0aa30c4070ec1517e0c582d8a8bb1ddc3b1514388120fbc8a1545ba24e0802a2ccc9d224e30fa937c40724dd181629a8604a5b31dd496c540d8e1a4fa2867c2b1219e4a927b5c3ff03f13d9e7b584a509323d9a9dbc5d9276d30461398c10a11700bc84550cb881a432a985c13b281908e61e4823897eb00e45fa42bf87fe4c2a08ac115057d0b0636582c0a47709b491d478780ce1e1a229c43908a545a60319168a8af515c5db85951555515e2cc8593155d50ce1fd9432a8ab173c838d0710bdd514e2b894209df33f3477c94519a5612746a1544f8ba2173c4e1544d880207eaa21c7c3273150f6a1a89bf0b0e26f2a1bc5ad0b4a120aa1ac58d0b26275aa19d15f03f541160ba9044a85b4e545c34c6b8bc615ea2dfc5bf18d5508603c848299d333a42f85131844644c2964cd7109e63b52898c3ef06a244c2593d2c9164d5016509859513c93dc68c08578967717442e78b3a9ed73dac2468f70927724ec2c98942966f501459a8587166d50162c9858d167d344e3878d12a7fb342c22f4d13847e198a687c3fb20f934366898d0d0916343a9fbc61b09054fae20081f8a7d3102c3b34c31986217c29f3c3e907c20e1a230c4610a394a7e20482f1253e0bd29ecc5ad09bd42fe20190be999b333473e826d1cb911de23b868ea77f12947d753bb82f60e2a593cb2713dd4e661fd81fa9f9b4e647dc848d1f994ee69cc8d2b091634d29ccc499094a3ea29bac5d10b9e2ef2972c5d10b9e2e3a964c5990b2627ca95bce73072e397294bc59517914a4e02e903ea4db27b42ca8a46a08b150c82252638ba2173c5295255a0ca117483a865d071547a68f48aaf0b1e2f0a8f4c5950b0e2ac2685c0511a150dde2048376a3b317442e789c6a34b278c2ca8a04a2cb0f340f64c13a2ca27e2345c68b22b6304a151c21d054545966448a02a21f322456c5045869e47a27afcf5f1c8d0036006800b023d3ce620491d88547087c1514f0b8f86322277ccfc71faa126469e4d6d8812498a6aacecb0cd63aba654c6592349) (ReplayFast.packedGroup 6 0x204e2218e768db30e5c7ec46a58bc2172a351c6a31d96000c35282a11cf51a8e36c84410d451b662218eae8d4b110c75784850c52188435084411d961a8e2458ea08007314400184971a5517e622184411d3911ce7e68497095a128c7d54437891212546964283807a2d6a001cc5100062fac2fc84430912128469b872517de354a001c5f90006155c6a98c5080070a0c6a3882d13ae2fac2a3844b0bf227842e788b70882110c9dc8d430c92313c28f8d35086e19f421a8d4910ca21ac33a86e710821e4c00186a50d461b62001c8310c3220dc409800308e520b6141844108864ee46a18443088e178c33e8578850717e46a9844317d6122469c86210c5212142218beb0912128469b86a10a9617e44ee859912020f5468c8283134e2cbc5f6428384c2110c24484a11a6e11041d6867d1a761b9c1cb882d19fe0a0c6764b2f84c2110c24484a11a6e1214314844126c22cbc6764d53a86a27842c489dc97df110c22391ba97db178c2218447226a15e25f5c44119a117e65f78bed0912125c2208d5317d617e25f6cbef1aa6110c7d48bed0bf13ea65f78d2b8882110c2518e9c98a3110c2208ea11d5e123466b4bef97de313c2fcc5f92509313e2218441189e34ac69a84871a79313e2218441189e124c24f8fa8989f110c2208faf091a3f1a5f7c44308824ce45f74bf1882640122fec5df23a5123e2218441091e17f45f88c51090e3f0a2fecc4f088a111c2fc855b0bee17f42e5455b88860a6c2ad45f9888a111c2fc85ff0b95313e24784431d7642742448fc31da5123e7de844308823aac74e8c4f091e3f6c750429b890a18a43108443214242d475d86a10e6a098433e87410e863adc75c8eaf1d161b9c2518cd30536392c1b1882ca16b428424286290c42123424490b51da6338c33e87471dde1a8414793b2a16b4284244848d090a18a4310867d0e821d0c66b8ed11d1e1a8414783971ccd428624286290c42110c2208eab1d3a1a8433e87410e863aa47508e89092e334414783971cc1427e2218441213e3a742488ea2a13f121c24e8eb0a13b110c2208eab090e3aea820c1691b9d354e6a9844308824102843c4a5275941066998d27091e34a2699c49b091234ca6a9c4a31aa540fe10c821b0f093f0e7e18c531fb63b227e9c5371fa540be22184411fd71a7c05984dc9f7b3fac7de84410bf217fc627901a9fd7110474f4fdb8bfa17dc80d4fd3888611142f3810d0a293f46201843091bf237c06389949f9f149c4e5858f0a6623ec05788d29f97149c4e34fc5821e1b3a7e1c60118c217d42fd901a9f7b11047554d538886110425484971f4d11662a884588c4b186c312482d8c9600f44168d5296572cac0b48a749f5b01b48a44fa58246024a7d0c057024e12ac04b4f9f80b200bc0de826f013120e6061812310713e7615189389f1b154444f836520813d9e2f086069a1b3d9c6864dfb8c8a37ea2adcf8d1d963af42488eae8ab31564702855d1d7115662ad85591c253e567ca8dc90a96375a7cac54f0a9a3a9a7c9c14f213d3e367c68ebf092a3ab27c6c4a7091e3ac2415c48710564f3a7c2c03d08ad36362ed8d8c984f01ac6134f81a14240bc8434cf1897605046784f7f80c645626fdc0371bf53db6031903e9e9f07048e54f4b8aae2fea7a2c87b213211be335846e9e3b017401681c301313c5e415889e9e2b1cfc2174f13809a4842788c14101793c3602c81bd1bbd3c06018908c9c8f44f404c477d8efa217a721c48b113d38ee90191569c73016c09191fe9c6704cc86b4e31a2da0d1231dc63b10d9386e0158129012d37ee27a84549bbf129490d4d9ba21a35f26c7c71f0af13636203945c9b0701b40218281017115ae2fd856a949f05c45274d7d8c7e122c8724d538a9619243804d4b8cf61a82698c33f04e609b47214d1182d24f6c8c64d098d9241ca67bc40b0bb64aca663c5e1082216c263dc18b20fe0ec49ee4b5b8c9a4272599c0390c9608c244ac06b008244e233ec7290cfa2254599828f1ce12cce394872f16b6225433e8c7b16660a247a884a31a112cce33e872916b622543978c7b1666338a653d061241931ee7a282891edd2da63ed920c912b1ca45ad8eab0e521cbc09e867d16b62254242848916d215dc75d4b698e521cbc09e867d16b622542518395198e0a847114895890a2da444a8fd10aee0e5471d4b6985423e0a5adc4851bf919f6242809d0cfa1a825aad38d04d2098c67b4b3586c20d8c6fd4b3389463e0a44ac8951a9612347df48958912125c69847dd92720eb449b451b852a146a398c02f26b11bee1718c7a8d7706fc2ad859a8a370b8c90743df89a6146a115c679216904f639487311d35027639887290ca6027409e86fb04563e542448f9284571c9431c86550ca61a747f583df112a1aec37d87290cfa027409e8f171632220c0a0834706920bec162822b09121f72115cfad1f8a0d8c11587d90fca32149bf8f449633126c2478fac91073edc2448fca8df704f444a809d0d3a194c34d87310cfa1ca42bb86fb26fe220c24d8f4a910738c47a283951f251bee35d88951fd61a740a083470df60d2235dc6bb027a0f7c04e86530caa1cc439287291e2e3aac2448f950fbb2cbc7e946bb8cfa1a7444a937f0d3615dc39887291e62388c1ca8f64827b1cbc3948f830e521cbc34e83df112a)) (q (ReplayFast.packedGroup 6 0x3ffc1014321986a00861f6830b0642234c2e880211eba0f0c22385f110ca3ff495293071189076e0ed93c480430fb4185832111a6174469a88bd0786006c01084fb1876047a27dc3ed06160c8446985d11a6a0f0c22384fb1a122312190c32107da0c2c69a896511f6174c2f888670f86111c31786290c42110c3198be123aa1dd496c80cb0d6249f44e5432186420f0a47dcf5d12ca23ec1f6830b1f6e271c364897318da219c3e193b702d225da4e3c3ed138d3ede1e18447260d23ee1f6830b0786111c47d8c6d10ca3ff4952930711d1259661583c312ca0c861968775064125961f6830b088e18bc3148621088618cc5f08fb70a66174c2f8877510ca219c8ea89771ffa1f0c065942312c93ede1f6830b1ef314cc7bbc5d31a11259695289649ea739bc77382ff1b6936160c58ce886430f0c20284470c52103c15c83590641273e0b081f8929f10048c645f78b0a000c4e743c387da0c2c2e985f70a3e4be431786210d820fb418583c31b0a253c785c7751859361615f9423120133fe6a7826504e63d4a67dccff1cb525868b983f28f531ea4785826319f50f8e6ba8e55059e3b7a1e1c3d307860f8c20387751297361405f43c392c20f8c2fb851f07da0c2c223862f0c52188422184450c660f0c61585d317c214742f1943d0bda21944338ffd0f864a9446292f31295351e20390c49a73416c82c4961880e40b21f1c3e312171dd492843e38bee4aac0a08621004a006c20383d3194230ac1f483e312c2242a30ec5ad09b117de1f6830b0bee18744abc52d1a7118764ab861d1d81255e35884470886434496c45f78c5e188422180130882255c3608d4709b617dc726824705263ddc7bc86d11ee93de62238f788bef18bc31086c112ae17da6a3c9571f6e110422184d918f2393431786210d8217de3ba8013088200847ef80f11a8e17dc6c84fb78e8218bc31086c10e7651824abc443088e145c07a84450a26179c4ab858507da0c2c2e992f71247149c4914f5d87da34d4185495787da0c2c69a8447088a110c28b939f088213641f6830b026a3f3c73d45f7859e255a1f6c4470886111440983ed0bee180428943ed888e204c221844507da17ec8d14f15892212ac69343ed888e17f46c68407102617d480d83ed1e29328e0458ca29e173c8c1338f5c97e316ac40949cf937a165447c49cb939e23a24cfc5d3133e269c479882d81ae1654416493f82162fc230ec62f2695141e057814a888f141c2ef84470d860c2c2e9858520e1141e314862f0d9e141c22184450a2a0c640878c4b2036176c785830a8a0f18a431786cf088e1884221801b0026110428389cb0c0214d42fd901b07ce312c98f87650c3a026c195893e9d6f05a49db493fa63224fa4e5c30b1e16147c3618539138f3adc18543cf88020f3a223c6c30c5e18a4367820f10260c2c3b788af0faa206c63688130616110c22389230402061463589cb138e2fb62e78bec9f5331b44db4f0b9a6a3b663618eb78ba641ca753c52720e534d62938d349c3f174c6874e11a8ca508a6cbc5271fc134ae24c8d288f7b46340b487bc93c3211c43547cd8b1e1f3461f49dd9e16219a4c4d0392319253e4c48c89129d273e15f89648f9b1f342f645f98886111c2d285e50bf126d62258e9e878716b4817430b878626d41fd830b13ba175c4a3d27f03f1242e01280130301237e893942287871dd40fa890b128e237c3ba83c291bf0d5446f490b8eea242c1e3826108060d5431092d511be02fc1f4833b12c31c344b0490b804a004c485817b078e0c2c1db8dc69383104437f430b861634aa1e1c33d078602fa4cac70d08160e22185ce1f132a16942d689e11382277418581d91b2e427c708844b139d38462208e9f028239d26cbc44308821cec3978e110aa2380c74e85611d510c2e4ca85ad1382110c220830b1d3a334424c829b1d450c2e4ca85ad138227742a88d970e1a0c2a6cbc4430882337c6cb8eb69c23110c2208e111d4e3adc24585611db21cbc7754e1f93ba05c446f4d97891a3a9a6c5c77501e5265600189c102c227740b88995079a362a6cac5e51c3d362e46f8d53815e07b26a4d01f03f1351e7db84f51b21350e1e58233071534ee81c85f29a73149c4db4d358a66234a695c9dd02d2242a67fcce304ca39c2676c1850e2615fa628ced31d5615346ed475fa7261d7a5f5cbeb088611042f785f10a3e1364627cfcf28792fb62c385ee97d750f42f74b5b8a5217c2597c185040123463898bee905b05a4a33475791a2204c4da899f0a4e269c2e680130882008459789ad0bd6219c3e18b5b0eae20b446680eb276e035c6c585511b292d6e2e68813136a23444cf85270bd621944d3853f002611040108fbf108213b46cb882d01d52cbe4688813136a267c29385cd0b6e110c22385790e261db44ebd06f0bd5234640989b5133e149c4d38003133617342db8443088e16542c388f3135a387c2bd891b116f0614674482d8006266c29b8ebc9027000c45b89b7116e000c41688d10bbe004c01080d701d62fe440948b78bb61812416c5df0c5e18a422184450a7214547e285fc8d4b176c222844703de1a92409c5db20351a8e20892288bf306842bd455b878a42fa001c55b0d46000c409882d088617e42508eb0905b110424484951d45204e314862108820f7c40984891ce9) (ReplayFast.packedGroup 6 0x87447e898b137206ac49280cd13460eec94480b711aa0234874873f199d06ae4e988fd0032008c2ed81ff031a06ac94489b911fa004400c80b711aa023465e47bd8b2e1ef26b4c773250514d62ef85350c051e163c292b49acb00440118223043a05ec1c24d339a6639ca6b1c21f043a358c6b282631ad1369e07d8da69c4f101c8124de79cfe36fe1678e449a67087c10e8de71cb9349e06a8930874f0d341d349618b761aba450c8a11986389c0e18dbe9143228465a81bd1bd922860dc81b71a3511ce0638a50886f11cc77c8d33086e349a00ac015001603aa066c4110bc24e9c66388a103de101c938926f019a25827e1d34f04013efe2ec80d728653ef608691509f6f104c08582089f534dc428b81850d864c827c2c44b1d551ece1429372825b1ecc0964f5d8a8606942be4f39a1ee003c8494e3388ea31aa185c2b9063e408c18582ee9c030f340f34d4987f635241e14d35a0020802682c49f120933c61cc83951e5d33b671083971c2d244e1b08912814b02a4052802688af228c87a4037806e115a654c63f00b609b491a8dde80070324023800298a3059c4c14c4f88161c34a084707881a1c1c86587650d7a18da0c1c6830eca1a9c0c14c218c9a15347c24bf180ae00ac7d24bef9d8e36d40938ce097d7173c2f74be78a7e15925f0c40726992f6e3438be69687012c65484650cba1d9a001c003200d2cfe0018f389503000c8984a7f8006308253ec00322fd275e00193b49397000c9f949c7800634124dfc00322a926f600190de8223000c08849b7800646724d6c0032611269e00192a2933f000c86041838006060a31bc0030c6d009e00180269337127c9e749898cda016c320826f005e262404c83b1237248ca4c4c641222d25e61758e3292ef016c91d8730826f04dc9864973824e429a4b6c077040e41424b2c27d2075255e1498cf0927f4d8c917492b808a117a494c02f00b20262491c15503a20104604491f876a470248dc06d051e452a489c1b914ca06645534905991e42a470d473180b61cc2480c13b223123ee14e8f1091a30d8c4c148cd87f6174c314d27f03f518760b481f68bfb14cc83e45f988fa459a223c22705a911167008ccf036e371a221c1671b82375c1b18dc6888311042218b410b1e2cfa221c5950b162d0a220ca7d1502161c53f401ba3d2006a185c0030cb64cb2010c00f21f1006e5e28bc70b162aca009cc9d28462b0a001c5fd0616476400980030b5a006c43285fd0616111c2218445088217bc2f8851f09b24e7c62740038036219400185fd1f520c2a00dc003004217f41858013088640047fe876d0e26006c1008185275e174c1fd85f9137e157484045f98bfa0c2c01085d30886004c7fe876d0e26400400d8201030a4ebc2d6862910ce21c43e188251fe60f0c0b091ae891f0854326803d255d006e7fe848f0bf2123c0098003123e16b47fe88d10ed9000e00980030b4a16142fe830b0c3a23342f98865004217f41858c630035233624285fd12ae0c2a3abc3f7254d187600185850bfa0c2c24789291256173c40945f9a4b224aa247c48f0bfa0c2a247c447088a110c2f385130a3e174c6878021891e004c01080af0886110429b861c80430084009899b000616942d5830b134e26b429685a90869123e247830b0042269c2e788cd002617e44d685a50ead17e601089a70bf24e5448d45f98042004c2fc89ad091e0c2c2e788f38b0e204e2f785a9a74a2192247c0130042204c2d4848f13351d5e01085330be221947fe84430eae23cc62a8eaf2036178c4d685e712361db42b082d891e7008400988f3123617e44d68587134d23ce0108447088640047fe820304021db407a81850aba1c4c8b389ac8bfb2fc4009c0130616204c7e180130616111c2fe40258d9241c200dc5d30bde41e41e140138042006c00988cd1a6a267a009c025002605ec22088d30b0a23cc4808f950b0e31443918bef120923ce2e988f311f321c44128fee91e716547e585f091d314cc2f948d387f6174c84048c58216104c45ec2b9065e0c92352c3f70d491f368008ffd040233b43b646a587761072319c16927d518be209924c8bef14b41f6c9d725490a6e2f2893e8037006c0108443004a004c220817b07da23cc4d381691b92372c245829b1ba10fb61fd83ed0036000c18585d30b0a42021f6c48f0037009400d83ed0616204c2d3859d11f226fc352891f0356063461b8fdb1c290fb601083ed13363f4c010891b11e6111c22184450a6e4e7c28b89ad23b203d42c792f687db110c22285f707da23e448f862f0a3e26dc2e88c6d0f9a21944df85e325e918be48f88f9088e110c012801b088a144c28b85e3021e06ac4df896d031a4da21f6c443088e14dc28b810f01ea11149cf91d90c5221948008ffd04060fb22fbc5e70bed18a62f7858517d517de0f78fd311f2406c2e683fb0bee26f44c485ee8bfb147c2fe43c387f61072190c26f17b500861e1802106764aac19044fb81ea4e8a1f6d2a512250c8627d862907da0c2c19085f110ca3ff401083c3088e18bc9529273122518be27d862907da0c2c2f888651ffa18cc952862e8c6713ec31483ed061630ec1e1462fa002110c22288e925ea30fc2f189788c530fb42e9830a8c43158473b44fb87da0c2c29380210886111c28f8517021e03d4190892312e6))) (q (q (ReplayFast.packedGroup 6 0x24d62039025024206c48e780110032441c1bf8431085e2fdc5f1829d126a499c486493b87f651ba48bc3f70bf923963e1886718d9236e1ff8c1891b30ebc1d9898088af11d422b48d18d9225a22cfc59f2502068498185050afd233e194834482ff33dc0bf47cd8a663422212c5331c3d047e2128415084a18c431590b70026047c1f0801100320cac18a88d1117e232445d8633119e31049ca9195103a1f3446c48d1802200644688939122e18cc4678533272a46544d48475289e16fc674818518d52346468890d1882208c40d8c6d12412346111821d11a20eac1d992c10fb92346210881d1046400440d91130a6617c42f985850ba223443e689c891a3233c49d47cd88ea1f3208fc92d1362236c063899107ee0eb420f88e5103a400488989df0bc6169408f832b062a251463788cf08ea16fa08fc8db125a006400f8347023e25f41ea8da68cfb006400f811f043e244445d892d0a6636b473282ff1d8504fe8ef80fb2041004e318862b216e0f84110821d06720cbc33e88d105ee04ec09f87730025263649c894511c22502009c3e1043e0874009898d19ca1ce48be8766931b24cc4a289411676250e3648ea68027087c0088023043a1d0c39a93e703021d7c009894293173b7c76186d71dad261610f821d1cd639541338ed691a3234419784250829260e0eb81e10af925d61fd85d903f1243e4be897111c3149c70f48d185d61ac433e832f067218c431590b711a2147c0a0927d0c6624ca468d1510c56006401181450a2e23440d780af090523460088019034211d405d467d86720f8409a81330442087417b80f5021a19f42e98633121a377429389408c67087c10e863286870d0c3b7467d843e08743aa929d128a18ce19f87430ebd13ee110822318b60fca151c81d20023ff4475417984c2188c10f8011003208740bc83d50e0a409c151869f0c66118c468838b03a244ec27d8729027a19f47828f871ede48fc7c148d1843e1cd43928f311eca0e5c7c4463382f20f54813869f0546098410e890f11a2058431989630e522452319c8e10c6607643a6490f8e6a3a1a468c17907aa409c34f821d121e1ca409e867d1e0a23447c3490f82f20f54151821f1b8a074427d4179921e05e24b1c7450e82409a0bcc023002205e42a48dc4922b39147418e851cf6371432586e70a9e0da48598bf4857f1f0c15f490f8796102c6b249079bce35cc6df8d6691fb0fec8af93aa91d7080c9fd876e909b087c1108413109923964c88907125a0fdc8e048e38b2a2faa2a4c8e30a9223f2471c16902ce262a470cf65043e388c1ca8f308c67087409e867d13062cd4782436d86ce0db41f08223043a0f1c96044fb89f618cc6768e188c670e846788f2289f73d8c6788e2086db0d9c208836d081e244448788e5122a13ec486802300324aac0d488e10762087c1e88f23204e38647b083a10e4a3d8a27dc21f043a093c1138ef086db23941b3840f09f62524955840f12c6239c0c5836d0f9e08021b6c3b1069a0ff4400816706d913ee27d8775251605fc3e187750c66264446ad42313b118ce3e188d50c664b8c4c546338b9e238c31988ea89f7087c45487cf04061dbc36184fa92b3062c70a494d869a433a492c7c924ad239637c87750022007c1b383e10ec603c42e6840f0822235401180110302239448a898501c251343e09001251641fc47548e587fa23944ba89c3056250e2472c8e312e205c40708d5a91c70d341fe82b1101e1f04a1148d586ce10444a6890f12b2508c3e0900120fe4a2c47243678442088c2038366918f004401181dd02f12136085831e88870884111840506cf312c1f941b183de10447134013802606c41b3844307aa15260b888ea8887004c0d883670c46087c008821d05521a7c23188d51f2a110c2a48e970aa23a222a4c17f043e0d844758991130607b40f185d70a5a16940c2898d0a7e17b4432884d0ace2f9c1cb848d1cc1110e72b85511c910d9e10f821d08861d7c10e821f067e1d1c1b38e570a9e393a1b3c21f06ce39b41328cde888705c449b4367843e08741b4854f126e0cfc3a38e6704ca335a0d8c21f043a37046e18dd7124a06c4471893706c60d9ca118dc70f864ad446341b1843a087c6e18dc11bae06c41d5836305520e5c4758dd90e5e07b20d8cdd7043a37046e383d507a223ac477836722be508a009c21f02d2370c0b489a30886087c10e8cab00260eac0d882a90e5e0e5c6ec401382d2375c10e8dc11346110c0da817f1b8e0f444dc85950a9226444d8801306ce457a4dcc1691b8e26e46e7444382d205fc10e8945126e1654820844313731d146ed49a3843a249410f8dc2924b37041328caa91eb006401181ae91ab08746688cab21d2337c2a8898a919f18ac311821f0022006410e80b90d420cfe698833f1cd209947284461a0d21182463c3d507a624e2382c0ad05450e9e38d83a682ff05fc0d5c77324ed05fe94c86230022169c23180230b5605fc00c821d016e441c0d588f518a2233c6e48d571956370406b80d501162f7a0d5d2990b56008c2d38011003202dc0d5862b0b3a120c311846302fe087438288eb02e2231a382c21d0e0a05ac463c8c71b9612346e448c7996632c4656848b196e1d1c39d8caf06c632ea382c8c7011a1c120d5d2990046167400885ab02fe169c3b985db0032) (ReplayFast.packedGroup 6 0x46147738311122b3a641388e59182a1b447704311a30a3b9c335891500823764413882921320b0c6da831122e124568de91c9036a077470991cb0a9a3762488c66b04c2099c1358e591d32010c60a829723923b847758e130a96454c8e58837037640f46ec8dfb06fa35e417191c691df12ec76388d91cde099c72c8c1511cf1b5c77048d9a30a235636a8ee6919b09c472c48c7918e23263358d7d05f221ec6ec909907c6454c70948c7853a0a4c1438e991cb239bc1ca91e11936384c6ec892310f9230e48283211af222ee0018dd8917301c403a8558916707140df8dd90006384a443c365038629d242dc00f001606ba3fbc85b222a227a3f3c04323e119ee33d936085ff0bfc71c87e719091f761e689948e0b0eb46a4470387f6207440f90010f8608040dd81f88dd309d490f461d8bae187222cc03b08b119ce13a8f0c89f71274843445391b21f7207fc40b01fd0f8e0208c26873b17947ae439b89aa246a145c28b1f590e462488f7e86ff0da4599430585fe0e4217ec03b08a5077e1fe81de85af41ac9fe42cd88264fba000c26f00010b2e1d58ef2858f088c4e340b19896088411180b12691006600880190046007ca1987970ba64f52151c2a3083905460c2834d28510316318862b016242dc06240e3815e13ea062c0b106fe08747748e55018a261413187431d29031608f80b11dd2004c0628cdd027635d40a08ec3058e04d46d980c3043a395401a837f00c20e7416680e907c2084c11182fd060a1d5477280e305960b5c20f880f103e19cc374835d0f861f7c3f088850e06175c0fc816102a20e34459878881c700d40714305843a0f8c49882a113150b1e318862307350316774811f0162004c008801f110e047c0588ee9002606c4062895108020b5a062c11f01620dfc10e8e551dd2004c062826505fa0b1c16640c5843a395401780b106fe0994774839d023e004c07486310c4636cc09c81331d8635d418280c5073713cc3824305816236cc18a82cd0fee06c41828969058f0e6c1fd880e818b0b1c06280e381c642521cdc21d1caa00bc058837f04ca3ba41ce82cd0fee047c00983dd07b2107c4108793073636cc1828315026625246ba82cf0ce61b6c3ec87e518190e6e008801f0736221e0788d74873703d403f8ee9043a39541ce811f01a6051428f839a873b191c325839d1dbd0bf616382fd12620ccc4a4439b843a395401782651dd219cc1cd86e08ce708b41178edf06ba0e763aa8ee487371f843cf915d073a0e6c24284991dce383c2bb8eb485af02c4166811f1dd2004c10e8e5503620f844a882d70eaa3b9445c8e950ce624e419989690562203c1ae83cb130119ce3a1898485af047c0588ee9002606c44a888bb1dbd0b3608f8ee90026087472a837f03620f843f8881d110e19cc166841f12a20b5c45dc6b913390b5e10e8e551dd203a476f86db05ae1b7c3aa826701a600d428f8ee5127222e474a829d19ba051402d84ab01ea48ec04b48b9844608741d58363070e2602166c21d1caa06c4318862307f6254416687058d823b7a339c887103a0f6c20f895105620b244b486db0666099c49c437f8c6218ac10f90b71cd503fe111821d258102c6743837f07c206c408f86310c5602c442686cf01fe39cc45c8673126503fe0bc80ff0e1a1f7207fc223043a0eac0bc83870fb902c6743837f036203fc49c80b10ce7087c10e87430e721d1439683cb122a231c15340b1836224e408f8f9d0e0a02c40bf896311de265c4d885991cf503fe10f8e5d06fe047c45d80ff0ce6230c0bc89329187087c08783230d860e54990467382f2243207fc8bb043e39741bf811f01d2108440e8ffd1186244408786731b4a018407f48c382fe108440f87c3103a3ff48008e731d0e22ec1bf821f043a1ce43a2872d122a05847f988eb12f922ee17d86310c561b3c45cc6c91d011e5e2ec943289f700440118223043a05ec6ed8c250a910dfe743821d043e0dfc6994443843e08741bfc743212d06c63ba84070442088c0d88c6107e506c610f821d036239c472d82631d0e108c74d41b1823e49ac318862b0d9e06c41bf43a182fe25121bfcee90d9200640118911126649440d4895911cd0d2610f8e7083ef148c4da411f81d207dc46483fb043e0dfc20f881d20023ff49f884431176080c100876d254a03d4461832320fe318c1d088b91cbe0f541a48e710ee6047a221c0e908264a94461437f81d207dc46483fb083e20747fe93f106fe230c36484fb1d0210341a2437f843e0884916820f117507de3ba80e9080e18c43158221044631841f9840f11861b3c3648ee8824b404495240e98886083c074837f119a03a41bf80d712420fec70f841f024a490a074c0e903ee035c4ce41f781d20dfc29992fb12a210342e985f110ce1f0c111821d03f607dc1ff8161184a260233ed1df0a661e5a221c37f01d214cc2e98e1f0f9a25a21bfc17f01d226c41fd80c71322107c40f87c311a903ee1fc907c81d303ec221836d06620484008801f01d2101c207902517f2349c3ba837e8887103c196844281f706c40bf80fb12fa4dec49640fb836205fc09086310c561b3c4d480fb0cfa147c7bb40fb836224d44d48121239e03ec98b8db69353087c48885d30a6633a4618818b07420e6447383d31cbd24d63ba89349347312460782ff18b5)) (q (ReplayFast.packedGroup 6 0x2594737866d192e1e7c43f8b0922223bac77086478eaa3bba2c0cdd91da204dc67080631db612b402e85811d3209d4307d0bd1e3916060318edb0cd63764768813719c20714256802d1d0a317c2c08e5900a215bc775863d0a9e21b48e6826d1c2639bc03b88768b03071460841379da204dc72c85811d72018c76d866b0c1e19047428dd90c8e1c3c74c885d107a21fc34a82671cde461477386d50da23b1c9a88ee090bb018c76d866b008a3a148a98e1323ce472426381351d8e0e446da470f84e2470a323c261053a191a2c0ced1026e39643078e8500c63b6c6ec858104c20a1c14e8e6f238a3a622c0ced1026e39646ec80631db63a14022860f096a217443a8e9904e20d84594874f0e1e160243ac06f017204ec6bc81351b6a030c05d8641007208548f38e13029e017c43a82671cde46149ab888d2336260a43ac93d0efe40ec43e92331cdd217603781410a0602e47738261053a199c323d1c31d31183e0318edb092a129c75c8ec726a2140c77084c98da23b9a09bced11d0a018c76d8137092a129c75c89571d8d04de76881371d7212d483241379d0a305477080631db604dc17fc6d71d8d04de0318edb0cd619847428293224635e40228dd9098e050409b8d83017236d4737806b042e45a4709407da17239ba03ac4ab0a0a3b1a031ce8500ea194c6ec8063099201f417f8ce1180a45da17fcdd900ea018c03e8ec71b6a0bfc307864722f6132432986a08ce347d477346478cfe1d1c74c8269261e39ba307c0630992376403a8db500fa3b1c17f8741005a01fc329860f1d721d1c87e8c290e763a640f18eeb185a221a307c2290cca1a8217fc127005a015c130829f052a0a2474c8e591cde239c1b080930f360e548308e13045e43f43078eb90453124c4b9407d899236d490a87471af23a64019807d19c2239c17f8261052a0a2472c836104510bfe90a8d790ca6324c6a588750d023b9c75c8e6f04d20bfa03ec6532145018e03a8db50ca63764768807d19c2301402284cd0542217475c8ee70876018c33884b3242a2ffc0a08d791cde02e401980c3042e01ac7098559029e46fa259cc050ca613348bb407d9da201d46da8dd900fe015c01681c500fa22e4130829f052a0a2474c81ed1cb20d841148ec717de12a404a837b0f363ae483084b3045e27bc3238959028908a67378db500ae48546bc8fa50f361e6483087e5045208bc11682c50c1e3b8412993331ea522e66da8653117248542628d4b10ea35e47738eb9092e47da45ccdb500fe3b1c5f784a906f621d475c437b80ae02543cc9099217247d4737911b1dcd01f66ec8ed1038a00b403a8db500ae01fc005807d1c2601e403b8eb91cde125c33c837b11722fbc88f48b98ca648542628d4b1af247dc773437b892e00b402b8261053e0a548ab89731d3239643cd8ec720c248545ee8c951af20b3c770407d9bb23b440e2802d00ea01fc0c281e500fa0a7c1448e99072a39ba03ec07f1da20dec72c886f1cde01f4132867f096629e464984a91d8d21be6da805700fe1a0403d8c931d7215645f7849722810dee03f8ed11b6a146c6bc8123132201f42bf85590d0227d4649814480eb3764437800b00e201a403a80731c26338475c8e6f036e00b41bd8e591d0a0a548f190e713163b4445c8497132e4294115486f90de3b444c5c7411ddd21be4378e5913223ae42878e6f00a237644c58ce1005a071424b8e85052a478c8739203132f016c62f908f012a3a640909015234d2646259906493171964742486f9bb221bc7378977901a3a12437ce850cb233844378eb9096621e428885051dce3b1c3698ee118520a7c74c8977072a12a448a8e1290df00e432980071d8e131422e40078cf23a1432c8ce104ca001c249923686f73a1432c8ce104ca00bc329800b00e201d47098eb919223b442648462800f3a1418c8edb0cb233841bd829f1d32001c242849309523ae476888790ae22612003c3191db63a1432c8ce106f60a7c74c88e704ca00bc02d80990f361e64830920d1dd6001c6ec921309662602003c3191db63a141bd829f1d321964670802f00b6099447380990f3a001c3cd906106c2325411782c50c1e21bc17d8e309303461c75c49779d0a1964670802f04ca016c47380990f324264329855704563ae4259845c91cf07240e18ed1224237621bdce8506323b6c32c8ce10ca6239c1bd84b309923ae44bb8c071bb125de74283191db6196467082651da2016c71d437b86323b6c742865919c209944738653141e04a41bd8d7891cf124c2548eb91da243f43a38e1310c30e5474c465980d204d415091b086333a1418c8d79019204cc64588e6863303d418c8ce1095604a436a89768633099c33686411d0a01a409a80450cb23ae436a84911dce0c644c5898110c23a641ca91c31c2637640aa878693033ae42488e850166260474c918f1ddd262e0228e85017202dc14e89811d3126161ca8e129303099c33689808cb30114742813500d2099c3368511096a3b9c05c80b70da60a747708e990cb2428c76884a71303470c1ca8dd903a2384a4bec5051d71258e2888db492b345d477049458e8e3a6249ac5031dcd24b690689238e763baa48dc923106e3d2c11549158ae23b42488c27519c123be8c289151dcd0c4676882610d22121475488ef1d72135c0a089111cde) (q (ReplayFast.packedGroup 6 0xe447098db507c604d47424051805e39640038ce100c6131c763802b1d72014443d9099072236d418c8e6f050e3a12028c261005e39643208063090a00ac8728eb8805f00b405d8063090a00ac75c866b000e33842658ed1005e384c8a9883d10fe131c763885f0dae098477087b71d0900be330800719c2018c242802b1d7219ac016804f18be055403581d120da03040178e6f050202d41238249070204844cf837507e625b48b88db505f644ca017c00719c2018c016815503a21f8c775863d00d612140158eb90f0e098413580511d3100ae0038ce1096a018a003c129005a00ac76d8653009e001c6008eb8800f00bc016802b1db64484768807f092e001c130826504de3a147378e99101a1a041468db51926384c5f781bf10de0dea003c02d00563b6c8908ed1092e0174233802f000e384c2ac81bf1c8d001e0038e6f005a00ac76d91211da2125c017807f051a01dc74c81c900ea3bac90984c512ee36d45f7837b1d09001e016802b1db6194c02780071d8e13142314007805e00b40158edb22423b4464886791c2608a46da8071000d01d6325802f21160d8c137922a805700b4031848500ea39bc09b8eb90cd631f4775802b09863b4490e8e5904e6304442f81c9037e21ec74c8e13213201dc99b912a80573b1c09480751cde04dc75c866b04e600bc1148db500e600aa03ac0750f3e21fc1368063090a00b463e8eeb0c7a48ca03ac05b04da018c242807f005a01d472c873103a6130c2578ed11d7231f43be8eea83a73b1c18c8bee80eb074c03a802c83a7018c2428e99131204a690e8e5880573a14016804f18be00ac13a82731d3221dc72c402b826e3ae4335821f00c612140168c5f03a63b9c3438313113a22e413e8e991cb200ac0178ed109863b1c1148db50c1e04840948d790006083412f90d88c1f00bc98841d3826e3ae4335821f00c61214016804f18be183c768802b1d320a1443b8e590c7635e40e98e13037e454c852892883a7087c016804f02aa074c12b82fb022220e46da463b8c1e3b440318485005a31f4775885f182221ec4599099058636d2307c06309862562015c02d0392304472c866104fa448c4e88d791dc200ac31d413780c612bc763813711a917260018d78826f21b474240bb98fa3baa03ac05105223a12031d075005901463308f12805b01d475c813700a2384c05d802d1d323a140318edb1bb21ba41ca8ce11cde01148c28c1709633b9c0a08958826f01d475c802d1d3204dc0318edb1bb212142658ce104ea01743074051805a3a640318edb017612c446680508177018c76d86410175014603a8eb9005a3a6409b80631db637642588e5911361f843cf80511dd6442467084991e3901460168e9900c63b6c6ec84b11cb2226c830887d00ea3ae402881371d0a1ba45848ce109220114849858182823b1a258c0751d7200b474c81371d0a018c76d8dd90dd23384149916e80eb04dc25880750177419472c4075826e12c40168e991d0a018c76d807519c2011405d8e13072a15be737822d8d1a0a1c9bf40bba126514c0a0868511aa3b1a03ac051005a3a640318edb00ea39bc116898880eb00b474c8dd900fe018c76d889b0fc21e7c13881370962317c63f888d1c263e7c64f807502422fbc27e856b0a75014674280631db619ac33686671d7221d4737402d9d0a018c76d802d009719ac4738eb8805b04dc74280631db6376462f804b1cde0a142b78ce1017600b472c80510cc2259443b91231d7201cc03b8d79093236d47098bdb024606dc33840bb9d0a012c7378285026e15bc67080631db609cc05d456f808a132c0f091f0817704dc05d873f1dd502ee742804b1cde0a1409b80631db602ec2b78ce1008a16022b7c2850932094e81d8eb8817737645fa906110fa018c8d68eda8097018c76d8dd9042e15bc72c826704a602ec670805b0b92012c6bc885d1dd62fd43ec87e10f3e386c8ae8ec71b6a461c4be485d8e7e04da2e4c56f1cb2018c76d826704a619046ec85c91dd6419c5fa45c98cba119205dcdd9007204dc74280450996442414e917903c245bc05d8901127a3bac6da8e1300aa35e45fa80c31f25094e2b78e59026e3a140318edb045a3384022829d0b0108b624280631db6099c126805b093212ac75c8ec70b92012c2818d79045a1f643f2885d04a508b609b822d17e63b822e4c5c91dc225cc16792211af125ce0318edb04ce376401c824d10ae1f643f282530a0621762828f528adf15bc24290648b0312140f080bb1e2201bc76384911d7115be330813700c63b6c2b7826d214633822b7ce8500a21984148824718be09248d38c731dc2448c6bc856f1dd604dc0318edb1bb2160467084cb03c23c4417f45818c7a016c019869510f621fc3f2879f04a6026404b915d05f606d40db81211b6a384c103916a826f3a140318edb1bb23b4409b8ce1095a160475c885d1d32239c4b98e5900a215bc4b28eeb1cde18f413690d492e7018c76d8e850b023ae442e8e9911ce3b4409b8ce1095a3764320827312e6435473749739d0a160475c885d22c23a624acc6d51d8d239e33686671cde3b9c03d88b9850a227242ec5811d72018c76d8ed1026e33842568e851bb209d442e8e591312470c737866710eb3b9c436c313208d21760318edb1da204dc67082750b023ae42568e851bb2) (ReplayFast.packedGroup 6 0x1f60158ce1005e018c75c805d000239bc0038ea9052e01f201bc0371af102560158ce1000239bc01780631d7201740038ea900ea3764028807d9e2e3baa03ace99000239bc0158ce1005e018c75c867900ba001c75492251dd6152c7a78bfb1c25018e32a867f268d017601780071d5212144c58ed109123ae433f805d2472396202ec02f005633840038ea913163b442448eb909363b1c6058d79090a19fc8828ee109ea0b3c742814107be46dc32880411dd63e546ec8369050500be015802e805b001c754803d000239bc131802b19c201bc87e914b0e76384c6ec8eeb0372053c2a891b28057018c0008e6f00b6001c754803104d200b401587e90f3e20f484780991da206f470990fd017500ae0008e6f04d2016c0038ea9006200ac41488330f42423c04c8ed1037a384c87e8980805700047378985000239bc02d8269000e3aa403a802b1d72024c02e8e5921fa3b446408eeb00fa376449f86451dc23a14172913e80fb489414a8e8480eb00ac75c805d1cb2000473780071d52141476383951d0a384c14a851b21fa35e476884f11bf6464477089d11bb100ae02e8e59043a0004737826900b6001c7548031072a321470982fb00ea20fc3d0908f0056026404b8ed11bb206d4090804d02aa01f44de916a80fb017472c80011cde09a402d807f17de024c267867b1d0901d6000807c80bb0004737826900b6001c75480310c9a00b41908dd900ba1e6c3cc903d20c242645f2822f241a0b141ab835f00ea3b1c04a8505017742e475c40959dd6194416280071d52321c60190990fca0004737864d042e10e4049809b1dc20b2435a85031d7219e411588730a7e206437540939cde3b9c7a9920480eb001c75480011cde3a1402d8031120a266c6bc8ee1008e44fc4bc8ee7215636d202ec0011cde001c754802d04d200c48478f9f1da2384c87e8eb9000239bc8ee892c805b000473780071d5212342518eb91da243f44c2400180020a24742402b891a3c72000c681000e3aa40158dd923ca33840008e591d0a20346da8057005a3a64190826f090a123425186a11d723b44328940100f63baca1b8886805b000472c802d23ca33840158dd9051a08343a3873d1c2620bc7688eeb029e1ee40b940019d0a00048f28ce1101a146c6da81231af10006000802d23ca33840038ea90056376401d86811d0a20346da805700ba1e6c3ce903d20c2413c1068e9900ea39649b08485099e12e47688eb90a9a1aec8fa8e1327063b9a03ac26f158101760038ea9012a024c24284a326c23b4472c874704de3a62000c0011d0901662d681ec800300ac6ec80071d5247946708ec7093e017402c8e9900023964016803b101a146c6da8d7900ae030c27880950f3640f422a861305f901764bb8bee80b34794670828d1c2601640038ea9093e00b40158dd9007602543cd903d113e074a016d1e519c200ac6ec81c3036e3a641468e1280571a04015937f19c100ae0168ec7000e3aa403f8031093e00ac709805900ba396414c850f244a3a640398eeb037a2fbc32480950f3640f422a84ef09e23b842e18d7880bb00ac709802d1d8e0174031c1371d3101760038ea9093e00c41298074805700b47638681043e0554146807704b63a6428782fb00c6396402e8eb921fa3b440e4802b000e3aa424f803100ae049c68280991af21e6402387a5228e009a02ec0770a1e39641468e990d02096c0318155000e3aa40168ec7093e00c403f821f08ce017468288c31af236d45f780470252025c26c879b03aa3022016c02d0d02001c754822919c200c405d8485099e12e47688eb90ab20174146807704b63a6403181c901321e6484c8e85101a446c6da82c31dcd02ee1148ce1005a155c34080071d52223475c848d01763b4439d8eeb0492384c06080071d5200c44a282539f3e09bc5b442498d0202ec768873b1dd608a467080071d5200b42ab888d1d721234882828d00ee096c3a08e990a1e018c72c8363185a2ca205dc22919c2001c754802d0aae223475c848d0d024414770821f0ab20a3403b825b1d32143c05d8063039239646da905f0b9108a601685570736134c8c18ed1112a1562106c0071d521d1c39e8ed119023baa0e9c73d1dd500b601681378e863bba094cec7024e03d40038ea9093e01fc507814b18ea0c4c77086d31dcd00b64bb8db5005a4794670868101760962060ce5926c23a1205dce9900c6094c34080071d5200c42468e8506264d8477386a11cb20b0c3288837194e3baa016d1e519c23a64242802d1d7212f403d91fb1da2143c0318e59000e3aa491f80759dd6014639a8eee805b1a0412c89771d3247946708063090a0144016406398be09bc72c8e85009a478c873830f06ea405a028d1e519c201742428e99000e3aa42678ed108da20dc41f903d0f4232048458eeb244a3962016cce100ba001c754803117de44f404b402b92ee36d2003c00719c200ac76d802d1cde1a04147937e805b00b40158edb000e33842668051112a384c742865909663c440ee886080a300ac76d8007005f33841508e848057001c6708063098e00ac03a8e85005e4744737402f80c6014441e887f005e3964320848504ce48ca03ac02f1cb2001c6708063098e3b1c742831911b239ba028c051000e338403184c71d8e132c768848500563ae4335802d22a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f46c7403d999a1d0c743403b84aa37a201bd03b1ee100c619682b9059900be3b9918a805b017c0618782800f00bc74c802d000e3aa40008edb09163ae42508ed1094a338401881d91c260e54737822d1d0900c60178e99005a12140038ea900023b6c24e8ec709163ae42528ce100de12847688e85045a050473780b7001e0e547098571035d00be0008edb000e3aa401684a519c2127476384a11da212140f088fb1d0900b60038ea900023b6c31f803b005e3384018804b1d8e00dc74c802d0f361e7c81e9061112621fc78088a71dc235e477787551dd648345848e590c2a1bf41aa824a805b0004003802f005a012c26d8ec719c23b6c028803d11a90146000802d000e00bc02584db09c2338401b8e991d523b6c3398e130ae200c401d8ec71f4236d404c8e1b036a070c6bc88f5117500de000802d000e00bc02584db1d8e3a147548ce1006200ec76d805b006e21f443f903d0f3e1e342958096806f00040038e85006e3aa401d8eff1db5012e0178ce10076001c75480011db618fc02587990f3e426443f846f00b9012e0178ce1007600b40008edb000e3aa402584b70a0a11d423c8ed11b6a015c82e8ddf1bb206d40df80831c25012e0038ea9005e338401d800100c23b6a01ec05712c500be74280011db600bc77082ff007600b40008edb000e012c754402f982a39640288ee7230a39bc01780011db619b40038ea9007a00ec01686471dd63e0476884bf017501460008edb000e3aa401d802d0daa3b1c025c4d1028212ec76888c71d7100ee01680011db6001c0258ee100a23b9c01d8ce10daa3a1476384d1062100ee01d8e6f04c2000476d8c5f04ea09cc7428e9900c6396201dc0011db609b41338ce100763962028c0011db63a140288e6f04da099c6708c151cb10146742826100023b6c62f805100c6461472c827319c1012e742802d000e000476d804b1cde09b4670831109a20bfa025c0011db6012c72c827319c24614264404b84c2000476d804b113a1322028c0011db63a644778910809709840008edb000e3aa462f800b00e601b403d8db519c23ae413a8e9900960b8c6bc8bdb00a237ea025c2e10486091c1b8861b06120962016c02d19c2012c62f826100023b6c74282751d3209b473782731cb2018c77086d117b63b9a031c65b05ca31cc122800b06f247f2025c0071d52000476d863f0096019c75c80630d2a239c742406380ce3ae40038ea9005a338401880011db621fc3cf807500c63b1a03ac02d19c221ec3f280671d72012c742805b0a0a140c8b0809280cf001c754802d19c200049498eda809700b467080011db6001c754804b00ce01869498eb88097018476380071d5200b4670803100023b6c31f879b0f321e7c81e87e510fe423491986951dc239bc3338ee71d0a1a9c02593c080cf018476380071d5200b4670803100023b6c031cfa11b6a144446a40619d32001c754802d19c2000476d806110f621fc7a287e51d721e7c3398e130a0614146da80571bbe024c0e48915111901860038ea900023b6c31f90e500bb1a5475c80011db6199c49a405b80b64584737404b80023b6c17d8313181a39ba01bc00100963b6a016ce8500c200dc75c802d1cde0a1c9858d7900ba3b440008edb000e3aa446490570b0101760008edb005a39bc01b8eb900ba3964143866b00da452c6ec80630e1e3a62031c02d1cde4614143803703c245e4788851680c300b473780011db609840308e5904e23a1474c91851dce018c76881e11e222562031c02d1cde000476d80611cb209c474c828b1bb23a148c28ee7006e3ae433580071d52209c414909922a60b0c7098db503ae41da030c02d1cde3a1402ecd8300023b6c8c284b0806f3a142b7802d805a396401b8ee1007730547424037805a396402180011db6001c75486d71d0a3b1c149895702823ae405c8037207a37ec6bc82e301d900de033883722b100b60008edb04ce00b443e8036805b00b475c8e85000e3aa401e80011db6099c81e906110ae0b1401d887b0fca017476388a71af204ec077405d849a140c2828db500c2024a01dc0011db600de00391a91d5100be0038ea900023b6c13391aa805b001c75480011db6099c6cd80011db6019c8ac402b83b23ce2000c0071d520004737802b19c200bc02e80371cb23a140168dd9007607740319149017a3c44037813b1d8e3ae46bc90b9222a323a031c0011cde00dc72c8e85005633840168dd90076077402e802f000e3aa426984c11d8e3ae485c8837105640f47708c8f1af204ec877403b805a376401b8e5900ba00ac67080011cde001c7548e9904c600ec2608eb9072a246c709403b800239bc74c802d1bb200bc0158ce1112a2612016c0011cde00dc72c805d005e00ac67080071d5200ec74c8263158247843ec8ed12132135401680ba8077017401b8e59000e3aa43a38ed1184220bc442854d0e7a3bac1b48610806f00dc7688747007501468cb8ee6807700ac67080371da2440470980511bb2053c0038ea90076017474c81b91f1a248a028c02b19c200dc76891011c260004737829910c100de0158ce1005e018c75c8c79043a01740008e6f000e3aa42c280511bb20a6491280751dd6155c2bf86490a9608ac035815507c620dc4d3903d006d0146028805d000e3aa403e8e991dd6192442a85570129) (ReplayFast.packedGroup 6 0x24643b78229040608043b686c3135603d40c28713048d08361338173087e10f4977881f26ca05cc2e9843f087a4bbc43385f10a3e467c2c288a91196083429789ab03922662133c1730ba610fc21e92ef10ce17c428f82210f9622a42f38fbd021a1dbc361851909d602ec0538c3d01a6039c9cc944d12a508860b985d3087e10f42da41d38e3e1d320e7c71f0e3a009a0b9c173039e175c4ed41cf82e610f421f8841103a073c9b289b2839f05cc4ed817303a605cc11089090bae30d40e7892e8443175c0b982210f82508c4c980c711ba05cc7fd897f087e10f43648817115e1dba12fc77503e9096e081900484a71afc3b3424d8bc611f46c7857f25d616fa108c5e501060842125c533049316a42f841cf8316073a116c2490b2a08b2124c8ff0b1e2752123c5c12205090e4d2859511e108be23f8c6a845b161c481422b879a0e2a114c43f087a4984114421f915207263b6876f0e261b0c0e441d58562402a083c20b0207041c081801e83a7362c46e418d8e7e1d143b14173831a08b42eb822f02e6162438d821e82e705cc427822b03aa2474663818503a508be116818d0bae05cc3e79112845b35a40c685d7045610e421f843d1b1a33dc37c898f02e2210c2aa422b831a35a40f081d5087e10ec4cc89ab0b121c6c2b1879125cd088621f843d1081087e21f843b043d06360c69287045506361158d6903aa27544dd88ff044206340668926845707844d24229839e088e2ae876c844308842cb859113a9088647f85891205087e0b99222843b06147de421788be117400593f6842720749b2418d831a10cc61f420d887e10f4930925883c307842ec83fb087e10f440b8823083d078621f843d03c2205c411936483c3175c4e241dd853e0a7427041d98ee618220eac5db00cd074e21f843b0e3615a20e7c43f087a16d43eb8200839311d4896939e828b02bc0a241b188ea3ea20c6c43f087606342b2418381160ef40e74085810a08420bfc2b107f21e1209fc0d7027d05e609a903911b505ce21e843f102904ee370888b0edd04de31e86e8808f011c9e6817a826b17445ad4129878e05f2093c4731751047e29d813923a904460888d1d04ca3c22088c26304d233ba07fc5ab1ecd03c6078816702e22ada078caa102d22e9a076c6a7282d03a61b4878a81c70da4859822e80230a043f340038022000a052c0110149031600881828187004438340c1802229fa05dc01114f902c600889d6813300444e54095802226fa049c011137902160088110810700444d6407d8022269a013c0110c6d007e013801180fa00440418443003d020e0088e8680fb0044699801e80f71f6c5fa402387ee41f200fc01f002205e200fc01f01d222fa00fc01f1272008c008884d12660fec058893105624f7c40e881f101e1f0c03d85d3074101ee10e8011016239147438931044607ec0fc8de702c20d6c3ad8755071a24da00fc011003e008e008807b004624e203dc90d07f6004410f841f103a40047fe88eb0ede1b24499402381620db200fc41106cd006615893ca80270f346274011802606c400c811f004649dc08f801106722632008cc61204a031410e8e5b0c6218ac31180110c6a007c36080f11dc61d946bd85cd0bb6020c16786d31a1e257a011c013043a396c0d88019023e18c43118011003e103436080f11dc635ec01182cf0666255403e84f300f614e476440138362004a03ec5d100fa01d61fd805d8a4e41f2009c0190026047c02e8333127225043f9893080bb006402e80130ee601d203ec951079e25a203ac07d11a20fec03a407d80fa26744aa876f1fee4f7a03ec6310c561b3c00f801101e235d476f807b0ba2020c2798d09121d01d6468841f0dba024a009c05d023e18c4315821f0442088c10e8013065e0ce49a4840d12660bdc09986cf1345017608f86310c461b0419d832f067224cc9a289388047250435c8930803306c400c80750046087c10e805d0b7a0f9c5fe80850ece1cd462b405d823e008c03a801900ba088c31586230c6a09841a0807d136e04ec1fa8221043e04d419486c31ac64f84041407d823e04d4130805d028218c43158623043e08741f090b722fa1b043b380ff0e6a01f202ec11f0442088c0099348803309840118075085201743a183ab02fe047c09a821d043e36840a08da3027604843188623012a108440e881f20023ff43e180190eb61b040428013204900661098099124222d44e682011fe6006495280b9829e00cc0164099a5921b543b740959362149c4ce40758c66008a02ec11f041e30e400983408047047c10f821d012a008c09d82e705d601b404b873d0ec1008e04a802305d209843158623043e087403a86a100ba33ea04bcb551e823c3c1328d2480bb038c08f4023812a087411082f70812017408f8261043e087401180991cb5008e31586230022008c35080af012d0256130811f0c6218ac31180110046025403a86a1015e1b04616809782f615246ed407580ea025a04ccedd04ce39c204bc21d1cb5025610e821f19f501d603a8348812725243f9897081072544070899c80fb114c7af407b8c6218ac31186351362257c3f989cc80eb099c76e4073a4864f7a036ccff1a9e3bf41368f2080cf169c3024063830a42b2030c56d0b95017610f821d0c6633ea02dc4132691014611b8e928097)) (q (ReplayFast.packedGroup 6 0x9c387847720921ecc74545258ba617a4a0c85118d8641ca287cd6b0246334a277c50f0a2213ba287c50f0a2316140be85e91b2e14ec1de8dcd0e561d0439b874501e2001c75f8ec51d1a18f437383650dfa22643c7889b07320e5c7268e071cca41946c1857108e5143e0be85e91b2e14ec75e8dcd01e2164c2cc8aa50a1b05e455d44ef82fa2c9c6e784d592b627cc0b38a3c89a3367465581231aad133e3298464899b0ecc1d68a0c899714ec6cb8ebc86f3365c1bc8b0088e3122c6be8e4308e24cbc1308dcd00aa452c66a44c98552130e90e84dc898312d46cb843a897f0d4c313825c897b27c43528a3a897721944388c63201912de5298593149912d65008593140912ce07a81b0896316e48f544af88ca137224bd0e723ae1372247c2b906560bba096c12d0be5122639b8745071111e6391872d071111ce7e484fb1a563e9a237c1a70106267c06844678126150c2868c6a88ab1a5c34d802688a711f438f857e810b104c04244438e3a0bf21e4d12d09ba1ff21b7c5bf18d5028e1e4832b0466028c1b7443f8b4a11d47f5437183460dc221ec51f20e510ee2f185e920e637742f888650d8603d463785c528310f7e1ef886488734dd41d0867710c910ce0d88bb4885b01bca2441f78a7607da1efc47518de171497a43bd9d924df47694069816e424c034820a87474b4c80243a1826a17bc5de859515590e7e2e785d116190e6e1e286ff0e1a3c2c95582e527cd0e5612783a2872316cc7d14381881e2f821bdd3c709b90de657f85e915fa14ec16443758a4210d21b8c19d003d0c9e23a84dc8613168c00f80a525d10b262c993a885071694700426786ce09f492d80b904fa0d9c2e982830bd2099c19383d30bd20b242e9837106ea30c4674817907320c246c38f0b0e1a0bac176842c864f0d9c19380b8850709f42088283185602e401885e90592174c1ba837116b634244338a9b172a1f0c30e4375a88e0b242e980d706e334245c8436d84664074179875524610d9e3ba827c864f03cc164836706da400443283270be10db68ef907f1535060e731818286cf2c3c2e8826685070cdc6a3427d84fa0a0c67b83fb06ce2eb420f881f0f86508c5e9436781724d0414142898d521462141c27d05060a24581435f9af60bac74342898ee6177c2ed828925b62ac2144c7731786176c67b8ba102d631ec2c285970a6a2ee2141c27d177e02e406b8cf71742236c3e387b10bb603fc3b98ab105120a0a1adc5d10b26112c2f6834993c213da194c0ef059e35ea13ec0b904fa2f1c0638bb307ee107c40f87c328462f62173c20f170d09f605c8533084a2efc2e985f110ce1f0c05c92fb16c609f41738179276e2e840b090730d860c9615c840d0e1a0f34970838b071208cc1f4834f012a0ca4192903b05ca4754a0643278b9e17445e9410182021b1c3d586948643174c3ca43198ba641f2189ca8d157a0c46636830f90e220949ef42ff82d60732173c0b9061e02e421282e705fe02e2173c20f05ce02e4187cac5178e031c5d983bb11fa2f62173c0b90a660b9a184cf7716fd0b9e17380b926823ddc5c842e785ce02e217fcab1177e2c0c09a826d84da219217ec6bf0d7a009a174d35f28190b9e13e85d1177d0b861ff81fa85a3101419b82d085a71b248054299865a156a147c28f05310b3e06b80d516d90b262999354853f0ed47df42958e02221414a4173853e1f62016c17300590b0e0b9848e801305cc004429f82e61dea14cc1730c310a5e0b98830852b05cc42c428f82e61e22146c1730efd0a2e0468524851302349c8428397720a062d3853484fb1f345c3426da00241fa133c7cd15dd03fe2ed877301fd076e7fe935a835f0f3498240b98172281c1368a5d019a29241fd8c1d04cd03362f08411080e1ddc06681db25ad056e0ad81ae84db02e4503826d14a906be03b81ae84db31b44328ffd254a099e1078a32817302e451992a511521f0c133826d147d099e05c8a33254a22bc40d8a5518da099a138d0011ffa0e7c407422d8e1a1dd421640b982e608b451f82fb11ae0ffc05c8a49083e207440f90010f8608041018a550bb225d49cc816302da00b205cc0b914ba08b451f85db048e09f451242478eee496a05cc22d147e0ffc17d88d70ba6091c524841f103a207c80087c30402080c05c9398848f08b451f8271048d09f620383ff0eea4b641ac876314b21ac450a86f902e2508c11387c70f8a1fd4401832705a509c620782b9065a416c3e0826da8462962116c22d04cf33dc52e422d845a091e5128a5504872774636422d82e60bec46b822914920fec20f881d103e40043e18201040608b452a897501ba053c01640b982e602e47f9422da732175c52c4229865a0f1c85f42218bb21e5ca079398843f034ca19420d881a1174835865d0ec107862c2824682e7078421f843d02e64bbc454935a83c307843ba820d07a605cc2e9843f087a467c2c282210f964bbc433874d0e1a31b44c394231389083621f843d02e64bbc454820d0ba6219c2f8851f233e161447f822d0b26072447b420d82e6174c21f843d233e16642ca89bb087e10f40b985d3233e08b40b985d3087e10f49778867233e17c428f8585043d07860b985d3087e10f48cf820d03c2090a106c20d03c205cc2e9843f087a4bbc43385f10a3e467c2c287cf1152) (ReplayFast.packedGroup 6 0x365c8fc40eb800a169403285e301d60dec23a9441081a048c0c2819d03460d4c1bf851f016a1ca438f825d27b2135c17e939f0a2a02a4861815c816b178c23a944121ea44b422b85b90b8e4e7c8428253013202d21bfc5d30be233a443389fd276228121bdc5e901d600142d280650ba6365c29d84c11d7903ae00285a50342048c002931500ca174c6cb80eb0e26075c160859318650b066848a3083af342451640eb8b4a068422985d30bc61704258857d04a6150401382fd01d504b6206872d0e7212c42be87670a820bf2032c0050b4a0192067c045009e079205ac41526910196067812d08ea0014162855703ae38cc85d8543090a06d47698ebb1c2a019423688371076413c2cd80b51dda1c9c0f581e70152060205ac0b50a96376c755804f0301075e09684750bc651040678005033a06841a98c6103ae1c7c20690cb05fa073c160831d882a4c4a12ec19d08ea178ca2084e909d6073c22a80a506e2116c26e41d7800a04b406784751d76068c0ce85e3288212142ab90f5000e04dc33a909b107e1fac2dc8c6106a644dc15c81d70b7e030c9a48697063611da0ebc2fb01321b3434d825d0ea23b7473881d7181a338a067c533025a048c09684750bc651042e98005033a0d4c067831d057210341bd87230e3e0bf41608767039e16ec2de93490a22147404a831504820bc21bdc40d0572067423a85e3288243d42dc85c700aa4d24129809908c2025418a80a906f5094e206870b04a50c7600281a1025a11d42f19441033a0d4c0d18415081a0c74391871f05fa1d9c2dd85bd26264d2436790850a390c7620684750bc6510487a81370b72171c1a380552692421415d80a509ba2d0c8f9430d9cee11ac73e4137816610fc34f83d503da31f43a740cf88ea12142ab8c531d5a033c15c9349026e1c8c3948ec527b2135c75f80b3243a18f423591811b4504de23a8457225a0c749cf40cf98a606840d184750bc6033c20a90dd081a4d249899085039e115a096c5e90a76365c76485e90a76365c6298ebd026e114c2f480051b2e14ec6298ebd025a04dc20685e3061a10ec258857d0a820bf43b382c106fd10ee206872d0e3a07ac0f382fd25ba0b0402881ce861b103420a830d0b7215042a1835305fa4c4c3b3837f8e16009a09bc5e90a76365c00285e3033a06841bf82b9026e17142a085731146144c1a9831d269104de2e981370b2617c443288670f8631bc586933d16010dfe00281a1033a17a429d8d970bc6105418685410ae6228c1a9937926910c362e981370b2617c44328c6f1a122bb209bc5f110ca31bc57a8179160d04b66cb85d30a92103400281a11b2e174c2e0857f096243cc23e854105fa1d9c38580eb004d001600284d502fa13bc6ed85a11b9e49b42e981370392147c21d812d234904de45788b11036209463684bc800b13bc2d08004816b40f4830889f06fe3aac90e8e5a80ab103434b873500a9001627784750bc651040be85d3000a376c8658533016a1c7c0e782fd09d203ae15e85110d5d02d623a8ebb1da612142ab800721ea19d42dc909b018620dc34b903d0ea23b741eb882704c23aac235921d0c82396a002c40d09de11d42f19441090a05f42ab8123000a372c299812d21f604dc0d4801d0a8603ac6c7857905fa1c8c3948dd31bae3744321846b04c202d424b910a826f0054038806b09a104b6277847502fa372c09185e32882121410781a5034e0d4c09b872d0e461ca43458dc71bae37440968dc2826f373423a8c23024610342f194410a4a081c28593132692375422a8dd10da2374c16f8dc48247103423a85e3288238cc2bf85b90e461c7c02ac2fd0ecd001627784750bc651042428557000a3abc02a81230352150c6c7857905fa1cb439187291d9a3a3c7678ecb1aaa190c387813708d6393c66b82612369048e00a807100d635bc6d7812319ad015627784751d5e178ca208485041e06940d3835300aa1cb439187290d163a3c7678ecb1cce04b631e826b0f0d01560d284751d5e315420685e3288212141628557000e19d484d883720c2015407a820701264c4c22a8ecb061a135c26e851f00fe04b2186c029243a01147278cd70c8209cc84a405588ea44b42e985e928321b0c8384005881a13bc23a85e30bd25104299853521f60014389872d0e461ca4807871f05fa1d9c2dd85bd00aa06a400e80eb061a14748b5937920460c549a4430d8ba61b0c2f888651ffa1da20aed21d08ca432417b830d21b9015600a807700d6132426e91d72215001687d840d08ea178ca208485000e43d40ae81a900aa005403b807100d6143c88e883f0f42001434b869f05fa439c88540058bc6155c1e4921d08ca0cfc31c846b0009143e2878daa8a6b14cc2e985350a931c4c618453589de11d42f19441034a0d4c10781ef0a66103416285350a4a044c1038093262611542a4914509ba00fc055804322e2442c23b82fc8a9300a42ab8485000e19d484d883d10fe20fc3d0883720c243d42dc8475243a2d0c22d8045004e137c285847726de0984002885f10ae444472b87551ca5001666c8d71038a0012292c475225a149229ac4ef08ea44b42f19441034a0d4c10781ef081a12142ab852501ea412c10380932626115475885351d3a137431f80ab10aa0f5c745453588ea3ac40038eb50cde121490e845b1c96))) (q (q (ReplayFast.packedGroup 6 0xe860f68c7d09b9060e9cb90fb095d04de2f18475288210141e384230712060c09b43898e3e1c9c1d0413787a6108c1e385e3080a1d2487a81370b72171c989875d25b10b1e1e9838884d30c042998ec884cb09a468d82651e6909a61378d008223044413482c7077a098c67e854b1a0d0ef667a854b19d509a613782691df63bdc2a58ef482233c1c1de811104ca348a1decf3f1e6e152c79941838d361a5c87a85c7030509ae7af83bd04d64e2a1dece5104c639a21d0c2fd0ec107de34b80c305fa16e43b0872503ed05ae0028411060210140b5842e835f432c3a886ed0e3e073c17e80c3057a25820b5c005082217940f78301080a0f1c2d881a50742432c0b590f5082207bc20285b9035e0b7c96c43a1800a0c0419b8c71071302f42f48129041a14ec6cb80b51d3e37345898cd486f706f46554379a1da32ac66781c719ad0c96156847509850c5e6848a72862b33a4576430998c63a3a180c7750009055e0f8815685bb08cc918901c85af2a642c98a94858f0444681427f89be136404e846483ef1d343a8865103ed08fe6848ac883ef178c3a8857921ea11f435041d785ea196c17741af84fe0fca0d4c5830e5615ea0c1c54104fe4c4c013416b839e1bcc989413784fe15e42be847f20a504b682387410e521a0491e857e8247093c18041178b4638ca04ac5d30b26384202ac34d02ce5072025c16b0b2a060c2f64015895a128469440058096001402a8015041e27fc2f18a4502ba31b42d083de809700542e98095000b001438480550bd214cc08b80cb08c216e42db804a822f16141de4055802a045c02a8a450246168463688651ffa1db438985e3041e11d44ff912d25e9048e00a8117148a291c00285e914860b240fb4117800a01542e980150a66083c2f8886510ce40043e181170b42048c0c28201025a2bfc83993b70d86058419241178bd200142e980150be221943868117059214ec1e685a51d1a318c1bc412d9602299c75b8afe80ab005402a85d3012b28ac4a18a4480ab001438480150a661c342e9812d079a16949708137012a0aec83985f10d8621947fe876d0e261d3c02a84550b761d6435741378bd214ec16480b51d8a3a7c2a58d09170904b62f480050ba61c3400a8533022e168409683a110ca40047fe813708721dbc10185c50d86512a09bc5d30a661054580882d14cd04b629980050e1a045c2d0870d0e121024091812d026e1c7c39682fd008e0fbc163823d27ca0bda023c70d008d04de2d0812308ea17943868709081243d42dc940d04a6015417e874f07964dcc1a3868f0a1640141f593c709ba4e1c8e4412d8b42048c0d384750bca12142ab8ec51d5a04b4394872d0d163afc7468e650c7a09ac235412d8b42048c0d2847521ea115c2dc809300aa046e26b804509bd045e00a800506aa155c2f4853b0592515c7628e9f016a192439587450e82001c7468ebf0dce19a41bd86fc802b00143848015019611840eb815d0b721c7c87a4095a08a0f34184407189620bf4a0640478712504c8414015826e083c2f1800503ae1c3438480150d7a1afc17e81cf013211f42298579225a14740388543012a06a41e692e0802b17a409b820f000a10940eb870d0e12174ca0685bb002a41141e692e1012a506404c811b022e011c05a411b826e17a4002940d0b7610940eb820f002a411438683cd25c20254a0c870901321c4c39481af0592344a023c1170962365c45b84b4802b50342dd85e905720054a0c811b253e0c5497681a902460b5a00ad40d0b7a178c38687090572102404c86cd047e0bdc7fc8015008e0c5c16e9053025a0e2a09bc137000a075e1aa85570bd216840ae853b1b2e0b2439587370e8a1d047628e9f000e3a3475f86e70cd2075c1bdc891112e224c84c906310fa11c475683990ae2381a0ebc6490df904de00283c90e12075c0ae843b026e44da0ebc00507920f3421285d306f61c4c391872925c2075c0d7c0050ba611d4091845b03a206bc232843d09ad0dee00283c9084a174c1f1800507920f3438490f50b721c341bd43e3879a075e2f4853b1b2e02d40eb84b687930f2400283e30e1210ee38f846087c710941e48ed3164e10fc00243c9800a10941f182d707921ca438985d3081211d409190fb2106116c9e9847887930014212870907c60b5c2f485e308ea42ec87a85b90e1a0154129874f079643ec8b5846523920f221f1c0050e1210ec38f83e308c30bf461643e3800a109416b843b0e3e1c2417e872d0e521c8c38985d308ea048c0d281a708b611841a391b507c635b2230c23301564eea22dc4df087b147c618443b800a10ec21e843fa1ea16e4065443d8876001438485d3081211d485d90f5034e16e4386940d00aa0bf43a783cb26e60d1c23b86c3087a4e841f191b5267e0bba21ec43d09bd10ee21282d7964e02d2164c45d0cba0b5a160c4751b61075e16092550592075a210c1d70b260b0220ac7cd15d50dfe2c281c886f701543a7435398c6108218ecbb728462e6a12ec48b1f5d016e15c805a81d705f426a8dda816b17a42654065a84628da002c065000a1694075837b087602d422984151c6502d6865840d18c211d42d285e3288206140ce81a306a60dfc28f80b504ba073c9cf86cb063910ee002837b08ea169407581a11b2a114c20ac5b901850dee075815d8bd2) (ReplayFast.packedGroup 6 0x160e680050352174c2f88865200241fc54b85d1186217c44328871200220941008399078500160e681a9000a2bac53185d1018907360d48a93000a2b9c5c185d11b0906a60d48d090b9e17442e682e9183a0fdc5d541a9a6ea34220c3c44f089a0a3a0c1c0dd029e00b2096c5d10be2219c3e188652002187406e8ddd0402061c01641298a6e4ca208dcc9d15e5001670f80048233039c0bd40c591f217c2055c5d1014b173c55d403d856200f2002cf7717062a4c2e885f110ce1f0c0028c89168d00165c185d10be221a43df88670f86001464e8b770e1a2e142ca81690c3a034c052821d039902961d583b7014a2c82054c1610911029619c82dc8137322454140938d7249f2035c07d2039014e29b804382521c7c22b403d88020d344924001811a00048a740298d9228ba006cc891431000610484750002003410484750b4200a42f180430412168423a80a5000200a4062808d21f61c34205803d01de014c096869f09a649048f9875f0711014e3a7915b00a601ac8f9942f199a0e22029d05120a611e2000c20908ea168401485e303de014c00081a9055642ec2d885b90e460fa41f0941308cd0006014820900a6046408981ef08ea168424280c5011a020c38680930a1613fc01e809b025a1ca495b80008137102c386941307de1c242f185570e9e1c7c60d85750b961d648928a81047618e4054830c807b11d42d084850aae0f2c3a1936f007a39f4186863d1d05024e38684750b421c242f1811b0e52115487a8fed0b7244fc9f44053841211d42d080290bc602342f48053200a0fa41f083eb0e1a026ca09808301de4b32029c4750b42178c021c1a921760dbc2dc87230f464fa2014c26b0412060c014800da2d6003485d87130e52174c21e90bb0b420b0413f84d721ba0e82014c18304d6178c08980290126020c2a181a880530234062826b0412060c0fb85d302fa147c08c80ef0b421214029802904d2131c055804326de02a473d8e731b8a39148f08e7484d313741bc8c77055a43ac18b4029811a08240fb80c504d6060c077817d00a600a42e9851f0232168424285e307560f5c396873904c202ac2bc84dd0b7231dc15390550cca18941348767120e0fd42f8886710e21f0c412841d18322d7a0fbc26b041216842f181f70b6206a485d82c107c216e439187a30ecd07de062826b0412060c73c81130b42020c0fb811b0d3e39ec7398533099a49b20fbc3d70e8602ac26f418384d608242d080a50a3e060c76c836e8307060c10485a1011a031413580a50a3e061487d90db01de174c0fb874309a60a920fbc5e90412168404680c504d6060c87d90db0ba603bc0c280a50a3e178c13a82a5098e31a42a190f50e4639ec7ca81f6854b0de48f98ce913c509d687d85a10e5a0a942bc94190a86437463484ae830708242d0808d04d602942f1900522a20fac077817d259a020c0c180538d3e134c262924500a5060e2f4808d0bc609ac10485a1018a029480283e1013645440d383eb01de4b34041818326e602ac13a4183830650bc67c91f30649060e26380ab03060c0204dc72d0e720a942bc94190b72437404d8766841303142f4853b041108ee16380270476198c02282a6860339dc6d28e7d1eda39d2155c72d0e8a15fa152c72d0e8a44b2135c4750bd214ec23a80c50413365c73c40eb894a32a205bc2a50556010c05b40c5868a0236002808d0602496a05ac6c3265102a61048ccc811b0c540028405018a0c049b9808d07120f4c2d2839b24c602d40548697018604dc2dc872521e902a63a99207015209aa05ac0b51b2e1082062c301011a057407584750b421c2406580c508c10e860228464864b284c2e783248713282c508823f8ba2250a01ec72d0e8600f485d823f212d0c96505940500490c56180860d000904a623a919902510b1e38f868e84eb04b42d08324825311d42f193290252228c356426982fa135465590a71b9509961b88116847f01ac8da4211801e08d425f4209a36a425a0fbcd090629060e26991b50f5105ae10481a5042213ac237412988ea20d2052c5e30a2e145489684e90d061b3a046c0050602496c1808005014a1684865860d02d6023434086a0811b17a40028301014a1694306816b23f616840948d970a7602f42e9820d219611cc0c180bd02fa02340788df31bda09d465a416b814a168418080050bd216942028129017e365c29d860d017a174c0b5873b0ec20b94726826528d602320b5c1290602432c002816b03073c2c38686bd039e1d2a0b5c0a50b420c0400285e90b4a04a46cb853b0c1a02f42e99207011b02f40468316825302942d285a10bd20014180860d017a10141e3873f02521d1c3b0853b1b2e05ac6cb85e90a763dea0b5c2e51d8a3afc6e68cd51c9a0da41398b2a811b05f46a08df5011a03c2052c0050602029405f8005080a0c040fb83d307a2432c0b582c708ea43d485d85b92676060a0fbc71d071102a605491ec835f3dcc7ba84a11ed105ae0028301080a02948c941378ec2110c3a640c58b7216dc6c740a5860205ac0028337080a17a42f182690a7611d4a20813703ee0014180816b0bd209a429d813708ea147c2e990cb066e10140d787510ea6142c06281cf0e1a16e49b782bd1c6606140c1819d074201fc05480a523b64b34069812f0f5a40041358201047d)) (q (ReplayFast.packedGroup 6 0x4e4028804b155a12ec2f785f10b0a147c0d8823a834f3ff428f837f0475069629685f28273014409c81a70002069410785d3011a280c3ca8adc834f012c09c808d00a200045228b5f0ba64bcc3e1820f15fe078497d413982720fec2e981a70002104c085805104ea23e44718c450be22dac2c282a50a3e08249ef41a7827201442e988f904fe17ba0d2c3fb0ba6070484041398002014402582bf15fe104c08593d7034a069c1368138857f174c087818b28be33a42c285990a3e10ca136c32f04d90a2e2968bb484ff16540e08b0c82732d7c09c8bbc84eb22f436183b527f109b615c88bd00fa4f44361901d0ede2e7415f88a88097014402582e9011a27c454482118a664bea0b5c5a1036102d63ba80ca80970004107816b0002103c02880b5073e280c29984070eea1bfc1ac8b0d15ee012c56740b5800201440b5808d0bd2174c07780b50a66377418680f508ea084429d827e816b09b428f8d97016a165452941e18a3e07820b5c0510002174c145816b051e0bd4361827482d7174c19a840f0be2219c3e1816b0eea3f42145c001081e0cd408782110a3e0a2c3618d47259d0a2e0c593208423174c207830d20e61b0c1918d472075071e28f87c303c105ae64e8af68257104c08593d7034e069415c832f00fa05ac206904d059904061d882fe815314f442040518002083c0284081a7ae06940d3807d03de10349a482ef042205aa028c08100a2040453385d1015202344f18a610a5203ea054c05101020004080852714ce174483985f10d86219c43887c3104a043c17a93df14d2298420688bd07d2499453282c914da164c2258ff31d5602a4750410180a20204174808d13c6298429492fa814302840a54051810217440958051011a149c08085f080a3149c0408c6d10ca3ff43b786c32002080c1008871104a0484095800105f601440e386b927be23b40c882f5155e2aac06f835a838f0d4c543405198da21947fe876d0e261dbc3619001040603d4000832f117a0c8c1f483e1025e009e15c8ffd0eda1c4c3b786c32002080c07a8201030a018c2fc903b05fa44940288026825f15049a1412b8a4e0ba4180411b821e06c2080c8670f8632244f38425150d022e1fd84ba8103149c0e3811b011a17442f8886710d621143d88793062e020404580d90d7204bc14584f70dc603ec03f8afd08921a442d08326811717c443888251fde2b62040c0010236023418b85d10be221ac3c987b110ce211442982fb0116036487186b905aa04bc14584f902561b7c371864101021394080408b8002046c0468317081e022c1988d46811717442f8886b0f620234563808b01ae04ba18bc5d10be2219c3e18c1286031744136c5f110ca1dd4136427f994a0cc405e426d841a0572094cffd200208044758185264d037e06f802c82370ba408d81c7025231b443387c32756322456f412991ca443a08dcc6d10e220947f788670f86071c000832f05d2174408d852720e61b0c087812915fa0b24580844b1ce9071e1368c6c83830fec0e3827f083a1f040e08d34838f3fcc1fd827f038e107217ac10f02510ba695c800085af174440d85ea858f032c2db85b9078e1c243868407067611847e8871f07d21d2c023867f0b05003606a800c857b1f24979400d844e3562000c00d00020af45178533011a4bec5a542bd8ba6000400682bd0f9a27c215ec001001a00942ca87cd14a504e64719039129d000609c92e5001a000461a813915d62a5c15e8b8b0b32517a15ec537016a16545c741398ba6000461a800d027229ac3648275a0e216545864139801a09d49528d09115e147c11d87d5103604e213ac00d254a3424457851f0a5a1f5440d82750273080c10085ef01ea061409c42a7830a072a106c47500c5072e29b93fe827316149ff412d87d2072a04dc70d078e1d32006c00d0ba2026c4a182d70b3216545c6409b8a4e00043ba800d0bd2026c046853b0ba2342407782c31b21026e000800d0ba234243ba85f310ce1f0c0968a951532083404d412d880e1dd409c8121025a17cc43290010eea0ba4153820d841a3e12096c12d15d10a9e2e8945f060104b65c6896b0259090603e82fd05ea0bcc15e899f0482009a006c00d00021dd429382a6801b023429385d10be2219c3e18d09001a026c16192f3058d0c5643280639ffa40042f192f50402018c3b6430d8be2219480085e325ea30c410080638b8a018a180c5d11a12090c56a42e9a0fe2bb2163c61d16990b0e06b933485830b5416184f68273104409c42a78a6e3b2209ccec9086204e435142a58b324a5a147c52d160d0846005821084ff174c381405587fe0152135c3d5208508b61e3822c84cf023413342698c9211620e6c3b709c503160c783a6800b2c644414001839a03140028269000209ac296827597921b242ca945484d714b45c54001800a147c2d08043018a073413480010b42010c07a81c9115e1f5440d820311c62c32000c10d000109a628f8a970476168460e86c900860f6c07a900a847714b455a4209903a3ff40e441f7811a28820f0c8a90f9e219c3b6876f0402080c2f787130d86061407a81e0835311d42f190011ffa080c10080f5030a4ca445186c3270a160a05ad2f720e203d405a40c5800a06a406241cd8a4e00120d4c52717064a94457881b11c62ef2062c5271559) (q (ReplayFast.packedGroup 6 0xbec0908182858f1b0c1918037a07616fc2d285e3006e0dba094c5370a0d01ae0708129075601ac0e9920b054b1c34970828998723ef41f5819b033e02ec03e92a0825301ac1fd841b103a04a463292c3054904a67fe92a515e101ae090806a81c30a2409483fb01c2106c10781d281c30fec40f820f10a61f0c5718ad30d7203842ec844705aa07f457d822502c208ae386822a82530a2417d8121025106061ea80ad0b4a07ac0f681a3033a01f4247823503010a964048b98829b00340a6810f0582034c122414d801a05341448339015a0a9457882bf9f7a04340cd819f00fa050a152c3390d923a0440880d305810536006828906720f540a6870d05ba034c110414d815a4d1419c8b810582034c0a681430a1213fc28292f5054908be384840d08a6090417e822f0b7250320c3c1870aa504de206813683b7237c10141158b4a04541b884528257207440f905b0f8604aa0c1c3fb0786207c81f82be82531fcc58e895d07660afa051c1db0251019e1fd806680d70fec20f8c1d103a207c4bd90010f860804101830d030625d200ec70d014601ac00e8d4285830fec2ec8628857f0fec2ec83c328663f0c6a4881d01ba053c80082bb805a080a151d04500d5009e2f1840d0546107440e8c6f0a82009a00ec01d02e90a963e092b085134d1406f8b50846f1a7411b82ac84d707f40b0826b05032eec10dc21b178901467db84130216066c0cf805104db01f412241d387662b4a09bc5a503a604da035c32f057201aa025c5370095091605683330285016605780588437148c991417582ea05dc00f41458a6e0512095c97507d204aa035c0a300d5075e15d92a0839f168c0e5417f81c22d920a4c2190436203a06fc3cf0fe62e2206cc71b153503362ed82fe815302a463740999ffa400482d88eb06364b3a033d4230772457a008c3ad069a05fa006c00d157e0044203877501e627dc033925d1539019e3ba80f313ee30d43ba80f313ee29c40fa83cf151e0b1c56291130d9209b202fc0d906d500460068ab3002200344fb9341157d00460068ab300220fec1078c1d153900460068ab3157e017c5478a7107f6307454e832f057210340878221272a034c562814902860bbc0eb90230a6e004435e83232052073c04c83e9025d017e0068abf07f229c49ef881d103e40047fe8853108a30743b6876f04021c4c362818500be2ae485d922680bf1ae4291805e801b019c00682470eee176c93c8cf7019a2a5c4f88aa31576508c3e0900123be0bfc53540cda4f233dc3bb85db24be033406f800d048e14ac3bb85db24be03346c69271080e177c14090f10c0e063439d80bf066e0b9478890eb14e604fc52f40df835a05f426a90911b7900369388d8d0cae1b043538cf7001a05f406f8a9715462aec36481711ba9037e67b817d24f203bc15280df15062a1454586c902e2357a06fccf724e21ac43bb85db05020afc1e78a911532492454a400d99ee363493886570eee101c1ac80df048a05f4077828915122a8c55d8a7b13e205c4006428981be03bc67b8289054a05f454292bb15150a2606f8cf71b1a49c432b8777080e0d6436086ab0d521a9c35885db05120b0217fd25f01990b06140820f14d20afc532924914d90a2620785df19121f04800820301ea3c0a06fc77724d5019e03380df05122a1c55683cf15250a2606f828915124f8c54b428981be06ac1a282a51671037e06f8aad150e1ae42ed8cf70ee62a7c1408aab0a46492455740df85fe037c3b9830081bf494c3f98a6126ca20747fe90010ee6176c101876f01ea1b0c2ef82810a720a2428b860307c20f942ce888d2459017e7fe876d0ede19bc80082010406017c38b819104e2086415982c101b2037a186c5d927310a263b187650cae1b04353828886030a94a18406780ce2ab417fc3fb083e207c3e18cf71546508c55d40678ee6019a174d21d05ed0b9e1bb9216859b17646a442c99f623f542518d3e857f148c29589ee80cf176c15f8067081a33dc2ed87650ec6195c22e817d081a176c3b286b11bb60d7c75580f109e2112c93e8a98857f176c0339277081a176c3b2876324f6063439d8e8705ca0cac05e90eb13ca4d0453b42a581ae03844f3427f81ae307c3d788da81f70cf46a340e38c96038a052c533145d02861ff83b11a2100c601880a5000202845df83b511fa2f4a018c001014a03ec05084070ba61dd45e9859517d641c443386c90f862e444a7835900622db207dc0a5000209fc050c58f014216bc07d427f961e41fc800886511c62f4a13ac533140503ee92c818f01f504b60968f0a82031eec080426d8faa22bc9fa423b9912288a104c7450e863d320e0c31f00ee45cc9a440a5814a07047f741e1849209f20e0c823103631b209ac5a90269069e1db8394825705844ca40fb8e364aa2052c0fb014a000405c836704ce0ca207dc5d1000203ec0958527034e0b9c29385d10bd24a94457881b003617aa095c5d10a4e04ac0d3c58f027316a42f5412b9b0a2c0a07dcc3518da21948008ffd24b2149c2e88d0900024ae483f8aee814b1744050c58f1025014608593ed1f6d012e08480a0800301440258139155a000404689f115120fe405285fc8003014409c80a5027201440258aad07f6000409c805100962ab408781c114d604ac54493df103a42040d380fa8383) (ReplayFast.packedGroup 6 0x93c0b0817b06fa005c12b8f3b1e6635fc27a8d49178104ce0999083071a0e2c1f4834f0276450a099c5b107d60bdc099820a825b014c048940d0b9a16dc2dc8027008e020404481b526ce044438681ef081a002c073823d1a16095c17b83ef07d648c41c685b10e8a1d0c39681610082216c33186f7041215e459f847b1a922f142cb8bba8123011c04080530e1a0b942068091071a04ae1f48c388123009c04081b50256014c386804705ca1034013808103de02240da93670142044435e82df01224f9c3a1800b0082095c19f4091836a47bc0ab837302f642bc005804104ae339422a8741012104460968b30812304449c48091179d041e0af810682330bcc6b680e7023104ee9d3807c825b23f45a0412ba1063ef208cd0830b6102865c488fd172d020602380810676014c93a8775010302840298027036a011c040811926cd020602980a1004e06d402381190102009c8018bc5166205a49ca8153178e02445dd810f02550466386832f05721034119901d0796350c07393e702ae05ea050c089004e06d49b3808120062e240e68b308113014c01381b5008e0ce438683cb1a86326416e834f0231020658288fd1629014e12f8027008e014c15c832f01122e8c5e085d901420ec41a6812d0c5e104c361831f219a02045e3412d960a40cc83f40a181ea042c58290330405022601383b5029a009c0238053065e0ae40da808903de042c209805b063e02040ad8fb681130fdc48f813a80a704b40298bc0810f41ac17440539712009c5d183b1069a1b248668bc70bb2059c1ff8047055e07e43e087c52002203c401907f056e0154582864b010e16840868052810f26bc1628bbb178a0ffc1d887bd014202240488087031205cc84a412d825a009c1da814d87f6106440f87c3281104b61fb8027183a04b209dc115162104b65c98b81022b17649044027808e00349568026820702bc9954101a606411408140bb814e02ea056c1e3015a197a07dd00925a10316062818f0b16040206fc3c7080e1bfc386812c81531dd492740478152011c06f8c3516c9037e0238c3501bd02862cb80a081bf011c10780a901bd011e0238115036a03ec01387750dfe0fa400940fb921603ea08ac04704be03ee0da8026808f02a408a8b6515c62a3c203814d0eea0f1c5b9907f0f9e1f543e188af0c3a011c19a9406808f2a3c0548b6503163c2c3ba862516de2dcc0b4870d078e101c5a890e10d92073458e833d01f61dc411683e90e264874023813b1c5e151c720414d8152097c5b24115822a4ae40a68af1079e2c420a6c00d20fe1f3c3e1894f19122f5208ac0a915662c1483f87cf0f86045206fc0df178104ae29b816a822b253c5e240e1829e05bc01640a981522dbc1fc80e10152045458883b518ca319c5eb881d05364b0c5c9411587f2247c070c417004d02a620b80270fe60ed447e8b7280d70a2405382be809302bc1d4402780922f040068027162201ac1fd8809051204345eb80e7014e31940a183b306722cf2035c20f16de0fe45c982b10d92310c3f8881d08360eac1d683b3175e2cf4386823918723ef41f593e70176089496592a0804f01245e0800d272a2f5c0358b6f07f630745c9832f004d01ae9ca8bd702420fe49ef8c1d103a400413885e30402080c15982b5032a03f43d38bd50b4a139c2eb80a8804f01ac2d2802680d70eb41d98baf05462cf2013d39517ae30740138b9280a30cbc15c805080930034024806b01c204ac1078b05065e0454361810f259e0c8c29b803717762f1c0cc871b24b222ac3c890191789045619782b9081a1dbc454814d178e04540bf8bc4822b1694197840d0e1a0f34384904525c20604811811505f90606072807d06e2027c0f5417f90021f0c5d1920b07fe0d346ae8171111d05363b788ab0f22066496280f5178a1c6c29f85670b1204a45dd413b8bb2212440a84ed0aa615542c2942482572cc45c486c90bb24a9445488ad0f861fec1278307060603d41ed812b03f61b2406984f3028a04ec3498bba82572cc45c486c9254a22b43fd824f06060f7418380f524fa0d0c28f85230d224db45dd80af0b5a05140a5804309c21bec5e382cb074903860708b3116ca1ae40bf85d9080204ac361814d178e496445487c310a607f422382d502c22e8c112822a829b0bd45dd85230d261b8c4448845043504ae20085d90d721dbc81588a90a461f0c4298bbb03fa111c05785ad02c245945d140e196ca0d045c482b10d921ae493e900b0a3e148c07a8507177501ae024800d00d61034070820f160a00740c08bc70e362e8c3b688a9115e1f0c3ea87f901ea09140698d5d17890386024800d00d60ce405680e1057e2c12070c04917120034035800d07aa0ce405692a5115e1f549ca8bc70b4a07ac0c281a3033a081403e80f5028501ae5b2806b171210040bf86b9025622a40709402825717643e1884504d503861ea85d9015a16940f6816103fa1f043e38ffd108e1dbc36182f5050101ae5b286b902fe10043e84049801a0534070806b041e01240e983fb07560cbc15c920b0256107a024c20f065e0bfc56983fb0836207440f8821021e3ff43e1879324b22c5c1639259162e1694087832f057210343b587131b3e0c0435882f120462c5402480d301ca35741b8822f15f50c0636d86df0d26147c22b8b0a85ff))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c06540a58a4e0292065c0df01962d341088a308197032c06fc0a901bd032e06583cd020e174c3ba8f0b016a1c3435885b70b7603bc29992fb0be22d2c4328c3105861c4c08c8d9125ea1d2c25c8b48820f28641218a2e81972b541218aea80e3021403f810700e2032a070c5d310ca219c80087c301c101c62e9811100e2047c0458c6d171e2fb45c8411f879a174c38692e10b4a0fec25d811e81c3080410180e11fe5047e2f88c6d0a3e14b45c580af08ea4d4c26784de80e32e0c2938c6d10ca40041008c3120e6061438986c3285a1694384824d00e104462e98ae700ea2baa065c10700fe032c08840e181c24e6208cc52106b5032e2e9812101960fec08c8b4b097631b208cd3df0fe620744b780888223174c5738aed15aa0fe483e93df11a6147c296881d0b0a161c5748ffd03922bba083c11100fe0464133811f020e28c42c388d2820f174c29981070be1047e1338b8517da041e4329001020d04661338ae713f62bb42c383fb15d6306481c88e882230d142e9870d1d06046429981111a1e2d1a08cca2b11a624ec2a78a30822317c4438882527be4bec515410d8b46354a083d11304cd02268008c630402080ca198d4903220222065cb8304862d1a050c8652002444a044c0330059021603f803114c600049ca8a9a80ff01fc04480a10196041c61a8085170e174c088810d027104460428b870b0e2e12086c5271705032e044807f014230ac5158b830ba214a4065808d03c1032e5158b830a524bec5a340a180fe022406580a0820f30d45bb40cb986a032a050c089000200c44f48a970a662a6c05082d7115e4962065c031152502260838c35020e032c03f92a5115e206c088808916a6174c5ce85271012043414485eb1742039c2c6814517350446065807f00622a7a083c0cb0232041c088807f146e0b44506808d01724a9445588ad100e1fec20885e70b6240140c280f50e36048a08cc107022201fc065808d18562e849ba8b9d173e14a42c381388203174c0804111820e30ac065807f16a602260448b9c820f032c0188aa30ba627ac2948d08820314cc43140cb80fe032c0808c35010a0f34205870d021a179c61c8fbd054a0fa41f593e70336067c08387dd28264874060851f03a213ac950814b0a32145428d940b1fe9041e9ba8107254a22bc40d85eb0b0e2ef40448b60820f2efc0448b628203032c615807f0202023413e85d31ef24a94457881b148a149c2f58587148d04067bc80e9943a022452240d18b0e16345db40cb80fe00c44e092a5115e206c6368aac814f093c794407f80fe032c9a280a70ba620245bf808116f5032e9a280a700622a4205dcc3907d63ef461e92a10175029e9a2807f014e034406540d98e3649644558791043a30ba068c3cd054a03449cd87c31fe6058409587dc81a32e441218b4e8197029c0188a970ba2028429385eb10ca3ff406c876c814f021400040a18142163c2ca8b9481432a642c38a9a8127322454640918b260692044c527012502162d2810102ee04040d080a703c9020e38d925910a230ba03fc07f04ce10949a285d3145e0206293824880ff10949a28a190fe628ba03bca9700db16a4636405b847e27c2029c1ed07061d4a013c027002b014c00a82c880a7126c25384a91a59011e7668cdb038a374a01acdcf1b7a06fc6554027a8a234f2002c047081a014c04081ef000a0ae4197862f0216104c02d91ef06160c7c97680e700fa1a1c12a807705fa021417385b727d100160408c35006a009c023808100a606d4044936700fe0284088824f000a345479892bf1bd5001606585b7185a1c443868355081a0b94048838d000a0fa41d140358112011c0298027036a01fc7f3825702c24d9c61687110e1a0d540508083049e3d04798800585ca0bac1628f551b023bf4325803504621f643ef9099110a1bf430886150dca1b9c17e8f57027a1ccc344806d1ea23d1c0a083a1000a162c84d40919e824f9c1d1408396620b3459e407f804e06d4044804700a602049b3870d081a0284088824f00fe020c048921d08ca094c35f85b705e20fac08c4091808e103402980890e1a009c0da936701420444127807f01060d5404880d101d2411c12c91630d02095c8b880771a1a041c3a282ab09ba2dd45e8858b179d041e7b08f591c32378c7ad87f71ec503a67918f2d1e4a37843a287430e5a3ca47958f2f09421e2a068c17b06fa005c9e44091808e1034029808901021c3401381b526ce0284088824f00fe020c048838d07160fbc3a287430e5a0bbc06980d1208e45c468684dd179a0b045dd40d19de23cb47928de11e523cac79784a101d102460da908302f6005c1a78257070e3cb47928e170e8a1cb40c78f29073a152c5ec40838016039c11e825705de3c8c1f78743071a010413d407f804e011c0408089036a014c9b3870d081a0244a0685b70b9a04b409982e3243a04ec0a687450e8601fc823929522e2137408f8437179e2eec0b48d4880ff011c2068027036a014c040870d012250342db812d02660b8c04493670142044416d85cd027605348a181ef234e1d1411285bb0b72093c0838185040e0344041815300fe09dc3f687ef1ffa201441081a707b21074a014153836a399c00d8d49038a332a0a6c053281a16dc040899507d20d3c12d413ba43a06d49b380a10222) (ReplayFast.packedGroup 6 0x90c5de41098ba6004c08487c10f86219c08f85f10a3e31b404281a90275047e08f8ad881b701742e980130bde219c3e1813d01b62d8209ec05d0ba617bc43387c30026042606d8108811340047fe8223040101c61fd92650112207202ec13d00e2174c02e814b013a23845b5414b80e204f42e9805d27be1fcc40e8e1f12764004296817104022f240c281cf22262f4a02ec3fb0026052c02e8b568297004c18785ef0be24f7c3f9852d103a2eac5d290010b0e08041538bac805b4f7c40e881f127640043e1816d02c6080410181fb207e3074016413d8022004c09e814b15be090c586414ba8461f0c40f886727be31b456e413d95ae1fcc57b412b927605c49a28aec80e301c42e98585002617bc43387c301b62d84084d42316a5036e644812b177a05c45ce40718b0a234a01ec025020d004603880db18e200442128b6125fe4bec97e87c10a3e14bc2c28ffd03922eda008c20f00fe036c6388071007a28c45118011148d036e03880db041e0424615807f07fe174c5c28b6105620d3415e4109841e01fc038803d1462042405c40db807a105c06d827c8213077c51140db80e2004c06d832101b22d6206dc071007a004c06c8a3c80e300f42e780db00e2508c3e087c31ffa219c5f68beb0be216142c9851f021231c429981c914850426615827c81b7083c03f809d82e224ea01ec20f007a30d4404807f013a2dc45ca80111785027604e80d9a4b23fdc932403d841e01fca1187c3103e00f4932807e813b083c5c2809d273500f661a801301b2036c1078809177e2d8c01e8b8681b701fc98a8ba0813b4b8c5b04071841e01fa009c5d306aa004c01480db0b0e0274084807f00e2046e9a28b00813b0d5404583cd002600a42ab8071013a1614012410986aa004c9ca802881b70d54009802500e102763ba8f0b0e1a1d343a9809d0c4a1b043168720813711d49ec4013841e036c0098adf0ba6022c1e6870d01361614084858715c22b742938c3120e61c4c361874d0eea0bd456c8119884a27e204dc20f01161c341e68c330e261c6c57085a50e9a1dd44698ad88027022c09e858501b60bec08c801301360fec044944481372d842c38b628027102c78587750c4a0d6404d801306a21c8208cc5d3027a161406d8119029610940a685f10a3e31b429681f702362d9a0a6c08b10ca219c80087c304023fcc0c281610505052e5b0859316ba2d7c6368475062904f62e985ef10e220949b2808b0ba617bc43280db027a0f34800911316c6318c7fd877501de02e41678d86827b174c04585a5079a17bc184886481b7083c06d85d3080204f44698585029605343f98b0d0b0e2c3a0a6c4010fe64f7c583881d20fa3ff428f81c8829714b483e413d81b6083c08c811f84862bfa08cd41b01150386433903f01c1036e06d808b079a0462044c5d3084a022410c827082334f7c469893b103a16140b0811881b7036c04582430422294c7fd8bbc81b7036c2c985870b0a022c1218211027a3fec09d811f176904f605c8a450e1a022c1e685e91e1602d43ba85bb0e9a1d4c389913f289649a206dc4010ba64bf42f788670f8651349f580db02ca17bc432900110ce0bec81f8106823f043c08f413b977e161c5de411f8a6e06c2083c2bb0401037e11d8a528117037c018810701164e5404585d3010229aa045c001023e2af4065808b18d9037e09d83550452010a055c031020e04ec13380ab11e6037a09dc3550086041c4058031027a00c4000813b028a31b443288711ffa20949ef9259151905160009395024504f65358a670622298209dd3951561024e0008093024504e6a0f8866826710944f9412d83720dea095c4010ba607e2086c32f05721024992410786aa083c02140e98c3e186c39040dfa72a29b2056c69f0559010e03a80290062010c11f8aba8087173c2c38024805301d407480290086041c11f8122808701d411f807f00ea03a4014804301be2db41e284030ba619f405c84010ba61b2495290cf264222a41a581850f86273c05640df8052048a021c23f161d00a603a823f01d2000406f804300ea174c33e802903ee41c41588d090b0a402c28f84b31b2d010e074807500fe010c00040df878a1dd4386813701bd03ee07d876e80870f142d2812b073e342428f828f008604340578c7d26a504ae1cf87cd1405000e00181ea824700c455e410995be164c56d40e981d201d403f812304fa04ac09683cd07f6387c49d88d3083e149c29681610b0a20740848bca825b00c44708abc8257174c4a18bbe82472c0c4708b0e823f00c45374119a00244bc1004109815e400459781e881d301d49a280e8820b17c4636827481d301d403f8119000203a42d283cd0e1a4dd402180851a11010e23a8537008602bc26c8109020a48740ba838a81d302349ba867d01d104662e9894315fd044636481d4819700c455840858a4e0a2a03ac07116f631b4432900100e201fc5729113010a01c403a8b770196041e956826680eb01c42e9807516f5032e03880cb16fe01fc5728b7d014302845f640cb810a01c40658b77168a041c51485a507a6101c3ba8b7d01523b4c58f9247271e164c04b80af16f1041e2e9807f00e22b9497d81c725fd032e0388b4500e2032c5bf88d30b0e2df2065c07f00e22b949ef8e1f103a147c29681a916f101c6042807f00e2)) (q (ReplayFast.packedGroup 6 0xf643387c310ca40042e989a1177a2e7c1708f6b02c603740834029809200ec01b85d3024200f402585ef00d61f042938bbd17da508c0148b9c80d73ff410680890ede1b245c3404b90ca219c7fe87c30ede1b2408c403d8ba617c44329001041a00f2024c0370076174c00c840d010a17c40888c3120e6012443280f50e261b0c2d285e300c631bc8008d9f00a611fc2dc85410ae6466c06182fd04821d9c0a0873903d5012601d80370ba604842f88865200200f610085d30be2219c3e188651ffa4a94618807512ce2e1c2ae8f6b05c2064c0b6803c807700dc0258019065e043c2e9803b015e16b429b81470092034c03593990f823ff49f892ce807700ec00c810f05f601cc2e98121013617c42f78bed18da024428f858517963ea4038847f0142020a01dc3fb0ba602b401d8bc90a5a047a01dc5a50032103415c832f0ba6149c6368c31020641cc432871307d21b0c80080a31b3e02a4029803b048102b6470939517a502860719045003d026e1fd80e08097012c01b40839756164c5d2404b87f607fc0908e1f010616b449d841f02c2207480082010406061407a804b03960f3429381090141020e1fd85270a5a30745c5406b846e02b481a823508c9012e057931a80930fec2e983ab19ce4bc4a1940378092012c57f804b00922c0400c8037065e2b9c95288af103622b43c986c90ba6149c1ba85eb0dc22bf42c38691015e14dc04d8b02809700dc1fd8019065e012420f882310360432024c019006e0cbc0248fbd017620240c2851f0a6e012c2e9806b01062ee45e185930bed020e2e980d107d901ae5c380831709012e1ff8318806f012c0878129023600640358aff00962bf4580837510ca3ff492c80371605046e02581230ba602bc0878537028e034c9cc87c310ce207c00c806b0ba602bc00c812f24ca0ecc08d801d18da2b3a091c01900d604f470f411b98da2bda025c01900d6046c5738aff003201ac03985d3254a149c457881b0bd62c0421a858715fa012c581411b803201ac09c810d8ba617c42f78123025604340148587023504f6293828e82730fec83d412f865e14dc087821f028d012e025800f0201048e2938aea821b01249a28af281770a2407380ba8207174c69c41018a86099203ec0a9048100b60168c6c8097040c025807c806f043c00c832f0eda1dbc38986c31b3e0c8c01b825504d9032e00080ca810f488404340fb8a5604fa072c001024500562c2801481c7039c08640cd8eea0332054c71d025d025e03a8b8080870d54021402986aa00a2039c0e503ad00c60da803080a71c7c126405183de119a01cc03901c50126028807e80330064029804900e6288c0088adf0ba619f4a0d8b4c80e700640248053002601cc5ac403d8ba617bc4329001007901ce1e9877501523a6c1d78b1a80b30ffc03940538092014c02c801907a61dd4a1187c118c63a6a02cc019002632842078075047e2d5a029c0110092004c56b85cf00a627e429992f92845014e02480190022004c56b83d3080e1dd4054842b158e2b541d7824f0d920e42024c0590092006400987750b5a0f4c2038ca11296103c05990310d3e3fc402982a90ffe434a039c5cf02e203ea02cc04900321dd40ae4003800607b2024c049020200641e98013080e1dd4054842b248e0ff472d8e9b044e0d5c8678b24809301cc2c9809700b2040400c83d30026101c3ba80a90856491c09c8049030a516ca1141399cb6089c9988b22812f040400c8011012e101c1e980a908562b443da8aec812f016408080730b0a164c00c840707fa004400983d30eea02a4215924726de04e40578097129a2b2209cd2bd15990166080801900e6004400984070eea02a49238059257a2cda080c073020201cc2c2801907a6101c3ba80a908564dbc03a82b108023a6c738830505a5040600c80a900320f4c0088013080e1dd4215924700b22cdc74d8e5b04c609bc9b540fb827217ba050caf7175602845d640eb866a44a202cc3d300b216b405787ff03d605540d940738032101c00881b500260f4c3ba80a90856491c7698e9b1cb616b403980fb06c20d8c6ed8eed0ffe484c8a5873b04ae3aac6718edd01d639c207dc0750562174c20082d90bde21941c9880e80e7174c03985ef06ae089c433943b159101ce03a8acb0d9203ea032c527069231b202ec5a51aed00b602e8870803301cc01680f50022004c00c8ad916a6076c5b0401980e600b407a80110026040400c89ff148e509c0324019802200b403980f5021e0062088c5d31bb9006608882030f9e1f4c3e187fb00320462088c11115cd046603a9423170901ce0398119005a03d410187cf0f8610940a480131436508c5114073823200b407a80728233052409e8011023104f60a485d30022004c3ca813c829300b407a814904064004109414987f600b4008810f0292307456a4149821e00449ef881d1ffa04ac06fd2a500e901764129264805b0174016801301be28745af817916a5037e1088243148900b6212805d002600b45108a1b01be31b2016c14900ba004c01687f3147504261fd8c1d0ba624ec20f816d02c6207440f8109288500b61fd85d30059052602e8011002604f64fe893b02e2281206fc42510ce1f0ca1180de823f12ec2f84109a002052408340db973606a45d0405d80ba004406d810916c2) (ReplayFast.packedGroup 6 0xbe40598de501022fec0c78e1c806f01dc04e834703ba0a4c13080b31c9a02042c58c8d1f160ec401b40159e923dcc7d7824f04a20d1c149863f0d2a2fa4726400d8006001404e84850a62018c3488693002a06bc02c829d050e021c7a4800d0c2e3e5c7e385770db1021e242849509423d0c7d38f8b21120e5c7da4063800a0274298800304fa00fc92c86c9114900de016806a8007001404e807d0a56035c01f805f00c6004420686990d62023406d808103421694981930107d6037403b80870a76112c7b48d89068e00dc00140dd822e42ec2dc87230ecd036e01f809d011a1b240b493b718861f0202fc005013a100402f820f007d017e02f807c81b304940c140c7818e11cc27d8f1481a338340688cda814b320c05240d1836e374a065c1ab0009032629c8004806b00d406481b7038a3822064ccd7037632f2063c473018e127c2438d36818f34b42498faa816b176c05a40c3800a14e405dc5e1015f176c0ec40ad815a02ec0578427002502be057840f25bd02ee3ba8403231202be21483c7002502b6002809f01571dd401240a9888a32f40e18dbc814b308c5f181b7186d028e27e85ca801b124412e400180020032050c001024d027e0008a34813b0004525409b8002295a04cc001179d02560008a5a812700045ea409180022b0a046c0011789022e0008b96810b0004582408380022822040c001156501fe00089ae80fb00045e0407780022eea03ac001175d01ce0008a4080e30004554406d80022ec2035c001174501960008a2680c700045b2405b80022cb202cc0011661014e0008b408097000450b4049800227da021c001172500fe0008b88807b0004528403b86560db201bc0c9026200fa001c3d50005008e2ed80228067000452583ad148100c60378482805b0004063400580020012013c001071e001200ac027002a00b4164849f1f7100b625593be804b000407940238ee6030a00ec77500250066000835504bd004e00081f4802300040798a4a8003004410780190ba6004c21280010116007401280811405004e000808b004a007400980110532010c4ff4019800200f404540018046000400885d3003200c451e802d0a6608445ac82671876163c57c8c2b154900c600085950b0e0094133803b04222a12016ca3d084a2e7a00cc0310032174c0008011007614cc1088425150a2a7c61d80488033174c2f788651ffa49640124001804600cc3ba8011080e0d64025801902fa000401b82670bd2110405c805302ce16540168b7080a7084454640378b1e161c28689f280330064019c023006e00cc02c40378096014c2e98025049600da02cc5d32412012c02c809d13e60c84545405984ce161c09940538bd2006c04680530b2a291c1088b6080a727b41088a868097008c2e985ef10ce1f0c0258031004a099c049404b8ba6204a00cc4070022103c00c832d269901261078a64808704d457f403da72a0092019c0d9004b006400e8266802300c40128043006630d401e80110092099a008c01104222a0a024c033004a30ac0218076807b009461a84110bce010c03f89e9007a00641688a0b0b620ebc0a840338066010c2e9802500fe14cc2f888670f86245c08c40338066008c01ec043007a27a2019c043004a01fc011803280873de4021802500fe30d402483ff0ba60d5426a91a103f101260128c2b00873de402180230095010e012807f251a00de00e801904ce012452340258046009401b839f020a21947fe80df254a05e45754037804a27ec95288af103600dc133801913c6238c5024037804a27ec95288af10362fb45024033809228c2012c02526f6029403a804300662e445c78587006d00ce0bc8074804b010c05c8025118228bc0528c6d0ba23774618907310ca219c38a87190d8a400404488490402065c0c9855f233e139407e87a7051a0a5c35b845100ca00cc2a98a30804b010c05c9263047e00942c38a52809700c402d40498b0e0162021c001011a006201ec267003100ee05589ea806f34eca11402d880e0d541628227248e3702014c3f70831008e01492b9004600749ca803a805300740118029272a032a014c023003a0514011801d01160004018802d272a2a9a011c01d0062008c535800100da29ba011cc35003a022c018802314d6299c0168a64804700742e9808b0062008c0148a9f1546149c3f98a850a222312014c01d006200a4556806d019500a600e8001006200a4189801d006201b449d8171157500a61978413021607bc00e8001006e3172011c031003a00a4018801d00462ab411f8a92807700040188a9b047e0392011c5d307ee00c400e80230a4e307454b403785720702014c04300fe299200ec019255a0064014832f021e01cc15c803b006e174c01e8485015e16b429b814701a6039c0298049009617bc00e9070809300dc014801905720cbc01d85d30be241cc00ec86500921b0c00e809880a70dc49ff404b8a4e04ea024c5d310ca219c3e182e1272a036a01ec03b010a00f43868019005200741e680370ba617c44328ffd20020cbc0878073057241cc08188eb0d860fa49f3903b0fba47540ba940d013e0bb40a1403d806e174c01d801900520cbc04285f110ce1f0c4329001081a0ae417d8121063a30c483981030e261b0c1f4803d012a4e545d085a500a6367c031847f00f9))) (q (q (ReplayFast.packedGroup 6 0x32d2051c0cb22310286031805b1969024e0be801c80ab37446e580551b91023605280008113330c65f8067198900fe0328029007d000e0578002807700ec00140858176000a011c023000500be017800281033634001407f8ad6000a03ed271000501d694e800280e717d4001406b8b3a000a032c5df000501763b9800280a31de4001403f8c0e000a01bc601000500d62ff8002805b17ec00140298bb6000a012c5ab0005004e0328fe28023169c001400580e600dc0094003806a02ac0148121000600fc107808500220d540028081004a014403f807d0bb2306413f87c10f8a03d407c80f720023ff442582010eda1dbc0c287130d861b14363808d02e201741b3808903261c542af8186800700a4001937b0109000e014802500220484001836724b222a43e1808d1aba035c03e4011802200a4012877500d500a601483f7083e207c3e193412846024a014c011268201d2002c02d036a0012009c0a10026294c6b480b9018a00a2050c03d1475027e667874719ad027670580551c05026e8349420813332dc02d8cb2812f026404b806d00ce347a04ccf8b1a3601dc7cc40979a2e01247c740959c6a01b4715404380863e6a048ccdb1d4a0164759407180da01947dd40439a4201b47c84027812a335200cce8b1d12015474840158dde1d2a002c019000a004c0128775002a024404080710bae1c1200ac005002600943ba801902fa009c6e387431ba21ce46eb863d0e8a373c1eb82610e5a001c00a8dc5053a0a141488cab1b86370402581bf00860d746e58475285209f2013c027076201aa04acebf00ee3a7a047c08f19a2336402a8cd2811f023c75180591d61023e03180771d39022e2d28216810f1404051400d89460032041c693001901de252800c80e714c4006406d893e0032033c49d00190196254800c80c71264006405f8926003202dc49100190166246800c80ab122c006405388d20032025c4ad00190126255800c80871254863403d99ee0042013c3b5004d00ee2fd85f5243100ce0f28032806f148c0064011800a004201ac0050025009e1d680708037136c063800c802300b4009400d8036004403b8027001a2aaa013c01100364a6c03b401b804e03340138035007600dc3bb85db02fa497c00d403b816a009a01bc001006b4a1c013c005015600f2008c027000a02841fb8011083d00a694d8000801b00d467b81b501e205f40068bb7174e2f246c685d9007500363b985db0bae0034014803715fa516492f8bb8806f175c01d8d8c805333dc5cd8ba515ea2de493c80fb006d00360da8cf70ee6010c5cd840700520d64123800d01de00dc59480bd1945010e2eb94230f8240040218773009200a400680ef1ac1012683f8afc806b33dc06680ff000203c40be8027176e2ed401a80c30baa035c02980cd19ee2e6c021d29d00771be4021402787f633dc01d8001004e49fc024934112ea293c01b4049974a508c5e4403b882e00ec08a83bb11fa2f2201dccf7174e2e6c1fd927f275500de67b8a38806b030c5214033806a000200ec445025a02a200cc01900e205c4048401982ce0072006c00d2639004e0098019013a0fec019809c8033004c20880190dfe01ca019cc1d006d004e04d8049006600ec3ba83cf00ca0e6c009403b8066027c05683808067020c04d8049013a0fec06c8c1d0fe60eac04f806500661c3411093950766034c13e804b007604da024c09b0106012402a9003013901562ec877520fe1f3c3e18c89193a019403983c72779014e0778d5680a30ffc1fd806a802b005403540438dea0152014c40f066a10c41f280bf07a2103c19a810f0a724e04075401b835a03c44408dbc801b0b1406a8a1e8007006c055800d0052000c038806b076a005647e806c8007083c001802907fe01f40218015287d00760b4806c80070034000801d00a2047400180ab003501462f2939d003a0034107800100070454001401d803600943ba8029001a000400d829f00d5006e002800d009200a4039801d013a0eec00d4037841e027a014c005138200b40068049013a0ed400dc8fd0129005603e83ad00e9004640f87c328460262006c0ff260600440d085a503d6079c02081130182040422f9303002206842d281eb03ce010402885cd02c200341fd8946801b4c0c0898011034216940f581e7008203042f28781262a31c4006401183421694404931518e20eac1ea83cd002212c485d8d9f0b3e02c4067801b002a00f404f8095049e4dbc04d844b068e3c9200acc71262a20241d583d5079a068400885a50962167c00d8d9f0162033c85d857f260614149b7800d0052005401b824f012d00de7338e6509363982014c067002a1d5c045808f1042093c3f78e671cca129c13c401b80b2016c0299423203e00a200ac0a100ce0262008c72d0b4a068498180110bba182c2dc850518d50046981872d0e260f5498a83cd101231c407a8025013a01cc04f804b258e2074932400d8006017c002800d002a00dc00d936d0021006e0068077000640d4059801a8023001401f801100b20d1c1278f2b1e4a1cd4796854b011900de03b809d00c64db401b406384c21a7c81a8fb91faa3df4295829317be3c6200ac005013a017c00a852b00f900de01f8059068e029a00ac0770d22135c82384e104fa00fc00a80371ed23c9c127825100b2) (ReplayFast.packedGroup 5 0x1160088013004200e404785851d123a2c02c809e80570044035802a807301ac012801101923ce2010c025002201ac01c80cb21260214010403981960044012803900870094023403d8c9e1a8403a862480270044035802520ea00f400980011256007201ec0111bfa0094008803d019201cc021907500d6011442d801d0001011601e8037002201ac231901300bd010e0228068807b00940658011007a01140278038807b004422f401b83de06b41f383f1070a30dc6118c4712263132009c02108bd0016008806b0026085c00280cb009601240218011003600ca002c0130196012c0248043004a01ac000801110f23f9c06580051141006e065804b0092010c01280010022020401e873b012e06e40de817d114232c40338cb68027032c02580430026014400d40138026014639d80808027004402880cb00960124021802500d60004009804f2426118c02fc0e90e95012e025928e80b702f40379183111a02da025c011004a02f402483c1066e0cc492580650095012603580110092032c0154049804a010c0088049019605f401c40579b92372c02c8caa8087101c021805100d600942178411035901260358025138206b2021c051017e01cc0648025000200441e08043009202f4925833700970044035808100fa1c2c31286c1006203b2024c02500020074023c03d02f9010e05f80c9081e0cc421780bd0806024a01acc8300c1004e01a8013114206dc0e1805f1c49004e01a8013114206e4662805b198100d604c80351be2017c6f9400380ca000a01cc001001b00140068cd4806b026405080491bdd009e0358027004a216c22f4027819642c400280268067022404a8077009238a2009cd1b1a32016c68f400d9b9a070c74640098012336c0068eb300c63b52006cdfd0122002666d8ee30012003400980371d99004e66d800900da3b02004c0470072316400984fd1d4a40dc10b847d00fe00246fe8033013600d43a4400998b240dc832850509fa01fc91090751bfa3f8c6cc8df91e3e36ec7f48e3d029e071410a805706d20022009c013008e3ecc03880391f8243f47168025000206f43a380428027085c023803908fa004ca299075011637f46fc81b71c79004e6fe80131fb9011e01c8d2f1bfa353201cc0471a5e00e481b8d508073012c01c8ee1006715dc83a803280731b9c8328cf30096351483a8cb90a9e020c01c404b842e15c483a80d10115011e7528047042e012c2b8907501a1011e752804b20ea011a025c04b0092022c7eb90651e3609cc8328f1b2442364c28290751b7240dc6fb8bf100f63f92045c08b00010186016807321fe13f403040998132)) (q (ReplayFast.packedGroup 4 0x7c40468fe7003d002627e800f00163cf462585ca800f00b406480a3006210b4313800f18961514043400580021ccc00380c9002201ac0128009000a028c05e83d104fa18846ff400580021cfc3a38011000a023a004c0c9002200043a3802b011e1cfc002d06b005d000603580090026009400080050196063c13e400980520044004806521fe15b40128c830b9613ac0068011004a01ac0658f38801b00440128009006a43f4013806b00f2223400080cb055200340aa804d003d004e0098009002201ac43c9183004a00047f3801c8027002401280010026004400c8033003a30dc0168073006e01ac27e808700760564378801480330024008806b004a01bc00c80c9005a50ac05e842d00b60a4c007801b1e7a021a00cc0190022017471b80671c7d00660098e028013000c06480250002004c00880090042023c00c81b900aa50ac02093c28043001403580c904fa009400080090e5e001c2b08e8b0372010c6e54009819200240098011004a380c7028059013a32f405e82a11bfd00260218045004a00440098001004200e4047873b000a01ac064827d00ae070c66f8cd319a2014c39780070dce0d948a6889720c609a444c878f0aa21924012800103861cec008804704c20efc01e89a100121acc14a404795820e5c6648da91995) (q (ReplayFast.packedGroup 2 0x1cfc03a8007000a140c282801100d6223401680c900021cfc0c6808107c20f944674007800a000439f801100d6001c00b848300ea18940174007802200b4002802500d6000400380730012002c0438f3d0902008c035801100e600b40028009004a0004003800b010e1514316861f0e7e1b04017400b83e6) (ReplayFast.packedGroup 0 0x17401f80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30842 : (runProg 6 (evenMask 217) (s30842,get4 s30842 0) p30842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h27 h47 h56 h63 h64 h80 h102 h103 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),Z4774,(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6062,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2478,(R (R Z7296 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z146,Z3800,Z146,Z146⟩,⟨Z1018,Z4947,Z1018,Z1018⟩,⟨(R u103 Z1810 103),Z6506,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4096 u106 106),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z5261 u106 106),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2008 103),Z6810,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),(R Z7505 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4426,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1350,Z5516,Z1350,Z1350⟩,⟨Z2240,(R Z6970 u64 64),Z2240,Z2240⟩,⟨Z3320,(R Z7670 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4804 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z6170,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7341 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1034,Z4981,Z1034,Z1034⟩,⟨Z1832,Z6694,Z1832,Z1832⟩,⟨(R Z2677 u120 120),(R (R Z7446 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z353,(R Z4218 u102 102),Z353,Z353⟩,⟨Z1196,Z5329,Z1196,Z1196⟩,⟨Z2041,Z6834,Z2041,Z2041⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z7556 u64 64),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z545,(R Z4525 u106 106),Z545,Z545⟩,⟨(R u27 Z1380 27),Z5602,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u124 Z2276 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,Z4833,Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z7392,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3993,Z194,Z194⟩,⟨(R u93 Z1083 93),(R Z5036 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6770,Z1854,Z1854⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7463 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z398,(R Z4278 u102 102),Z398,Z398⟩,⟨(R Z1249 u120 120),(R Z5398 u106 106),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 Z2121 109),(R Z6862 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3095 124),(R Z7587 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z575,Z4572,Z575,Z575⟩,⟨(R Z1439 u60 60),(R Z5720 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z4922,Z989,Z989⟩,⟨(R Z1761 u102 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4054,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1132,Z5216,Z1132,Z1132⟩,⟨Z1870,(R (R Z6791 u16 16) u80 80),Z1870,Z1870⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1321,(R Z5457 u106 106),Z1321,Z1321⟩,⟨Z2209,(R Z6916 u64 64),Z2209,Z2209⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7640 u24 24),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z611,Z4676,Z611,Z611⟩,⟨(R u93 Z1484 93),Z5966,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R Z7215 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R Z7816 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4779,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z6090,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z156,Z3827,Z156,Z156⟩,⟨Z1022,(R Z4957 u102 102),Z1022,Z1022⟩,⟨Z1820,Z6542,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4103,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,Z5271,Z1175,Z1175⟩,⟨(R u103 Z2012 103),(R Z6817 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z2976 124),Z7515,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4436 u102 102),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1356,Z5537,Z1356,Z1356⟩,⟨Z2244,Z6993,Z2244,Z2244⟩,⟨Z3325,(R (R Z7687 u24 24) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z904,Z4813,Z904,Z904⟩,⟨Z1650,(R Z6186 u24 24),Z1650,Z1650⟩,⟨(R u113 Z2513 113),Z7354,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1039,Z4986,Z1039,Z1039⟩,⟨Z1836,(R (R Z6733 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,(R Z4228 u106 106),Z366,Z366⟩,⟨Z1200,Z5342,Z1200,Z1200⟩,⟨Z2045,Z6840,Z2045,Z2045⟩,⟨(R u124 Z3083 124),(R Z7571 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4530,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u27 Z1386 27) u31 31),Z5612,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2286,(R (R Z7072 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3385,Z7734,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4853,Z933,Z933⟩,⟨Z1712,(R (R Z6298 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z5194,Z1102,Z1102⟩,⟨Z1858,(R (R Z6779 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R Z403 u80 80),Z4314,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1253 u120 120),Z5421,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2148,Z6867,Z2148,Z2148⟩,⟨(R u124 Z3099 124),Z7605,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z585,(R Z4598 u102 102),Z585,Z585⟩,⟨Z1453,(R (R Z5754 u102 102) u106 106),Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7770,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨Z1773,Z6366,Z1773,Z1773⟩,⟨(R u49 Z2577 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4068,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1136,Z5225,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6795,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2902 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z472 14),Z4378,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨(R Z2215 u47 47),(R (R Z6935 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7644 u24 24),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4737,Z615,Z615⟩,⟨(R u93 Z1489 93),Z5986,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z7234 u24 24),Z2435,Z2435⟩,⟨Z3505,Z7834,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R Z4790 u102 102),Z776,Z776⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1026,Z4966,Z1026,Z1026⟩,⟨Z1824,Z6574,Z1824,Z1824⟩,⟨Z2628,(R (R Z7438 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z340,Z4198,Z340,Z340⟩,⟨Z1180,(R Z5280 u102 102),Z1180,Z1180⟩,⟨(R u103 Z2022 103),(R Z6822 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2990 126),Z7524,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u27 Z524 27),Z4450,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1362 27),(R Z5553 u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2251,(R Z7015 u64 64),Z2251,Z2251⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z4819 u106 106),Z908,Z908⟩,⟨(R Z1656 u80 80),Z6210,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),(R Z7361 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3886,Z186,Z186⟩,⟨(R u29 Z1044 29),Z5006,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z6754,Z1846,Z1846⟩,⟨Z2734,(R (R Z7455 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z380,Z4254,Z380,Z380⟩,⟨Z1232,Z5368,Z1232,Z1232⟩,⟨(R u56 Z2049 56),(R Z6847 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3087 124),(R (R Z7577 u24 24) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4534,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u27 Z1416 27),(R Z5633 u106 106),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2299 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,Z7742,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),Z4863,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1731,(R (R Z6314 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨(R Z1116 u24 24),(R Z5201 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,(R (R Z6783 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u56 Z2841 56),(R (R Z7472 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),Z5426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6875,Z2156,Z2156⟩,⟨(R u124 Z3103 124),(R Z7617 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z593,(R Z4649 u106 106),Z593,Z593⟩,⟨(R u124 Z1457 124),Z5774,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2331 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7781 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z4932,Z1004,Z1004⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4079,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R u113 Z2933 113),(R Z7489 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4386 u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1335,(R Z5488 u106 106),Z1335,Z1335⟩,⟨Z2224,(R (R Z6940 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7654 u24 24),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4742 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z6006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7259,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z6142,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2505 49),(R Z7332 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3849,Z165,Z165⟩,⟨Z1030,(R Z4972 u106 106),Z1030,Z1030⟩,⟨Z1828,Z6638,Z1828,Z1828⟩,⟨(R u124 Z2663 124),(R (R Z7442 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,Z5317,Z1184,Z1184⟩,⟨(R u103 Z2027 103),Z6830,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 Z3016 63),Z7546,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u27 Z531 27),Z4515,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1370 27),Z5572,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2260,Z7022,Z2260,Z2260⟩,⟨Z3351,Z7706,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6238,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z7378,Z2522,Z2522⟩⟩,⟨⟨Z190,Z3974,Z190,Z190⟩,⟨(R u93 Z1070 93),Z5016,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6759,Z1850,Z1850⟩,⟨(R u56 Z2750 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z389,Z4270,Z389,Z389⟩,⟨Z1239,Z5377,Z1239,Z1239⟩,⟨(R u103 Z2065 103),Z6853,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3091 124),Z7582,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z568,(R Z4562 u106 106),Z568,Z568⟩,⟨Z1424,Z5711,Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z7153,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7748,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z984 u91 91),(R Z4883 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1737,(R (R Z6330 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z4026,Z263,Z263⟩,⟨(R Z1121 u24 24),Z5211,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1866,(R (R Z6787 u16 16) u80 80),Z1866,Z1866⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,(R Z5436 u106 106),Z1310,Z1310⟩,⟨Z2197,Z6903,Z2197,Z2197⟩,⟨(R u126 Z3198 126),(R Z7633 u24 24),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z600,(R Z4654 u106 106),Z600,Z600⟩,⟨(R u29 Z1469 29),(R Z5838 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7200 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u24 24),Z4942,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1798 103),Z6426,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z305,Z4084,Z305,Z305⟩,⟨Z1147,(R Z5240 u106 106),Z1147,Z1147⟩,⟨Z1948,(R Z6806 u24 24),Z1948,Z1948⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),Z4400,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1344,Z5511,Z1344,Z1344⟩,⟨Z2236,(R (R Z6944 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3309 124),(R Z7663 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4769,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,Z7278,Z2469,Z2469⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R Z4775 u102 102),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1527 93),Z6074,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2482,(R (R Z7297 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z147,Z3813,Z147,Z147⟩,⟨Z1019,Z4952,Z1019,Z1019⟩,⟨Z1815,Z6510,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,⟨(R (R Z1170 u24 24) u31 31),Z5262,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 Z2009 103),Z6811,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2971 u62 62),(R Z7506 u24 24),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4430,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1353,(R Z5533 u102 102),Z1353,Z1353⟩,⟨Z2241,(R Z6975 u24 24),Z2241,Z2241⟩,⟨Z3321,(R (R Z7672 u24 24) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1637,(R (R Z6174 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u113 Z2510 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1036,(R Z4982 u102 102),Z1036,Z1036⟩,⟨Z1833,Z6714,Z1833,Z1833⟩,⟨(R u49 Z2687 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z354,(R Z4220 u102 102),Z354,Z354⟩,⟨Z1197,Z5330,Z1197,Z1197⟩,⟨(R u56 Z2042 56),Z6836,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3079 124),(R Z7567 u24 24),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z547,(R Z4526 u106 106),Z547,Z547⟩,⟨(R (R u27 Z1381 27) u31 31),Z5603,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2277,(R (R Z7069 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3375,(R Z7729 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4849,Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6282,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R Z5037 u106 106),Z1091,Z1091⟩,⟨Z1855,Z6771,Z1855,Z1855⟩,⟨Z2787,(R (R Z7464 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),(R Z4286 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1250 u120 120),Z5403,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u109 Z2122 109),Z6863,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3096 124),Z7589,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z579,(R (R Z4594 u102 102) u106 106),Z579,Z579⟩,⟨Z1450,(R Z5732 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,Z4923,Z991,Z991⟩,⟨(R Z1762 u106 106),Z6350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2574,(R (R Z7414 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z270,Z4058,Z270,Z270⟩,⟨Z1133,Z5217,Z1133,Z1133⟩,⟨Z1871,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1871,Z1871⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4370,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨(R Z2210 u47 47),(R (R Z6932 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7641 u24 24),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4734,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7227 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3496,Z7818,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z4785,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6094,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2486 u80 80),(R (R Z7301 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z158,Z3829,Z158,Z158⟩,⟨Z1023,(R Z4959 u106 106),Z1023,Z1023⟩,⟨Z1821,Z6546,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨Z1177,Z5272,Z1177,Z1177⟩,⟨(R u103 Z2013 103),(R Z6818 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7516,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4442 u106 106),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,(R Z5542 u102 102),Z1357,Z1357⟩,⟨Z2246,Z6994,Z2246,Z2246⟩,⟨Z3326,Z7689,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,Z4815,Z905,Z905⟩,⟨(R Z1653 u80 80),Z6190,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z7356,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1040,Z5002,Z1040,Z1040⟩,⟨Z1837,(R (R Z6749 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4232,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1228,(R Z5345 u106 106),Z1228,Z1228⟩,⟨(R u56 Z2046 56),Z6841,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3084 124),(R Z7572 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z560,Z4531,Z560,Z560⟩,⟨Z1413,(R (R Z5618 u102 102) u106 106),Z1413,Z1413⟩,⟨(R u124 Z2287 124),(R (R Z7073 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3390,Z7735,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4854,Z934,Z934⟩,⟨Z1723,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,Z5195,Z1112,Z1112⟩,⟨Z1859,(R (R Z6780 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u103 Z2829 103),(R (R Z7468 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z404 u80 80),Z4316,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,(R Z5422 u102 102),Z1254,Z1254⟩,⟨Z2150,(R Z6868 u64 64),Z2150,Z2150⟩,⟨(R u124 Z3100 124),(R Z7611 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4600 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1454 124),(R Z5755 u102 102),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7193 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3458,(R Z7775 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R Z4928 u102 102),Z998,Z998⟩,⟨(R Z1786 u39 39),Z6374,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4070,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1137,(R Z5226 u102 102),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6796,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2916 u61 61),(R (R Z7486 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z475,Z4381,Z475,Z475⟩,⟨Z1328,(R (R Z5474 u102 102) u106 106),Z1328,Z1328⟩,⟨Z2217,(R (R Z6937 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7646 u24 24),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4738,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5990,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7237 u24 24) u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3506,(R Z7847 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z830,(R Z4792 u106 106),Z830,Z830⟩,⟨(R u93 Z1593 93),(R Z6122 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z162,Z3843,Z162,Z162⟩,⟨Z1027,Z4968,Z1027,Z1027⟩,⟨Z1825,Z6578,Z1825,Z1825⟩,⟨(R u56 Z2647 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u103 Z341 103),Z4200,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,(R Z5292 u106 106),Z1181,Z1181⟩,⟨(R u103 Z2024 103),(R Z6823 u24 24),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2999,Z7526,Z2999,Z2999⟩⟩,⟨⟨Z525,Z4451,Z525,Z525⟩,⟨(R u27 Z1363 27),(R Z5554 u102 102),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2253,Z7017,Z2253,Z2253⟩,⟨Z3335,(R Z7696 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,Z4820,Z920,Z920⟩,⟨(R Z1657 u80 80),Z6222,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2518 113),Z7370,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3923,Z187,Z187⟩,⟨(R u29 Z1050 29),Z5007,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z6755,Z1847,Z1847⟩,⟨(R u56 Z2737 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z382,Z4258,Z382,Z382⟩,⟨Z1233,(R Z5373 u102 102),Z1233,Z1233⟩,⟨(R u56 Z2050 56),Z6848,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3088 124),Z7578,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4535,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u27 Z1418 27),Z5638,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2306 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3399,Z7743,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z959,(R (R Z4869 u102 102) u106 106),Z959,Z959⟩,⟨Z1734,(R (R Z6318 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2551 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,(R Z4016 u102 102),Z247,Z247⟩,⟨(R Z1117 u24 24),Z5203,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,(R (R Z6784 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u56 Z2843 56),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4327,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1304 u91 91),Z5432,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2158,(R Z6882 u64 64),Z2158,Z2158⟩,⟨(R u124 Z3104 124),(R Z7622 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z594,(R Z4650 u106 106),Z594,Z594⟩,⟨(R u124 Z1458 124),(R (R Z5796 u102 102) u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7197 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3464,(R Z7795 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4938,Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z6410,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4080,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1144,Z5236,Z1144,Z1144⟩,⟨Z1940,Z6801,Z1940,Z1940⟩,⟨(R u113 Z2934 113),Z7490,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,(R Z4388 u102 102),Z483,Z483⟩,⟨Z1336,(R Z5489 u106 106),Z1336,Z1336⟩,⟨Z2230,(R (R Z6941 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7660 u24 24),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4744 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6018,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7266,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z6146,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7333 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z166,Z3854,Z166,Z166⟩,⟨Z1031,Z4973,Z1031,Z1031⟩,⟨Z1829,Z6642,Z1829,Z1829⟩,⟨(R u124 Z2668 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4212,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1191,(R Z5320 u106 106),Z1191,Z1191⟩,⟨(R u103 Z2028 103),Z6831,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u63 (R u27 Z3018 27) 63),Z7547,(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z539,Z4516,Z539,Z539⟩,⟨(R u27 Z1374 27),Z5598,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2266 u60 60),(R Z7030 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3352,Z7707,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z925,(R Z4829 u102 102),Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6254,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7382 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3982,Z191,Z191⟩,⟨(R u93 Z1076 93),(R (R Z5022 u102 102) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z6761,Z1851,Z1851⟩,⟨(R Z2759 u62 62),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z391,Z4274,Z391,Z391⟩,⟨Z1241,(R (R Z5383 u102 102) u106 106),Z1241,Z1241⟩,⟨(R (R Z2082 u102 102) u120 120),Z6854,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3092 124),Z7583,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z569,(R Z4563 u106 106),Z569,Z569⟩,⟨Z1425,Z5712,Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z7158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,Z7749,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R Z4884 u106 106),Z985,Z985⟩,⟨Z1754,(R (R Z6334 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4030,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1122,Z5212,Z1122,Z1122⟩,⟨Z1867,(R (R Z6788 u16 16) u80 80),Z1867,Z1867⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4345,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨Z2198,(R Z6905 u24 24),Z2198,Z2198⟩,⟨(R u126 Z3199 126),(R Z7634 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z601,(R Z4655 u106 106),Z601,Z601⟩,⟨(R u29 Z1470 29),Z5954,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3489,(R Z7802 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),(R Z4943 u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1799,(R Z6458 u24 24),Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,(R Z4088 u102 102),Z308,Z308⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z1950,Z6807,Z1950,Z1950⟩,⟨(R (R Z2967 u60 60) u62 62),Z7498,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4401,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1345,(R Z5512 u102 102),Z1345,Z1345⟩,⟨Z2237,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2237,Z2237⟩,⟨Z3317,(R (R Z7666 u24 24) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4770,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6046,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2472,(R Z7291 u64 64),Z2472,Z2472⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),(R Z4777 u106 106),(R (R (R Z750 u13 13) u31 31) u47 47),(R (R (R Z750 u13 13) u31 31) u47 47)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z148,Z3823,Z148,Z148⟩,⟨Z1020,Z4953,Z1020,Z1020⟩,⟨Z1818,Z6518,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4100,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5263,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u103 Z2010 103),Z6812,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7511 u24 24) u64 64),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z512,(R Z4434 u102 102),Z512,Z512⟩,⟨Z1354,(R Z5535 u106 106),Z1354,Z1354⟩,⟨Z2242,(R (R Z6981 u24 24) u64 64),Z2242,Z2242⟩,⟨Z3323,(R (R Z7681 u24 24) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4807,Z883,Z883⟩,⟨Z1641,Z6178,Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z7344,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,⟨Z1037,(R Z4984 u106 106),Z1037,Z1037⟩,⟨Z1834,(R (R Z6716 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u49 Z2693 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,(R Z4226 u106 106),Z357,Z357⟩,⟨Z1198,(R Z5333 u106 106),Z1198,Z1198⟩,⟨Z2043,(R Z6838 u64 64),Z2043,Z2043⟩,⟨(R u124 Z3080 124),(R Z7568 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z551,(R Z4527 u106 106),Z551,Z551⟩,⟨(R (R u27 Z1382 27) u31 31),(R Z5608 u102 102),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u124 Z2278 124),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3382,(R Z7731 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R Z4850 u102 102),Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6286,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3996,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨Z1856,Z6773,Z1856,Z1856⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7465 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R Z401 u80 80),Z4294,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),Z5418,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2133 u106 106),Z6864,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3097 124),(R Z7596 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z580,(R (R Z4595 u102 102) u106 106),Z580,Z580⟩,⟨Z1451,(R Z5733 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R Z7767 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,Z4924,Z992,Z992⟩,⟨(R (R Z1763 u102 102) u106 106),Z6358,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2575,(R (R Z7415 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z276,Z4062,Z276,Z276⟩,⟨Z1134,Z5222,Z1134,Z1134⟩,⟨(R u45 Z1880 45),Z6793,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2893,(R (R Z7483 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z466 14),Z4372,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨(R Z2211 u47 47),(R (R Z6933 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7642 u24 24) u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4735,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),Z5974,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R Z7230 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z7824,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4786,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6102,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2487 u80 80),(R (R Z7302 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z1024,Z4960,Z1024,Z1024⟩,⟨Z1822,Z6558,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4190,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1178,(R (R Z5278 u102 102) u106 106),Z1178,Z1178⟩,⟨(R u103 Z2016 103),(R Z6819 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7519,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z519,Z4446,Z519,Z519⟩,⟨Z1358,(R Z5544 u106 106),Z1358,Z1358⟩,⟨Z2247,Z6996,Z2247,Z2247⟩,⟨Z3327,Z7690,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4816,Z906,Z906⟩,⟨Z1654,Z6194,Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z7357,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3884,Z184,Z184⟩,⟨Z1041,(R Z5003 u102 102),Z1041,Z1041⟩,⟨Z1838,Z6750,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4234,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1229,Z5347,Z1229,Z1229⟩,⟨(R u56 Z2047 56),Z6842,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3085 124),(R Z7575 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4532,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u27 Z1414 27),(R Z5619 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u124 Z2288 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3392,(R Z7740 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z4859 u102 102),Z936,Z936⟩,⟨Z1729,(R (R Z6306 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,Z5198,Z1113,Z1113⟩,⟨Z1860,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1860,Z1860⟩,⟨(R u103 Z2832 103),(R (R Z7469 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z405 u80 80),Z4318,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5424 u106 106),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,⟨(R u124 Z3101 124),Z7612,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4602 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1455 124),(R Z5756 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,(R (R Z7194 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3460,Z7776,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z4930 u106 106),Z999,Z999⟩,⟨(R Z1787 u39 39),Z6378,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4077,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1140,(R Z5228 u106 106),Z1140,Z1140⟩,⟨Z1931,Z6797,Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4384,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1330,(R Z5475 u102 102),Z1330,Z1330⟩,⟨Z2219,(R (R Z6938 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7647 u24 24),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4740,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),Z5994,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7240,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4793,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6126,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2496 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z163,Z3847,Z163,Z163⟩,⟨Z1028,Z4969,Z1028,Z1028⟩,⟨Z1826,Z6586,Z1826,Z1826⟩,⟨(R Z2652 u60 60),(R (R Z7440 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4202,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1182,(R Z5293 u106 106),Z1182,Z1182⟩,⟨(R u103 Z2025 103),(R (R Z6828 u24 24) u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u63 Z3011 63),(R Z7530 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u27 Z529 27),Z4452,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1368 27),(R Z5566 u106 106),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2255,Z7019,Z2255,Z2255⟩,⟨Z3337,(R Z7704 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,Z4821,Z921,Z921⟩,⟨(R Z1658 u80 80),Z6226,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2519 113),Z7371,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,(R Z3939 u102 102),Z188,Z188⟩,⟨(R u29 Z1051 29),(R Z5012 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z6756,Z1848,Z1848⟩,⟨Z2744,(R (R Z7457 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z385,Z4260,Z385,Z385⟩,⟨Z1235,(R Z5375 u106 106),Z1235,Z1235⟩,⟨(R u103 Z2061 103),Z6849,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3089 124),Z7580,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u27 Z1419 27),(R Z5708 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z7080 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3401,Z7746,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z88,Z88⟩,⟨Z968,(R Z4870 u102 102),Z968,Z968⟩,⟨Z1735,(R (R Z6322 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4022 u106 106),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1118 u24 24),Z5208,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,(R (R Z6785 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u56 Z2846 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4334 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨Z2161,(R (R Z6886 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u126 Z3195 126),(R Z7631 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z595,(R Z4651 u106 106),Z595,Z595⟩,⟨(R u124 Z1459 124),(R (R Z5797 u102 102) u106 106),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2334 45),(R (R Z7198 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z7797,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z4939,Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z6414,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z4082,Z300,Z300⟩,⟨Z1145,Z5237,Z1145,Z1145⟩,⟨Z1943,Z6803,Z1943,Z1943⟩,⟨(R u113 Z2939 113),Z7491,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,(R Z4394 u106 106),Z488,Z488⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2231,(R (R Z6942 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7661 u24 24),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4745,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨Z2466,(R Z7271 u64 64),Z2466,Z2466⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6154,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7335 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z167,Z3861,Z167,Z167⟩,⟨Z1032,Z4974,Z1032,Z1032⟩,⟨Z1830,Z6658,Z1830,Z1830⟩,⟨(R u124 Z2669 124),(R (R Z7444 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4215,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1194,Z5322,Z1194,Z1194⟩,⟨(R u103 Z2029 103),Z6832,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3028 124),(R Z7551 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,(R Z4518 u102 102),Z542,Z542⟩,⟨(R u27 Z1375 27),(R Z5599 u102 102),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u124 Z2274 124),(R (R Z7038 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3355,(R Z7711 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z4831 u106 106),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z7383,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z192,Z3984,Z192,Z192⟩,⟨(R u93 Z1077 93),(R Z5023 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R (R Z6764 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u126 Z2769 126),(R (R Z7461 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z392,Z4275,Z392,Z392⟩,⟨Z1244,(R Z5385 u102 102),Z1244,Z1244⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,⟨(R u124 Z3093 124),Z7584,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z573,(R Z4564 u106 106),Z573,Z573⟩,⟨Z1427,(R (R Z5718 u102 102) u106 106),Z1427,Z1427⟩,⟨(R u109 Z2317 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,Z7751,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z986 u91 91),Z4889,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6338 u16 16) u80 80),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2556 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4031,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1124,(R Z5213 u102 102),Z1124,Z1124⟩,⟨Z1868,(R (R Z6789 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4349,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z5454,Z1316,Z1316⟩,⟨Z2199,Z6906,Z2199,Z2199⟩,⟨(R u126 Z3202 126),(R Z7637 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z605,(R Z4656 u106 106),Z605,Z605⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z7203 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1016,(R Z4945 u106 106),Z1016,Z1016⟩,⟨(R u103 Z1808 103),(R Z6466 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4094 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1160,Z5258,Z1160,Z1160⟩,⟨(R u103 Z2004 103),Z6808,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7500 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4402,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1347,(R Z5514 u106 106),Z1347,Z1347⟩,⟨Z2238,Z6954,Z2238,Z2238⟩,⟨Z3318,(R Z7667 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4771,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1505 29),(R Z6054 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R (R Z7294 u16 16) u80 80),Z2473,Z2473⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z767,Z4778,Z767,Z767⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6086,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2484 u80 80),(R (R Z7299 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z150,Z3826,Z150,Z150⟩,⟨Z1021,Z4955,Z1021,Z1021⟩,⟨Z1819,Z6534,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z4102,Z331,Z331⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5268 u102 102),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u103 Z2011 103),Z6815,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7512,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z513,(R Z4435 u102 102),Z513,Z513⟩,⟨Z1355,Z5536,Z1355,Z1355⟩,⟨Z2243,(R Z6991 u64 64),Z2243,Z2243⟩,⟨Z3324,(R (R Z7686 u24 24) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,Z4808,Z894,Z894⟩,⟨Z1647,Z6182,Z1647,Z1647⟩,⟨(R u113 Z2512 113),Z7345,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨Z1038,Z4985,Z1038,Z1038⟩,⟨Z1835,Z6724,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R Z4227 u106 106),Z360,Z360⟩,⟨Z1199,Z5335,Z1199,Z1199⟩,⟨(R u56 Z2044 56),Z6839,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3082 124),(R Z7570 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z556,(R Z4528 u106 106),Z556,Z556⟩,⟨(R (R u27 Z1383 27) u31 31),(R Z5610 u106 106),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u124 Z2285 124),(R (R Z7071 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3384,Z7733,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z4852 u106 106),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3998,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,Z5193,Z1101,Z1101⟩,⟨Z1857,(R Z6778 u64 64),Z1857,Z1857⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7466 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z402,Z4296,Z402,Z402⟩,⟨(R Z1252 u120 120),Z5420,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2144,Z6866,Z2144,Z2144⟩,⟨(R u124 Z3098 124),(R Z7604 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z581,(R (R Z4596 u102 102) u106 106),Z581,Z581⟩,⟨(R u124 Z1452 124),Z5738,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7769,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z4926,Z993,Z993⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4066,Z285,Z285⟩,⟨Z1135,Z5224,Z1135,Z1135⟩,⟨(R Z1894 u39 39),(R Z6794 u24 24),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z471 14),Z4377,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1325,(R Z5464 u102 102),Z1325,Z1325⟩,⟨(R Z2212 u47 47),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7643 u24 24),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4736,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7231 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3501,(R Z7826 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4789,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z160,Z3841,Z160,Z160⟩,⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1823,Z6562,Z1823,Z1823⟩,⟨Z2626,(R (R Z7437 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),Z4194,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1179,(R Z5279 u102 102),Z1179,Z1179⟩,⟨(R u103 Z2021 103),(R Z6820 u24 24),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2987 124),(R Z7521 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u27 Z522 27),Z4447,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1359,(R (R Z5552 u102 102) u106 106),Z1359,Z1359⟩,⟨Z2249,Z7009,Z2249,Z2249⟩,⟨Z3328,Z7691,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4817 u102 102),Z907,Z907⟩,⟨(R Z1655 u80 80),Z6206,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z7358,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3885,Z185,Z185⟩,⟨Z1042,(R Z5005 u106 106),Z1042,Z1042⟩,⟨Z1845,Z6753,Z1845,Z1845⟩,⟨(R Z2731 u125 125),(R (R Z7454 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4235,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1230,Z5363,Z1230,Z1230⟩,⟨Z2048,Z6843,Z2048,Z2048⟩,⟨(R u124 Z3086 124),(R Z7576 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4533,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u27 Z1415 27),(R Z5620 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2298 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3393,Z7741,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),(R Z4861 u106 106),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1730,(R (R Z6310 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z5199 u102 102),Z1114,Z1114⟩,⟨Z1861,(R (R Z6782 u16 16) u80 80),Z1861,Z1861⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5425,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R Z6873 u64 64),Z2152,Z2152⟩,⟨(R u124 Z3102 124),Z7613,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4604 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1456,(R Z5769 u106 106),Z1456,Z1456⟩,⟨(R u45 Z2330 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7777,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4931,Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z6386,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4078,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1142,Z5229,Z1142,Z1142⟩,⟨Z1936,Z6799,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4385 u102 102),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1332,(R Z5476 u102 102),Z1332,Z1332⟩,⟨Z2220,(R (R Z6939 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4741,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6002,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7257,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4794,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u49 Z2499 49),(R Z7320 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z164,Z3848,Z164,Z164⟩,⟨Z1029,(R Z4970 u102 102),Z1029,Z1029⟩,⟨Z1827,Z6630,Z1827,Z1827⟩,⟨(R u124 Z2662 124),(R (R Z7441 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨Z1183,Z5298,Z1183,Z1183⟩,⟨(R u103 Z2026 103),Z6829,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R Z7538 u64 64),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨Z530,Z4514,Z530,Z530⟩,⟨(R u27 Z1369 27),(R Z5567 u106 106),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2257,(R Z7021 u64 64),Z2257,Z2257⟩,⟨Z3339,Z7705,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨Z1659,(R (R Z6234 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z7376 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3950,Z189,Z189⟩,⟨(R u29 Z1056 29),(R Z5014 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1849,Z6758,Z1849,Z1849⟩,⟨(R u56 Z2746 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z386,Z4262,Z386,Z386⟩,⟨Z1238,Z5376,Z1238,Z1238⟩,⟨(R u103 Z2063 103),Z6850,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3090 124),Z7581,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z567,(R Z4556 u102 102),Z567,Z567⟩,⟨(R u27 Z1421 27),(R Z5710 u106 106),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2313 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R Z7747 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z983 u91 91),(R Z4871 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1736,(R (R Z6326 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4025,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1119 u24 24),Z5209,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,(R (R Z6786 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u56 Z2852 56),(R (R Z7475 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,(R Z5434 u102 102),Z1309,Z1309⟩,⟨Z2189,(R (R Z6902 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u126 Z3196 126),(R Z7632 u64 64),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z599,(R Z4652 u106 106),Z599,Z599⟩,⟨(R Z1460 u91 91),(R Z5802 u102 102),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7199 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3467,Z7798,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1010 u24 24),Z4941,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1797 103),Z6422,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z302,Z4083,Z302,Z302⟩,⟨Z1146,(R Z5238 u102 102),Z1146,Z1146⟩,⟨Z1947,(R Z6805 u64 64),Z1947,Z1947⟩,⟨(R Z2942 u125 125),Z7494,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z499,(R Z4396 u106 106),Z499,Z499⟩,⟨Z1342,Z5510,Z1342,Z1342⟩,⟨Z2235,(R (R Z6943 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u126 Z3306 126),(R Z7662 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4746,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z6034,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z7273,Z2467,Z2467⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z6158,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7336 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z1033,Z4980,Z1033,Z1033⟩,⟨Z1831,Z6666,Z1831,Z1831⟩,⟨(R u124 Z2674 124),(R (R Z7445 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z347,Z4216,Z347,Z347⟩,⟨Z1195,Z5327,Z1195,Z1195⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,⟨(R u124 Z3033 124),Z7552,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z543,(R Z4520 u102 102),Z543,Z543⟩,⟨(R u27 Z1376 27),(R Z5601 u106 106),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2275,(R (R Z7053 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3357,(R Z7717 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4832,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6270,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7387 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z3986,Z193,Z193⟩,⟨(R u93 Z1082 93),(R Z5024 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z6769,Z1853,Z1853⟩,⟨(R u126 Z2778 126),(R (R Z7462 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z395,Z4276,Z395,Z395⟩,⟨Z1248,(R Z5397 u106 106),Z1248,Z1248⟩,⟨(R u45 Z2084 45),Z6857,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3094 124),Z7585,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z574,Z4568,Z574,Z574⟩,⟨Z1430,(R Z5719 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2318 109),Z7180,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,(R Z7753 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z988 u91 91),Z4921,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6342 u16 16) u80 80),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2557 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z266,Z4032,Z266,Z266⟩,⟨Z1125,(R Z5215 u106 106),Z1125,Z1125⟩,⟨Z1869,(R (R Z6790 u16 16) u80 80),Z1869,Z1869⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7479 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨Z1318,(R Z5455 u102 102),Z1318,Z1318⟩,⟨Z2205,Z6913,Z2205,Z2205⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7639 u24 24),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z606,Z4674,Z606,Z606⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5962,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7210,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3493,(R Z7811 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1017,Z4946,Z1017,Z1017⟩,⟨(R u103 Z1809 103),Z6494,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4095 u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,(R Z5259 u102 102),Z1167,Z1167⟩,⟨(R u103 Z2007 103),Z6809,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7501 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4403,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1348,Z5515,Z1348,Z1348⟩,⟨Z2239,Z6960,Z2239,Z2239⟩,⟨Z3319,(R Z7668 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6058,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2475,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2475,Z2475⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30842 ok30842)
