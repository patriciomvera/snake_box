import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309933) (lf 1153029266679037972) (lf 155653)) (node (lf 90068884478223274941366282) (lf 864786795630952494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 6715398563727063498796) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936173) (lf 1130531059349127182) (lf 17248936173) (lf 17248936173))) (node (node (lf 9731907719) (lf 138548129792035) (lf 1044925280483475492) (lf 9731907719)) (node (lf 64325255864341) (lf 6715389547731715719196) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 9371810776238875213870) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 1062940781927301158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3422724115) (lf 17046986878) (lf 936857580050448454) (lf 3422724115)) (node (lf 2056383) (lf 94568603549726) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1008906378532208694) (lf 15101321375) (lf 15101321375)) (node (lf 3260675) (lf 127553751547992) (lf 3260675) (lf 3260675))) (node (node (lf 52228882882575) (lf 117660831105102) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377247941) (lf 9298122870339612098590) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 698136016694919176) (lf 7986864231) (lf 7986864231)) (node (lf 3522869) (lf 9076842994153359736840) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3187075) (lf 7305739397988488773654) (lf 1335431)) (node (lf 103915460010125) (lf 918834389206007862) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 9371756731943835041836) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986913395) (lf 1130531059751780372) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 1134992876326379548) (lf 1044926379995103270) (lf 95117487743115)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 9298122879135705120814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999036600) (lf 1130538758749208632) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14295474325) (lf 819750800632234030) (lf 1062963868517204048) (lf 14295474325)) (node (lf 4094009373) (lf 774706002561171486) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 954868679756595264) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162383) (lf 1130537662458789992) (lf 3162383) (lf 3162383))) (node (node (lf 1286289) (lf 1144052852273938467) (lf 1286289) (lf 1286289)) (node (lf 5436399685) (lf 112161863598126) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 936833943771676680) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 1153035863212032012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 107213926793251) (lf 9003056025554968707094) (lf 10000343173)) (node (lf 61026049810471) (lf 123154966773838) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329734800) (lf 8265060173910305767468) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662517) (lf 140754333909014) (lf 16443662517) (lf 16443662517))) (node (node (lf 7527046286980976582788) (lf 954870333990141982) (lf 936849883469054008) (lf 7527046286980976582788)) (node (lf 7010591510958326464662) (lf 7896026204447548293148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 918833285265195060) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 1130537660042870852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 963869282075697204) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 7527082316872943042590) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 963882476215320652) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1152998479547695112) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 783713206245113886) (lf 1351717) (lf 1351717)) (node (lf 7047159889) (lf 112162400469046) (lf 7047159889) (lf 7047159889)) (node (lf 68726792429613) (lf 698136016963354636) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490133) (lf 828740402667782158) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764852231) (lf 98965710725172) (lf 882795692824231972) (lf 4764852231)) (node (lf 3691421747) (lf 9297870667660967264284) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 9372080991117006307372) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 1130533259848810532) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 783705509597364358) (lf 12886237248) (lf 9002902928456405270596) (lf 783705509597364358)) (node (lf 12953526453) (lf 9371864809538799108124) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 9298167918430513791028) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 140750776918086) (lf 17249067201) (lf 17249067201))) (node (node (lf 101165137297544) (lf 1008911876090257472) (lf 101165137297544) (lf 101165137297544)) (node (lf 17114325151) (lf 9371810767442782191646) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 1144031961552699470) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711))) (node (node (lf 10846928735012479320070) (lf 14228258900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162635) (lf 14227767374) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298226494919463764140) (lf 140747891376140) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 1153030366190682132) (lf 155659)) (node (lf 11745452171) (lf 963865987433283630) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 7822203208151649861676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936145) (lf 1130538755930636302) (lf 17248936145) (lf 17248936145))) (node (node (lf 2885787659) (lf 139651064135806) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 93091568025198314593337364) (lf 7822194192156302082076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 8265060175009817395246) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 1130538757541249062) (lf 16577896633) (lf 16577896633))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 1044943972181147718) (lf 12013707411)) (node (lf 1400987) (lf 112160789856286) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 9298113876334496874550) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3449251) (lf 130852286480472) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399822) (lf 963886881576763476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878448541828) (lf 95669054717996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 698140414741495816) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 1153055654153191432) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7674728322658879438870) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 1144014370574942262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364581849158054887438) (lf 8264961094718503436332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577880243) (lf 140747891441684) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835723) (lf 774708756708950046) (lf 1153052357631524902) (lf 112711552835723)) (node (lf 31339772796951) (lf 7084360458003596869660) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288983) (lf 7527091336166825705524) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 891820488761327684) (lf 2072827) (lf 2072827))) (node (node (lf 99516339626117) (lf 95668451000366) (lf 140751447720016) (lf 99516339626117)) (node (lf 12953559213) (lf 9297933719155262193694) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 1144019866924728384) (lf 876611) (lf 876611)) (node (lf 3195157) (lf 1099008061853302892) (lf 3195157) (lf 3195157))) (node (node (lf 1581201) (lf 774704907478728732) (lf 1581201) (lf 1581201)) (node (lf 5973352519) (lf 123156980039726) (lf 5973352519) (lf 5973352519)) (node (lf 7449976939) (lf 1044920334828765192) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 675618015336906766) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 86871082819614) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 131403384971431) (lf 1144030863249358932) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 963864884029276204) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1130511269615927332) (lf 16980549813) (lf 16980549813))) (node (node (lf 25840603750407) (lf 1144001175226966046) (lf 1062950674377670712) (lf 25840603750407)) (node (lf 9076653869361651826838) (lf 7527136358968959959068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 9298077846437966217268) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 936857584546742342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429642887) (lf 954863182198366262) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 9297969747952281223198) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 7896161338824648720460) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 7305577260705321746440) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927599370608674) (lf 918821195066474526) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101460473105837752328) (lf 12885540928) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15906726093) (lf 747682759690207244) (lf 15906726093) (lf 15906726093)) (node (lf 3539287) (lf 882783598196326414) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597689991) (lf 105562780467235) (lf 891802892078989348) (lf 9597689991)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 819750794927980590) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880279) (lf 140748495216676) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 1335374) (lf 8707800059272789360708) (lf 79724190736521)) (node (lf 516157) (lf 1134992876326469660) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 864791189248278582) (lf 6510338135) (lf 6510338135)) (node (lf 17249050849) (lf 1044949473161969744) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302683) (lf 1144019869408149568) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 9298077834343338311710) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 8265105231896812109908) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 7674737322161552801800) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952352403462) (lf 17046831230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 17046683726) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 738675560569667598) (lf 69826438291535) (lf 69826438291535)) (node (lf 3228003) (lf 7305649324896429572116) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 1153055654958497812) (lf 77978150488493595035746308)) (node (lf 3020251173) (lf 864790094165835828) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 9371729710346070769708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248886993) (lf 1130493676355878932) (lf 17248886993) (lf 17248886993))) (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 1153022670817132582) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 963865983540903982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985321) (lf 1130512370469748792) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190509587) (lf 878307491996762156) (lf 140750776631366) (lf 46731190509587)) (node (lf 1548349) (lf 123155906297886) (lf 1548349) (lf 1548349)) (node (lf 193520556818520) (lf 9371954895824997842998) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178761) (lf 138005219033176) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 1144030862041055299) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5839118407) (lf 11543363628) (lf 5839118407) (lf 5839118407)) (node (lf 15638257863) (lf 747682759421771784) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 7305793435686459179020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 1062952877763625100) (lf 1135012668878323776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 864785691690139692) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 1130494776001740822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112711552868493) (lf 878300893987373086) (lf 8781532985775163473976) (lf 112711552868493)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 8264961099116549947444) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 107762542116932) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1135002771930857507) (lf 1062977062656868440) (lf 1237015)) (node (lf 16980091061) (lf 7527055295275178770462) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9371900858127027437632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 1130537662861443182) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 864776900026302492) (lf 303139) (lf 303139)) (node (lf 5973270537) (lf 105565196386356) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 1071941932593037320) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 7305649321597894688782) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 1179715) (lf 8781397866791225835556) (lf 13221798021)) (node (lf 1071952929991475342) (lf 6420178592157042720796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 7896161321232462676012) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 1130517866685792292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961593105864873598982) (lf 11677491246) (lf 1153049060304551992) (lf 9961593105864873598982)) (node (lf 1405158271937331252) (lf 8265006121918684200988) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1663131) (lf 1008905279020580916) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 1044943975603830854) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7896026205551422750854) (lf 918841539252813888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 8264961087021922041886) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 8265105227498765598796) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 675614716802023432) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 1144001176435408926) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181295691) (lf 138551351017536) (lf 7181295691) (lf 7181295691)) (node (lf 15906676941) (lf 1130517865075179532) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 1153030365788028942) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134610055) (lf 112163273441356) (lf 9076689887159191650340) (lf 10134610055)) (node (lf 16308953267) (lf 10469621788) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 9297978763947629002798) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 1130511269750145062) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940559) (lf 14362894422) (lf 1062957271447437380) (lf 14026940559)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 9371810780636921724982) (lf 6376054863) (lf 6376054863)) (node (lf 141304224555201) (lf 1130533262801600592) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1279038238836817932) (lf 954875284275494988) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 680003) (lf 1008893184392675358) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9371954912317672259668) (lf 16443547813) (lf 16443547813)) (node (lf 3309873) (lf 9076689871766028861448) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981531652258) (lf 864785696119324716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12248998395249496195084) (lf 139652204838996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943791) (lf 882790748645785614) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 7305658332095684329492) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 8560027923010472411158) (lf 1335429)) (node (lf 3020201997) (lf 1008905282241953844) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 810742496161595436) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753462198480) (lf 891797948303196180) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 24740957888517) (lf 85767142006812) (lf 9002902911963730853926) (lf 24740957888517)) (node (lf 134702322458773) (lf 7527055294175667142684) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 8265096203806836424750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 1130531062167699512) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12147925139) (lf 107213927071788) (lf 1153051260267364422) (lf 12147925139)) (node (lf 8389140541) (lf 6641602572536254922782) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 7896125303430559924288) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 1062977065811017832) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1135024762163740739) (lf 1302673) (lf 1302673)) (node (lf 117661100425350) (lf 139649520484396) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 882790748243132424) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 7674737324360576057356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 1153035863883120662) (lf 2483200005)) (node (lf 7449468971) (lf 1135019265948090444) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 9298023798844391161900) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 137998776336406) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112711552966797) (lf 918841536971112478) (lf 891813887195267128) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 7822284277342989189172) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 1062957274601717828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 47830836371463) (lf 878307492533633076) (lf 140753326932056) (lf 47830836371463)) (node (lf 9298023808193998979228) (lf 8264925058224903012382) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876163) (lf 9298167925027583557696) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 140754334695542) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 1134992877669023772) (lf 1351843) (lf 1351843)) (node (lf 5436383241) (lf 123157382692916) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 1130538755527983112) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 8781388847497343172622) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617319431) (lf 95668451541038) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 4362461229) (lf 7526983236581629083676) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158293) (lf 8265105209906579554348) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975260759) (lf 1044925283906158628) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938911371) (lf 12080144436) (lf 891820484265033796) (lf 96217938911371)) (node (lf 12416639157) (lf 7822338307344378200092) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 9298113875234985246772) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 1071965573368102982) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416376969) (lf 954868679756480547) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 7822284265248361283614) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1135023662652096590) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1153011673687425032) (lf 3326245) (lf 3326245))) (node (node (lf 1026915284114751620) (lf 12214992950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 117661435084876) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1130531059214909452) (lf 15906480301) (lf 15906480301)) (node (lf 3375457) (lf 1071934784022446094) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 116561319952468) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 64325255864371) (lf 138548935098396) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 7822284274044454305838) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1130517866820010022) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14026940553) (lf 15033983072) (lf 1153049061109858372) (lf 14026940553)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 9298077847537477845046) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 1130538760359821392) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 116553870327843) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 8265096195010743402526) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 9372081014206750490710) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 1153035862943596552) (lf 3391797) (lf 3391797))) (node (node (lf 1400875) (lf 1135001673762045996) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 138553498501216) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1130517865209397262) (lf 140203773485231) (lf 140203773485231)) (node (lf 3178861) (lf 7305739396888977145876) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 7674737328758622568468) (lf 548869)) (node (lf 11745468587) (lf 918829991159496750) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 7084333445201925619756) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 1062934733740933134) (lf 16040960209) (lf 16040960209))) (node (node (lf 9731907717) (lf 138549405024380) (lf 1098968476817227812) (lf 9731907717)) (node (lf 64324987297813) (lf 7084324429206577840156) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 918829986730311726) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 1130533259983028262) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5570207763) (lf 17046683715) (lf 8560226107782356140102) (lf 5570207763)) (node (lf 1466539) (lf 95668115193886) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1144014369366589494) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 138004279394392) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850382935736334) (lf 138546787237923) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747289221) (lf 9371909846634584522782) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1130481580922486792) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 1153049057083326472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3219847) (lf 828744800714293270) (lf 1597575)) (node (lf 130303739076749) (lf 100065222443062) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 7084369473998944649260) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679219) (lf 1062934734143586324) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787531) (lf 1144000075715338268) (lf 1071947978161979430) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 9297942725255005323292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 9371909855430677545006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864818872) (lf 140749837393976) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12147925125) (lf 864786790463569966) (lf 1071971067906162768) (lf 12147925125)) (node (lf 8389107757) (lf 7822194193255813709854) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 963875879145553984) (lf 827459) (lf 827459)) (node (lf 3211535) (lf 1130538761970434152) (lf 3211535) (lf 3211535))) (node (node (lf 1581213) (lf 1144052852273938499) (lf 1581213) (lf 1581213)) (node (lf 5973270597) (lf 11677581358) (lf 5973270597) (lf 5973270597)) (node (lf 197919140266084) (lf 1130517864806744072) (lf 197919140266084) (lf 197919140266084)) (node (lf 3375433) (lf 1044912086343942156) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 107214463729699) (lf 9076843001849941131286) (lf 11074084997)) (node (lf 61026049810447) (lf 138548129792078) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 9298077842039919706156) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 747687708499165220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 963857187447791646) (lf 8560226100085774745656) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8264961085922410414108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 7822338320538517733428) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 140750642962500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282224791) (lf 1008905279020367907) (lf 12282224791) (lf 12282224791)) (node (lf 8523358271) (lf 810734799580200990) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1008918473160114252) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 6124958618387998687240) (lf 3359007) (lf 3359007))) (node (node (lf 29140078338053) (lf 810734804009386014) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973352457) (lf 12214452278) (lf 5973352457) (lf 5973352457)) (node (lf 68726792233005) (lf 698139315498287116) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359063) (lf 1153022669206519822) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617434119) (lf 107214464483380) (lf 8560172045895129923620) (lf 2617434119)) (node (lf 3557187603) (lf 9371657643955939688476) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 8264952088618760306734) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13798732086116386390070) (lf 1071946881670430756) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 783713206245908618) (lf 12885450816) (lf 1153030369411907652) (lf 783713206245908618)) (node (lf 12953526453) (lf 954848888547295260) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 9371954894725486215220) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 140754334302278) (lf 17249067233) (lf 17249067233))) (node (node (lf 237595) (lf 1135012667535654947) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 918821190637289502) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1135030259721961550) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 882780299661443080) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912193109418018) (lf 14362476630) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388921869) (lf 14362001486) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 140746884603916) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 7305586274501646270484) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 936830092259754004) (lf 548875)) (node (lf 15772016811) (lf 1135002773273673774) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 7895990184446622285868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919785) (lf 140754333843470) (lf 17248919785) (lf 17248919785))) (node (node (lf 5033271307) (lf 711654505380560924) (lf 7305739406784581795878) (lf 5033271307)) (node (lf 99517816152213) (lf 7895981168451274506268) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 140748629434406) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 810742494416699427) (lf 1062958370959065158) (lf 7748434236364146507923)) (node (lf 2056363) (lf 10603839518) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 9371900852629469298742) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 138004682096728) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276495052932) (lf 98967589650476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1130485978969063432) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7674584201973245181964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3441021) (lf 882787996242837526) (lf 1089541)) (node (lf 1062944631225090188) (lf 918839886764146752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 9297978762848117375020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 140754333892628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743109) (lf 878296495940796446) (lf 7305793459875714990136) (lf 95117487743109)) (node (lf 65424767508531) (lf 7527082315773431414812) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288981) (lf 819754093462863924) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670533) (lf 107214061289518) (lf 1153049061915164752) (lf 117108525670533)) (node (lf 16980123837) (lf 9371720695450234617886) (lf 16980123837) (lf 16980123837)) (node (lf 876579) (lf 7896161332227578953792) (lf 876579) (lf 876579)) (node (lf 3277077) (lf 1130537662727225452) (lf 3277077) (lf 3277077))) (node (node (lf 1843345) (lf 783712106733486108) (lf 1843345) (lf 1843345)) (node (lf 7047094343) (lf 138550143057966) (lf 7047094343) (lf 7047094343)) (node (lf 7315742795) (lf 1130531058946473992) (lf 7315742795) (lf 7315742795)) (node (lf 3440973) (lf 9076473702282449567758) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221601413) (lf 107212988088350) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 131403384938639) (lf 1144052853481914492) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1008900880974069804) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 891802896575283236) (lf 16443547861) (lf 16443547861))) (node (node (lf 43432789794823) (lf 11544059948) (lf 1071957873766629432) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 864776895597117468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9371864822732938641460) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1130517868967493702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429905047) (lf 963870381587324982) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 9371756724247253647390) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 8265096220299510841420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 666607517547266056) (lf 3490079) (lf 3490079))) (node (node (lf 10773348923200854310916) (lf 86871082909726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302231115) (lf 116561118134336) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 882790748511567884) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 1153029266276384782) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 105564056191040) (lf 8560181053094384680996) (lf 10134560903)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 7822239238048180518958) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 140754334023716) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 1597518) (lf 8781587035567761784900) (lf 9731956877)) (node (lf 1007677) (lf 1144000075715428380) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 7822284278442500816950) (lf 6510338127) (lf 6510338127)) (node (lf 17249050817) (lf 1130531063778312272) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 9371864810638310735902) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9298122900026426048596) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 891787498916200456) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 783720902826508332) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 117661971955796) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 747682759824424974) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260771) (lf 7674584206371291693076) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 7305649325995941199894) (lf 1106053)) (node (lf 3020251149) (lf 918833289694380084) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139655) (lf 6715425585324827770924) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153052362330144976) (lf 1130494775867523092) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1155085) (lf 13087506460) (lf 882796792335859750) (lf 1155085)) (node (lf 134702591025317) (lf 6641611578635998052380) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1008901980485697582) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985273) (lf 1130517868027969592) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190509573) (lf 918828892922937388) (lf 9003056051943247773766) (lf 46731190509573)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 9372080996614564446262) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 17181139032) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 1144030866671910996) (lf 1302685) (lf 1302685)) (node (lf 5302181895) (lf 116559775957036) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 1130494775062216712) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 9002902903167637831702) (lf 1409392645)) (node (lf 1433647) (lf 1144019868133081152) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 7822284272944942678060) (lf 5436465229) (lf 5436465229)) (node (lf 68727329300565) (lf 1130504671606538262) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 95118293049477) (lf 864780749256523806) (lf 9076680890955053170744) (lf 95118293049477)) (node (lf 65424633258007) (lf 8264952078723155656732) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007699) (lf 9297978767246163886132) (lf 1007699) (lf 1007699)) (node (lf 1711436586065756220) (lf 138001863344196) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 30238650327059) (lf 1135002774548742190) (lf 1071984262045827160) (lf 30238650327059)) (node (lf 12684992669) (lf 783713201815928862) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 8265105220901695832128) (lf 1892581) (lf 1892581)) (node (lf 3293463) (lf 1130538762373087342) (lf 3293463) (lf 3293463))) (node (node (lf 319523) (lf 918820095554846748) (lf 319523) (lf 319523)) (node (lf 7047012361) (lf 112162266251316) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 1130534357481406472) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 7674584203072756809742) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 1597584) (lf 1153012775078117412) (lf 1105927)) (node (lf 1071961176664260750) (lf 6641539521041959993372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 8265096202707324796972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 90170356072484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387275) (lf 13087653934) (lf 1153051259327840312) (lf 96216999387275)) (node (lf 171527639580724) (lf 9298023790048298139676) (lf 171527639580724) (lf 171527639580724)) (node (lf 9224371956932425629850) (lf 1135006070466002996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 1130531063107223622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10134659209) (lf 105558351282211) (lf 10134659209) (lf 10134659209)) (node (lf 12953575599) (lf 9297978755151535980574) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 9371954907919625748556) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1153003977105915912) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565637) (lf 11543904300) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214667) (lf 139650862661696) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 85221547114508) (lf 15906676909) (lf 15906676909)) (node (lf 3490139) (lf 936826793724870670) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208351879) (lf 9664315459) (lf 1153030367264423972) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 9371765740242601426990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 891803996086911014) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 15033172003) (lf 1071964470836396100) (lf 9731940489)) (node (lf 1548467) (lf 9371900838335818137628) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 918834384776822838) (lf 8523604055) (lf 8523604055)) (node (lf 2105569) (lf 1071971070926241872) (lf 2105569) (lf 2105569))) (node (node (lf 1279055281468424212) (lf 963882476215304259) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1614019) (lf 1134993975838097438) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 9372081013107238862932) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 1153030365385375752) (lf 3195187) (lf 3195187))) (node (node (lf 1035923583015338118) (lf 918828891647868972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 123159664394326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 891797947900542990) (lf 17114718439) (lf 17114718439)) (node (lf 3211625) (lf 747678907909849108) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3277175) (lf 9076536757075279380502) (lf 1597573)) (node (lf 7315234853) (lf 1135006071808557108) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806735) (lf 7822230229749414133804) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462165712) (lf 1130512368053829652) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 42333143932933) (lf 954848888547205148) (lf 1153030367398641702) (lf 42333143932933)) (node (lf 6936804533563976614036) (lf 783712102304301084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 9298113871936450363438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153056760913526968) (lf 1062950677531951160) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14295408787) (lf 954857684640038947) (lf 1153052359779008582) (lf 14295408787)) (node (lf 4094074925) (lf 6715389548831227346974) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 8265060184905422045248) (lf 17248821471) (lf 17248821471)) (node (lf 3195149) (lf 1130533264412213352) (lf 3195149) (lf 3195149))) (node (node (lf 1581215) (lf 1144031961552699459) (lf 1581215) (lf 1581215)) (node (lf 126457193447558) (lf 98967723868206) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 1130511267736879112) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 891789697939456012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 1044917583902081046) (lf 4630683653)) (node (lf 3154436111) (lf 1144026465202847820) (lf 3154436111) (lf 3154436111)) (node (lf 15101206733) (lf 9371810775139363586092) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 1130531059885998102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6346382602072256233604) (lf 86866653634590) (lf 9002902921859335503928) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 8265006135112823734324) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 1130533261996294212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47832447049751) (lf 107214463942708) (lf 140753461166168) (lf 47832447049751)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9371954901322555981888) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 7231754255613330292744) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 1144000076923781148) (lf 1368227) (lf 1368227)) (node (lf 7047159877) (lf 138550545711156) (lf 7047159877) (lf 7047159877)) (node (lf 68726792478797) (lf 140747891343368) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391829) (lf 747675609374965774) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 95667175841838) (lf 828752497295687716) (lf 4764803079)) (node (lf 20401471532) (lf 711654508266242076) (lf 20401471532) (lf 20401471532)) (node (lf 64327403610181) (lf 9298122878036193493036) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260727) (lf 1130531060825522212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96217938911367) (lf 12215148598) (lf 8560181070686570725444) (lf 96217938911367)) (node (lf 12953526455) (lf 7896125283639350624284) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 9371900851529957670964) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 1130534361642156102) (lf 17249067261) (lf 17249067261))) (node (node (lf 1220745) (lf 954868679756505152) (lf 1220745) (lf 1220745)) (node (lf 17114325175) (lf 7896071241543333707806) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1144030862041055310) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1153012773199069192) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 12886081600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772246155) (lf 123158993305676) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 1062934733606715404) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 1107963581578280974) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 117657408553027) (lf 9002947946860493013028) (lf 13356032135)) (node (lf 64324987412501) (lf 139648446742556) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254355) (lf 7896071250339426730030) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421687) (lf 137999850078246) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 936828446616682632) (lf 16912769148) (lf 1153051260133146692) (lf 936828446616682632)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 9371864823832450269238) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 140751448268880) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 116553870327875) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 9298113863140357341214) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 9372081019704308629600) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 1044909887320686600) (lf 3424565) (lf 3424565))) (node (node (lf 3154485291) (lf 1144008873016803372) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 85221681332238) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195245) (lf 7305793440084505690132) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90119) (lf 3244399) (lf 891794095985967124) (lf 90119)) (node (lf 11611234443) (lf 95667175931950) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 7527055302971760164908) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936169) (lf 1071941932995690510) (lf 17248936169) (lf 17248936169))) (node (node (lf 79174032212100) (lf 138548129792067) (lf 1107975676206186532) (lf 79174032212100)) (node (lf 93089501971846011145191444) (lf 7527046286976412385308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 7822338317239982850094) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249001717) (lf 1071947981182058534) (lf 17249001717) (lf 17249001717))) (node (node (lf 3422740499) (lf 17047249022) (lf 8707800060372300988486) (lf 3422740499)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 7896161326730020814902) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 129752774836312) (lf 3350935) (lf 3350935))) (node (node (lf 10551960965571011592206) (lf 138546787237955) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276964839618) (lf 9371954882630858309662) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927719) (lf 698139315229851656) (lf 7449927719) (lf 7449927719)) (node (lf 3178809) (lf 1153051256106614792) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3375485) (lf 9076626829067826954262) (lf 1335435)) (node (lf 130304812884109) (lf 954863186225037366) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 819749695416352812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896979) (lf 1130537656821645332) (lf 7986896979) (lf 7986896979))) (node (node (lf 95118293049483) (lf 10940039198) (lf 140748629147686) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9371729701549977747484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 9371954891426951331886) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 140754334187576) (lf 1024123) (lf 1024123))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 1098992666073038928) (lf 14295408773)) (node (lf 8389107741) (lf 7895981169550786134046) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 1008911876090347584) (lf 827427) (lf 827427)) (node (lf 3244303) (lf 140754334580840) (lf 3244303) (lf 3244303))) (node (node (lf 1843357) (lf 711654512695427100) (lf 1843357) (lf 1843357)) (node (lf 7047012421) (lf 116559910174766) (lf 7047012421) (lf 7047012421)) (node (lf 1908967) (lf 85221278679048) (lf 1908967) (lf 1908967)) (node (lf 3244363) (lf 140746884317196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 13086867491) (lf 1153052356557783062) (lf 13221568645)) (node (lf 61026049777679) (lf 139647641436238) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 9371864818334892130348) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 1130504672546062372) (lf 16980549861) (lf 16980549861))) (node (node (lf 25840603750411) (lf 1134993975838007326) (lf 1153035866164822072) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 9297978754052024352796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 7896125296833490157620) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 140750642700356) (lf 2089087) (lf 2089087))) (node (node (lf 14429708439) (lf 1135006070465912884) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 7822230222052832739358) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1135019264605536332) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 1152999579059339272) (lf 3408159) (lf 3408159))) (node (node (lf 55528894341157) (lf 819742003264143390) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094281) (lf 117659958689846) (lf 7047094281) (lf 7047094281)) (node (lf 13429720636300764741676) (lf 738675560435449868) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3424599) (lf 7305793436785970806798) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 100066498052150) (lf 1153029267752779812) (lf 4764917767)) (node (lf 7717953587) (lf 94568469331996) (lf 7717953587) (lf 7717953587)) (node (lf 12544182333624451366932) (lf 7084369475098456277038) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13798700558169410289718) (lf 1130537657895387172) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 783713206245908614) (lf 13691543628) (lf 936856480538820676) (lf 783713206245908614)) (node (lf 1515701) (lf 963856087936253980) (lf 1515701) (lf 1515701)) (node (lf 16980353181) (lf 9372080995515052818484) (lf 16980353181) (lf 16980353181)) (node (lf 17249067201) (lf 114359611883600) (lf 17249067201) (lf 17249067201))) (node (node (lf 253979) (lf 1135012670153392192) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 7822338308443889827870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1144037459110920270) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 10847144907794593103878) (lf 15033565280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 15033172046) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 140754333827084) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162467) (lf 7674521155976508391444) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 1044916484390453268) (lf 286739)) (node (lf 15771984011) (lf 1144009972528431150) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 8264925065921484406828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 1130485979774369812) (lf 15906709713) (lf 15906709713))) (node (node (lf 5033287691) (lf 711654507528044572) (lf 828753596807315494) (lf 5033287691)) (node (lf 134702322573477) (lf 8264916049926136627228) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 9371864819434403758126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001657) (lf 140754334040102) (lf 17249001657) (lf 17249001657))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1071965570348023878) (lf 1220629)) (node (lf 2056347) (lf 116558836432926) (lf 2056347) (lf 2056347)) (node (lf 1585320401457315920) (lf 8265105215404137693238) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 134148673929304) (lf 3514795) (lf 3514795))) (node (node (lf 10671546511) (lf 1135023662652096579) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 100067101294636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 738675560167014408) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 7231952416195958210572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3473789) (lf 1153029266813255702) (lf 872488965)) (node (lf 1062952877763674252) (lf 105562780581952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 9371765739143089799212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 738675561106538518) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 783713199668355102) (lf 7674728341350577111096) (lf 112709673787525)) (node (lf 31339772698647) (lf 810733700068573212) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 7822239241346715402292) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 936856485035114564) (lf 2056435) (lf 2056435))) (node (node (lf 117110136348821) (lf 954858784151855150) (lf 1153052360450097232) (lf 117110136348821)) (node (lf 12685058221) (lf 6715398556030482104350) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 8265096213702441074752) (lf 942147) (lf 942147)) (node (lf 3162391) (lf 140753327054956) (lf 3162391) (lf 3162391))) (node (node (lf 1843393) (lf 810733704497758236) (lf 1843393) (lf 1843393)) (node (lf 5436399625) (lf 139649654702126) (lf 5436399625) (lf 5436399625)) (node (lf 7449960523) (lf 1062934733338279944) (lf 7449960523) (lf 7449960523)) (node (lf 3457357) (lf 1153003977508569102) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 1179683) (lf 747687704002871332) (lf 11074183301)) (node (lf 855780147877691534) (lf 86871887822876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1135001672419491884) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 1130512369127571492) (lf 16443547829) (lf 16443547829))) (node (node (lf 43433863667727) (lf 13087637548) (lf 1107986671322464312) (lf 43433863667727)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 954862082686828596) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 108862053744710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 7527091324072197799966) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 9298113888429124780108) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8559955857719852957704) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927598900822020) (lf 954849992085504030) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181279307) (lf 117660629778496) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 891797947766325260) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391835) (lf 891790797451083790) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 105562780491840) (lf 8781541981979301953572) (lf 11208302727)) (node (lf 16308936883) (lf 105563585773596) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 7896026214343152943150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783975) (lf 1130504672680280102) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956873) (lf 14228414548) (lf 1153035866970128452) (lf 9731956873)) (node (lf 1007679) (lf 7896161312436369653788) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 1062963871671484496) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269899) (lf 112163272900684) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 954849988058923038) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 9371909876321398472788) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 8560181037701221892104) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 810742500590780460) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 123159530176596) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 1130494775464869902) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309923) (lf 738671708655091732) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 7674584207470803320854) (lf 1138821)) (node (lf 7315234859) (lf 98965710815284) (lf 7315234859) (lf 7315234859)) (node (lf 44535523139599) (lf 7084360466799689891884) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753462198504) (lf 1130504671472320532) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 24740957888523) (lf 783712101566103580) (lf 1153029267886997542) (lf 24740957888523)) (node (lf 103915996881045) (lf 6715398554930970476572) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1144009971320078382) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580601) (lf 101165472350264) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 9076843028238220197958) (lf 46732801187861)) (node (lf 4362575917) (lf 139648580960286) (lf 4362575917) (lf 4362575917)) (node (lf 193520556769360) (lf 918839882334961728) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227913) (lf 17180876888) (lf 3227913) (lf 3227913))) (node (node (lf 10671595665) (lf 1008923970718318659) (lf 10671595665) (lf 10671595665)) (node (lf 98531217821735768159698950) (lf 123156845821996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 828747552714588168) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 882782498684698636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1153030366324899862) (lf 2483134469)) (node (lf 3154468903) (lf 112159850348620) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 7896071249239915102252) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 1130512368188047382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479093893) (lf 864777994370547742) (lf 1153029269094957112) (lf 112710479093893)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844098957338) (lf 7527136372163099492404) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065690684) (lf 1044942876092203076) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 47830836371475) (lf 1135002771931029550) (lf 1108013059601662040) (lf 47830836371475)) (node (lf 16980091053) (lf 7822203200455068467230) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 9298122889031309770816) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 140754334629998) (lf 3326231) (lf 3326231))) (node (node (lf 352291) (lf 85771571281948) (lf 352291) (lf 352291)) (node (lf 5973352517) (lf 12080234548) (lf 5973352517) (lf 5973352517)) (node (lf 16040943819) (lf 1098963530357309448) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 738668410120208398) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006706695) (lf 94567664214060) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 1071961176664227982) (lf 6715326497336932417564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 90168208588836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96216999387271) (lf 12080021539) (lf 1153052358839484472) (lf 96216999387271)) (node (lf 106115288719541) (lf 9371810766343270563868) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1144013269854961716) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 1062958374113345606) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237129) (lf 105558351306816) (lf 1237129) (lf 1237129)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 9372081008709192351820) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 7305649318299359805448) (lf 3260709) (lf 3260709))) (node (node (lf 810742502000967812) (lf 11678122030) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 13690847308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484301) (lf 137998105247756) (lf 16980484301) (lf 16980484301)) (node (lf 3539291) (lf 1153035863346249742) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 13087408206) (lf 936838888352776228) (lf 13355835527)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 7527136368864564609070) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 15033720928) (lf 1107993268392230980) (lf 114908697043081)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 7822338321638029361206) (lf 6376054815) (lf 6376054815)) (node (lf 2105537) (lf 1130534362313244752) (lf 2105537) (lf 2105537))) (node (node (lf 1279055281468424204) (lf 1135019264605519939) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1630403) (lf 1144001175227056158) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 9298167937122211463254) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277107) (lf 936823495189987336) (lf 3277107) (lf 3277107))) (node (node (lf 1035927981061849222) (lf 94567664304172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531337228) (lf 138552827412566) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 1130512367651176462) (lf 16040911023) (lf 16040911023)) (node (lf 3228009) (lf 8560036929110215540756) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 7305658333195195957270) (lf 1138823)) (node (lf 7315234829) (lf 1144013271063314484) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556295) (lf 8264952087519248678956) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753327947984) (lf 85222083985428) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 936839987864404006) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 7822203199355556839452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9371900848231422787630) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 1130534360702631992) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10537312389) (lf 954857684640227372) (lf 1153055658313941062) (lf 10537312389)) (node (lf 4094074909) (lf 7084324430306089467934) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 9298077853035035983936) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 1071984265065775208) (lf 3244301) (lf 3244301))) (node (node (lf 1843359) (lf 1135030259721961539) (lf 1843359) (lf 1843359)) (node (lf 1035945575395639430) (lf 100067235512366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 891797947497889800) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1153030365653811212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 1107967979624792086) (lf 4630814725)) (node (lf 7449468967) (lf 116557896908878) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 918828887218683948) (lf 14027432081) (lf 14027432081)) (node (lf 16980549875) (lf 1130534358420930582) (lf 16980549875) (lf 16980549875))) (node (node (lf 7526974222789667537028) (lf 107212987547678) (lf 9076689898154307928120) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 819740899323330588) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 9298023803242437673012) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 1071964473856475204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777044238822162438) (lf 954862082686615587) (lf 140753863868504) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 9371729702649489375262) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 9372081002112122585152) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 630578720528236552) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 10604380190) (lf 1400995) (lf 1400995)) (node (lf 5973254153) (lf 139650057355316) (lf 5973254153) (lf 5973254153)) (node (lf 68726792478765) (lf 140746616168456) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424597) (lf 1153012773601722382) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543626759) (lf 107214061830190) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 20401618988) (lf 7822131141761518780444) (lf 20401618988) (lf 20401618988)) (node (lf 48933972254741) (lf 9371909854331165917228) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162455) (lf 1062939682415673380) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 8707755023276515573828) (lf 6420178585566483398790)) (node (lf 12953526455) (lf 8265060165114212745244) (lf 12953526455) (lf 12953526455)) (node (lf 16980353237) (lf 8265105214304626065460) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 1130537660177088582) (lf 2105599) (lf 2105599))) (node (node (lf 1515669) (lf 954870336271843392) (lf 1515669) (lf 1515669)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1008923970718318670) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 1153022668803866632) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 13691387980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 138552156323916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 1130533258238197772) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 140747018534926) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 123156242235488) (lf 9076734923155465437220) (lf 1122313)) (node (lf 31339638464533) (lf 6420241642551826022428) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 8265006131814288850990) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323415) (lf 1044926383417786406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1204243) (lf 16912449603) (lf 1153052359644790852) (lf 1204243)) (node (lf 1564843) (lf 9371954881531346681884) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 954863182198456374) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 140751448006736) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 116561319460942) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 9371900839435329765406) (lf 5704884293) (lf 5704884293)) (node (lf 7047274567) (lf 698134917183275016) (lf 7047274567) (lf 7047274567)) (node (lf 3473717) (lf 1107960283043397640) (lf 3473717) (lf 3473717))) (node (node (lf 3020251147) (lf 810743600102408238) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323589) (lf 139654889193596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 137998239465486) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3244397) (lf 882786896731209748) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 8560181044298291658772) (lf 548871)) (node (lf 15772000427) (lf 954858788178526254) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 783720898397323308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927441) (lf 1130534357884059662) (lf 16040927441) (lf 16040927441))) (node (node (lf 1006739467) (lf 139647641436227) (lf 140748494929956) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 774704903049543708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 7896125293534955274286) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 1130534359494672422) (lf 16577896681) (lf 16577896681))) (node (node (lf 5570224147) (lf 783720904101576748) (lf 1153035867104346182) (lf 5570224147)) (node (lf 2056371) (lf 105563719991326) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 8265096208204882935862) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 138004547862616) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399830) (lf 963886874261880899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 954875284410613892) (lf 9372080983420424912926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798663) (lf 1130484879457419272) (lf 7986798663) (lf 7986798663)) (node (lf 3211577) (lf 1153052355618258952) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3391869) (lf 1153022669743390742) (lf 1597579)) (node (lf 846771849111306380) (lf 1135007171320184886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 7822239236948668891180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1130538756333289492) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 10603749406) (lf 9003056034351061729318) (lf 112710479093899)) (node (lf 1499191) (lf 6715425576528734748700) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9372080992216517935150) (lf 5973401685) (lf 5973401685)) (node (lf 1040507) (lf 891820483057057819) (lf 1040507) (lf 1040507))) (node (node (lf 14295670933) (lf 918841538044854318) (lf 1107999865461997648) (lf 14295670933)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1135012667535769664) (lf 843843) (lf 843843)) (node (lf 3326223) (lf 1071986464089030764) (lf 3326223) (lf 3326223))) (node (node (lf 15100780689) (lf 10470162460) (lf 15100780689) (lf 15100780689)) (node (lf 4765294601) (lf 117659421818926) (lf 4765294601) (lf 4765294601)) (node (lf 1908965) (lf 137997836812296) (lf 1908965) (lf 1908965)) (node (lf 3293515) (lf 7305586271203111387150) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 85771571191836) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 96218744414351) (lf 1135023663994601556) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 954857684640317484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 882795697320525860) (lf 16980549845) (lf 16980549845))) (node (node (lf 43432789794827) (lf 1144003926154002462) (lf 1044936275599753272) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 9371765730346996776988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 8265060178308352278580) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 140754334285892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1144026463994495052) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 7231790284410349322248) (lf 3440927) (lf 3440927))) (node (node (lf 10773132750418740527108) (lf 864777999537930270) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159817) (lf 123157516910646) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 1130493675819008012) (lf 16980484331) (lf 16980484331)) (node (lf 3490135) (lf 7674728318260832927758) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 100065222352950) (lf 7674737337554715590692) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308436063486623764) (lf 7527091332868290822190) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 140748495478820) (lf 17114783987) (lf 17114783987))) (node (node (lf 783713206178758790) (lf 13691805772) (lf 8560226106682844512324) (lf 783713206178758790)) (node (lf 1581241) (lf 1008892084881047580) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 7527136373262611120182) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 138002668650576) (lf 2105597) (lf 2105597))) (node (node (lf 1286299) (lf 1135012667535679552) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 8265060166213724373022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1144052852273938510) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 1153029265873731592) (lf 3244331) (lf 3244331))) (node (node (lf 10847144912192639614982) (lf 16912613500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 16912449614) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 1130485979371716622) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195235) (lf 8559964871516177481748) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548883) (lf 3178869) (lf 140747421188116) (lf 548883)) (node (lf 1417261) (lf 819754097892048948) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9297942734051098345516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919761) (lf 738675560972320788) (lf 17248919761) (lf 17248919761))) (node (node (lf 9597722763) (lf 10940022812) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 134702322573461) (lf 9297933718055750565916) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 954858784151945262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577798329) (lf 1130511270958104632) (lf 16577798329) (lf 16577798329))) (node (node (lf 29139004465171) (lf 864785690750451747) (lf 1098987168514900038) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 117658348077086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 9298122883533751631926) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 138005084799064) (lf 3547567) (lf 3547567))) (node (node (lf 12819095695) (lf 1144030862041055267) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 112161729380396) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130493675550572552) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 1153022669072302092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 891795195497594902) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 954868683783176256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 7527136367765052981292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329415253) (lf 1130493676490096662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95118293082253) (lf 783713201077731358) (lf 882806687940509752) (lf 95118293082253)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 7896026217641687826484) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 1130517868833275972) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 1008901984982138926) (lf 1153055658985029712) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 7084333437505344225310) (lf 12685058205) (lf 12685058205)) (node (lf 548899) (lf 9298113881832055013440) (lf 548899) (lf 548899)) (node (lf 3211543) (lf 140754334613612) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880251736208) (lf 819740903752515612) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7047159879) (lf 100067638165556) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 1130533257969762312) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 6125057700878335901710) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 1335440) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 1071961176664260774) (lf 6346391615862070296604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1144008871808450604) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 936838892849070116) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105863866925062) (lf 11678277678) (lf 140749837107256) (lf 9961593105863866925062)) (node (lf 35737953558581) (lf 7896071240443822080028) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 963869282075787316) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 138001997561926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782210711) (lf 918839882200670272) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 819741998834958366) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 9371900864724097204300) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7305586267904576503816) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 1134993977180651550) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167996939) (lf 123158187999296) (lf 5167996939) (lf 5167996939)) (node (lf 16980484325) (lf 936833944040112140) (lf 16980484325) (lf 16980484325)) (node (lf 3440987) (lf 9076689875064563744782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355786375) (lf 112159850332227) (lf 9002902910864219226148) (lf 13355786375)) (node (lf 12282388627) (lf 112160655638556) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 8264961095818015064110) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 882796796832153638) (lf 17114783959) (lf 17114783959))) (node (node (lf 114908697059465) (lf 14227767363) (lf 1044942872669519940) (lf 114908697059465)) (node (lf 94905178124558540946620442) (lf 8265096193911231774748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 9298023804341949300790) (lf 6510338079) (lf 6510338079)) (node (lf 17249050817) (lf 1062963869524000848) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 954875276826345539) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 963857187447881758) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9298167936022699835476) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 9002902895471056437256) (lf 3244337) (lf 3244337))) (node (node (lf 819750800901554310) (lf 819749699845537836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 138552693194836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718443) (lf 1130504671069667342) (lf 17114718443) (lf 17114718443)) (node (lf 3342691) (lf 7231871355800711905300) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 738672808166719510) (lf 1204357)) (node (lf 59926403964941) (lf 954862086713409588) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806791) (lf 7527082324569524437036) (lf 61028331806791) (lf 61028331806791)) (node (lf 130857723298000) (lf 1130511268542185492) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42333143932939) (lf 864780749122306076) (lf 891803991590617126) (lf 42333143932939)) (node (lf 134702859460757) (lf 7084333436405832597532) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 7896161322331974303790) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 138001058037816) (lf 17248886969) (lf 17248886969))) (node (node (lf 10182981059645083369476) (lf 94568939372588) (lf 1153049061244076102) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 7822338327135587500096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 17181925464) (lf 3293449) (lf 3293449))) (node (node (lf 12953313437) (lf 1008923977362178134) (lf 12953313437) (lf 12953313437)) (node (lf 126458200121538) (lf 138550008840236) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 1130504670667014152) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8560172032700990390284) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 936831191771381782) (lf 4630618117)) (node (lf 3154468879) (lf 954875280852942924) (lf 3154468879) (lf 3154468879)) (node (lf 6510223439) (lf 8265006130714777223212) (lf 6510223439) (lf 6510223439)) (node (lf 13724936101522781798484) (lf 85222218203158) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 7674737348549831868472) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 9371756723147742019612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 864790089736650804) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 1130531062973005892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30238650327047) (lf 864790088998453300) (lf 140753058463832) (lf 30238650327047)) (node (lf 16980091037) (lf 7895990176750040891422) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 9371909865326282195008) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 140753998143606) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 954848892573876252) (lf 417827) (lf 417827)) (node (lf 7047094341) (lf 116560312827956) (lf 7047094341) (lf 7047094341)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195219) (lf 8560027918612425900046) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1543577607) (lf 107213927612460) (lf 7305739405685070168100) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 7084261378811794538524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 9371900847131911159852) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 137999715860516) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 12080930868) (lf 7674737355146901635140) (lf 96217938927759)) (node (lf 12416639157) (lf 918820091125661724) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 8265096207105371308084) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 1130533262130511942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1515671) (lf 107215269249088) (lf 1515671) (lf 1515671)) (node (lf 12819292335) (lf 864777995108745246) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1008922871206674510) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7674584199774221926408) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682631049378) (lf 12080775220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 1044920335097200652) (lf 16980484269) (lf 16980484269)) (node (lf 3318163) (lf 1044913185855569934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 116557896908867) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 31339638579221) (lf 123155772080156) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 864786791201767470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 936839992360697894) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940557) (lf 15033172035) (lf 140750642413636) (lf 14026940557)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 8523604047) (lf 8265060179407863906358) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 1130537660848177232) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 1144026463994478659) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 7896161313535881281566) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 9371954913417183887446) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 8560226073697495678984) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 954857688666898476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 139652339056726) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 936833944174329870) (lf 17114718383) (lf 17114718383)) (node (lf 3342697) (lf 7231952420594004721684) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7231952421693516349462) (lf 1204359)) (node (lf 59926403915789) (lf 864791193677463606) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 9297969755648862617644) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 137998642118676) (lf 1990771) (lf 1990771))) (node (node (lf 9887797121270128132100) (lf 1008892084880957468) (lf 1153035864956862502) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 8265105211006091182126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135256306679992) (lf 1130537659237564472) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12147990677) (lf 963864884029186092) (lf 1044949469739286608) (lf 12147990677)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 9371864829330008408128) (lf 17248821457) (lf 17248821457)) (node (lf 3293453) (lf 1130534363923857512) (lf 3293453) (lf 3293453))) (node (node (lf 15100797073) (lf 1144037459110920259) (lf 15100797073) (lf 15100797073)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 936825694213242892) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 1597475) (lf 140747555405846) (lf 9463472261)) (node (lf 7449468943) (lf 117657408553038) (lf 7449468943) (lf 7449468943)) (node (lf 15101206673) (lf 7822338316140471222316) (lf 15101206673) (lf 15101206673)) (node (lf 16443662549) (lf 1130538756467507222) (lf 16443662549) (lf 16443662549))) (node (node (lf 7527046286980976582794) (lf 954849988058832926) (lf 1153030368606601272) (lf 7527046286980976582794)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 9371810779537410097204) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 1130534361507938372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 954862082686738484) (lf 1153055660864077932) (lf 12282159251)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 954875276826361932) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8559919828922833928200) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 774706006990356510) (lf 1466531) (lf 1466531)) (node (lf 7046995977) (lf 105565330604086) (lf 7046995977) (lf 7046995977)) (node (lf 68726792429645) (lf 140754333794312) (lf 68726792429645) (lf 68726792429645)) (node (lf 3473749) (lf 7231952417295469838350) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617368583) (lf 98965710602275) (lf 7674728330355460833316) (lf 2617368583)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 9371954890327439704108) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 1062939680268189732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 711647915559436422) (lf 12885426211) (lf 8781541999571487998020) (lf 711647915559436422)) (node (lf 1515703) (lf 9298077833243826683932) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 9298122882434240004148) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 1130538759688732742) (lf 17249067233) (lf 17249067233))) (node (node (lf 1515657) (lf 963875879145463872) (lf 1515657) (lf 1515657)) (node (lf 17114325167) (lf 9298023791147809767454) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1135024762163740750) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 7305793433487435923464) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 1179726) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1071941932861472780) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 8781713106670514438158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 145136138895364) (lf 123154966773827) (lf 1153035864822644772) (lf 145136138895364)) (node (lf 64325255864357) (lf 6641602571436743295004) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 9298023799943902789678) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 1130531060959739942) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675923) (lf 16913031292) (lf 1153055658179723332) (lf 1543675923)) (node (lf 1564827) (lf 9372080982320913285148) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 963870381587415094) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 140754334384208) (lf 3227907) (lf 3227907))) (node (node (lf 34636696838159) (lf 117653516173379) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115943859833552900) (lf 8265105202209998159902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130480481410842632) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 140746615881736) (lf 3506485) (lf 3506485))) (node (node (lf 7181017131) (lf 819750799357165614) (lf 7181017131) (lf 7181017131)) (node (lf 114912724033677) (lf 6641611587432091074604) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960233) (lf 1044920335231418382) (lf 16040960233) (lf 16040960233)) (node (lf 3260781) (lf 8560172037099036901396) (lf 3260781) (lf 3260781)))))))
set_option maxRecDepth 524288 in
private def p31810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41d2068c23b0b1606cc1b6842324c2201440588190f261e843af8727072a07a409d80d0a4cf41fc036904b00d640549399066a4c3108c91bc5a90bd9466e83383b120e91fee41187faa0ff419c83f90750762499a83fd06720ee41d41d88f5720b241fc2c99261209541fe83a83a320be41dc1d88f5720b2393c0fa904b00ce162c8cd907d08fe0abc8fe87650f262074332862120fd466e91b907683eb0dcc2b2804507160e2426d81bb03e607d4042919b24ee49e434e84710c161324226840d014600a293cc6910c7e152c2f885c90c3149de0dd84db0d0e19ac238854b099203cc2e4840ca3cb0abc8f291fc8e4320843905275843a155c1f6925aa47f47cc12d521b856a122c90d923ea4c34984939c58b00ce12047f5d21d1fd51f9e2f687650f26202a3c5c8350f160bba006c5a90cca205c40e88230f261f9c39a8531001a04f291dc1b3247549c63c98734a4df0ab491f526d80c6162490e526b8376462a23bc677058d11ce23984b908ed49a633b849ea3370dcc2b283890716046c01482090146034c8cd526782be3d5a932c3730715498e26484c3093149860aa9014a3e747cc3ad472d90421cb292fc2b10cc9497615681e6a4a30dcc92851fd836647f292dc5a90b89496607f813ca4af063406f52558a7e1504014525386ea1584928c04b080a0e22927c49309a54936333854aa4971e4c40e524990461f9c2985247837607d283fd07b0d2241fa922c1ab17f547f62c491fc857b0af40fa52438e721d12920c20b061d48fe0d9858b03cd48f641487db0a1d48ee11d81e4a47308cc07352378d1641fa91ac27505a51fde3fb8764a44b0ab414091e5244948ce2618406a463165434185438a8617f2413c23d03c912861ba8826893f127c26084a0a45f01ec8ce522d88921272915c6270ade152a7f5c15b1fd5455e1b991568fef1e4c3fb85a2a45300bc0168f8aa44f1f5c38b42c98b3601bc1ce42c7858e0bec16451e9836247a2912c1b32441488e3af872590321c92910c57f00c6079a90fc375072d48760d980ff055a079c90dc13d24331d8490bc8070e610a9603a839a85430a9417982a0a42b059435384ed069e1b248a58186a31701ec8c55213828a141424e52118242137c238520fa41e32f41918c14a41f0c641898315183d483625e84b706b61b4a905c671238148260dc804903a9481e2b981dca40b0d5c16041cb836200d410f81ca8f230bbc3ce87908f07207c3c1408f811e02f2901c16d02ce02f2900c44b0c5520464118810a3ff023c06f4205837a081401451fd855e079a8fdc0210a9520564038814a3f30bdc1848226a3ef06ec2cc854aa3eb039438847518ea2208c389476f90321dba8f9c8210ed547c61e283ab1b3d389674f827d1c491ef640f87bc904f01141c54707904e1c1c8f7c7db0a2147b618b8364a3d706c40e551e984fa154c01c81cca3cf06cc03182ad03ca4796169875b10421e128f1c6530d7d47860a285050321030628383610da902fe05f801501811a0635585030d021b4a8efc165069603340c451dd8ca2190c2a551db8646170c35a51d98fbe1f843cc51d7895614328eac6a909ba191c36144918922474e384874682e7058c288845f02e51b0627086c0a3a31aa435f86c10c4e15a42a546fd8372010c2b8829303b51bee00886fd0df50e7e03c839ea39f1aac33386d3098218aa8e6c5130d96472e41987d8873f0dd424b859b073d47261af86d6a38f15941c251c58aa6072a8e1c2df0d4147061ad86d0a37f142c0d751bd84e20c3a8ddc4db081946e68d78786a357059c8d546d78d561b5a3c4c8070f1146de1b981b900a200a28dac56b08060e12394c8230e51381e7038e0509a546ce8d787f2a36315cc02883888f3f1f5c3cf51af90461d428d6c59123511d66084830e8e0b1c143ac409182da02428d5c4d305f205ea1ccc375073146a61ba839aa34f165c8d0c59f049d46761ba91a08e8746743a151a58bc6094a8d1c42722ab1c2c3a447b3a2aa1eca8d0c59f0735467e2ce81f483ef06ec0fb519d906a1f628cdc3d90121049608d8125005146661018252a32f136c237519586ea0e7a8c9c3750b3e0e7a8c8c1bb0b3e07da8c7c6df0dc21b6469c471d90321c723d7c8350f5d1cae403872a8ffb20643fe478189ae1022387c70f0f01463635486c0a317167c0fa51898fb21f0e41a87c2a30f1ce43ed470b8e161eca8c2c7d90a25460e8a887da8f8f1f843e347098e121f128bfd17f16c2068c531517f833645fa8c0c77b103e1cea8bfc19315a91b4635586d0a2fb05a40b680de90571dec40f882aa2f7080c12751798e1a20ba8bbc0930b7245c28bac8331049095e165830304ad45ce0de81bf061d45c6101822ca2df1aa419a85df0d851ace35286b2a2db01a4042801501bd45ae8ac8364a2d31e5c39cc8290e711de64148778a2cf0ddc1bc84d2a2cb11142485163821a18b4238516180f20e6a8afc26922bb080c196830ea2b7058c0b95159a2a21e5a8abc56f07151f963a780e590421d6a071c0e3003a03923cdc70f0f351be637c87e50a6145564068838a2a7112423851519052209a8a7c795229b20d43a1514b90761d2e3f0874a906720d44195149812608b28a3c32d04511cfe41988350f291c36386873ea28b058c18b8172a28705942778341030d45062db830909a5) (ReplayFast.packedGroup 6 0x1c96137810a8dff1c9437f402180421fbc0f3508189b641b623784c908113ee6240848320e11fbe3f7806f0fd23ee483083b72101418e23591569f6b01bc1cc402183ce418c01081f51f633ec41d48fb483eb01bc3f4402183ea01b4037808100420114831856524ca0e2426d837302aa41b42c685ff081a13242da854b0c7e056c238506da0da079a8d8c9df086e2792836c15b02be46c4343905b058e464482e906d20d241c420d8483147d41761d48419209a417451141f5808a418c1b991b50376164c92382df03ea05b40b58028a36b418c3f480450aca49941c484db06e605540f380850356056c0af91c70b1a46d430285ff0d3a103431f85b50a9623a421b88f4a38f079c022856524ca0e2426d8373238e163c343868b08e21864839844b0b921064474854aa38f464416391c707521064842904d056a2f0a8e3d06d20d241c420d848317c547162838190a36b136c3438471099217fc20647df81fe1f7a8d8d05b054246d41d484191fda46c484151b59fd241b4837841b23630a0450a519f82f606ba82dd0570752416a8c8d0170752404a831c1e720c601bc3f5518b87b202428b7ce4b1c9a134a8a0cb0b086e2c4212bc35704ad418e0f383990fd5417615682af20353ee61e083b520c50fee02f83fa9f6f15fc0f248359f6a0f047db4829842609dc3b448238d46189c35048218ad60e2240fc3570585206620c84171f712036067922303c91fae3f5906907564202403c59903e51fbe3f79069074241823f7c3b5075241723f6c72b00211f9e2d487e68fd70f041d4906a8fd316448ca40d180be03423f0c05923c91f7e033921a8faf1abc8a0473186e61cc23eac37324551f4e033926e8fa306c48e247cd8d4a476a3cec6a923c5060e0b28182831305940c446b78d4a1ada0e4c1b10391071e0d881c6839b06c40e6417582c605d20bbc16302ed05c60b1817086ff0dac1bf418b82ca062a0c3c165030d06160b2818483d306cc0f441e1836607820f2c1b303c9078e0d981e28d9b1a9c36646c98d4e1b22363c6a70d8d1ad635286b48d971a9c365474d8f3a1d323a0c79d0e811e363f0878c8f831f843ef47938fc21f02393c7930e4d1dce3eb87728e071f5c38147338fae1cca38fc7d70e3d1eb640687ac8ef7207c3bd477590521dd23b4c8290ed11ea641487a88f1f20d43c74767900e1d9a1eac81907a91c0640c8700888f208c22342679046099a38dc8230e351bde41086f68a631fbc29847cb8fda14c23dbc7eb0a611e9e3f48530896b1f5425a47a58fa212d23c7c7cb09691e363e984b48eeb1f3425a44478f6e111a1eac7a507a91dce3d383d485df1e3c17747698f1a0bba133c77304cd1d9e3ba826684031da410047018ece0802008c70100211bfe37f80108def1bdc00847038e0600428b0c597243d0b261ba82c8854b0dd4152515f8372481a83ec6ad2401072e2ac81caa0f305a48f046c18d521b0283bc4f923bd41d61b991b48dab0dcc8e3410b82d6042a315c6ad0c551b3e35586ce8da71aac36943dd8d561b520f9c1bb03e507c60dd81f086ef0ddc1ee417b82ce05ea0eec1b903b9076e0dc81da83af06e40eb41d9837207620f7c1bb03dd0e1e1b98386871b0dcc1c645b78d5e16da35fc6a90d7d1af635486bc8d771aa435d4273837e09ca229c37908a507560dc81d4832305a40c846c38d521b0a82cc3250d650e261b98388870b0dcc1c242bf80ee0afa340c35b0d01030635580c0a09701ec8c84e5186e646c2413c4e122dd1cc61ff8388851f0c0c17e82c283cf1cc40aa81e684630a3c18741e78e62079c036919d104d08ae11582f50461079e72881e69eaf12d41778f570fa5405603181b324b248649104feb8b3646a20f3c731202a412c031882703ce15fc82c90751fd60dd4398847909060b2483e506780de46a282fc59723513ece2b592509f170d5c8af4f578fc21e3a3b2c7930ec939460af87309c9f140c8e44827a0ce079c1d790748ccb199439ad24b0e690afe0dd82bf233d0af60dd82bc9037118c402c7db0f7720a43dd47cf82fa06ba3e2c1b3048a07923adc1b30afe4972398cf5720ea0f1c0f342bb83760aea38bc1b3104d1c4625a87c5103e1f3a15dc2bb23150fee2bf923a873b01d48ca439b88ca48f43dd42bd8b3a0af21cac07b2325079e83b83950b220dd40f3839b1ead079e83b83950b220dd40f3839c871747d403f41e783ce201402c9077072a16441ba8e511c9e0ad483e9075077a417c2b2881b002601d41c583891f66136c11d83fb243e125e24a924e87f70fec1fc8f8b245241e41cbc07f043a1c5c12d87d70ee1079e83b83950b220dd41cb907d20ea079c1ced1612029079e40281b300b216240f38761100e1cc43ad88210e22120c09e800100fd0e5e83b83950b22201402c81b3073a405440d80751f6608ec0f0875b0ec2208440387110e620e5a1cec37500f2125c1ce4397900a016483b83950b220dd403f8001027a11e41cb4805a0ee0e542c88375100a412a8cdc063243941fe26d847080130024067439b80de0e6a83dd211035d206e1ca91ad20ed201603d839a8f4313b48e6400d8b0200321cad07720ce41fc029919b1eae01ac0368069202a412c7d981b30b160e5482c868f0d2a41d483e907b09020ad431086651036201c3b0823b03d10e568cd8f5724ce)) (q (ReplayFast.packedGroup 6 0x8fc11d8e84a6bb134426384bf099a37ac11e8e06a6b705b40b480e6a6ab39bc11d8df0a69737246e08dc50476086c484523982d605b49a548a9a4720bdc184822d02d605b4454821b043a37149a5c1d9037214e401448a985ee0c24116934b24724d5425f84d1081e22a48be891301e20f9a9abc34106c9244e0b5816d1226245401443e7a6ae0fac1f38dcaa6af373c1f68eac922f03b48be48a9861205ac17f816d02d2093448493590052245c454935712254d660b48919122a22ac9abc0cd1be20fb46e0535585ee0c24116816d02d60dcc4658028a47703bc8be523985ee0c24116816b02da376c91c80290372397410c88caa4730bdc184822d26963a046ed816d02d20dcc1ba8eb91daa00dc2c580672476397410c855f23d648e43a7523b8a72076291cc0e52476079491c8e02a6a703bc06e534b82d605b40dd80290a724d2c6ed934d03b239729a6c21911994d2e25f84d106e6103c1ba934b043624549a68dcb1b9a4d4c1d28dd6a6a712fc2688373081e086c48a934d1b960f9c9a8c6071b9d4d361b983ed07d64d34756534f8c0e3ad29a6c3730c123b0a9a5c53906e64d2c10e891507da0764723534b83b23712484c16b02da24244838028a693086c6e2534782da05ac8db8dcb00860efc6be479d89ba0cc43ce5345813a05d22e8c5c90ba2152a9a1c56b0ad211b29a0d16b0d694bee37392faa67f141433b814f09394cf6373833709ca4c7c8c6863d26694cee35785b58b6a134a99cc1bd0376093299bc4ed0d4e058c3ba53358b9e171c2a55333a30e1442998d1870a254cbe2b7906324ca4cb605a817aa6571324261849ca6530624993c7430a214c9627684ef16c14c8e1dc83b71f054c868768f67078a43e298fc3370d7d4c7627292faa6370d7c12ac66f0a061b4a128c25505fa094298cd2bd0f994c5e222878ea62b1b8c989c5f726154c46090846ea61f0a3c127530d8f3612d2985c35f07b91bc626c86f083e316740f8530989721272983c34f09f61b2a982c56d03b14b0608692c0a5470c8495186350e8220c497e46f18de24632981c2110509469606191a483af15b40eb53018ce21b4a97fc5710ada1b0a97ec5c30d6d4bee19b918c905718d441552f98dba4bde2fb920aa5eb1ba4979c6490d7d4bc60f59204a5df174c2e5854aa5db0d0c36452eb863e18d435952cd866a4b32974c38f0931028605580a0a5cf080c1af82528fdf1fbc16340a1814200a2972c4c308194b8e3c6882ea5c3195c09882c6a5bf11c496ec4c908194b6e093847090570c7c41586b2a5b31e0c3a352cd89b24b3296bc56f07114b562cc81f0a5a717dc1af824f00e6094a968c8330d954b3e226810aa59b1bb495f418b89f203340c552cb844e15b40ed52c9864a4b1e2dc86b4a58b047c14f52c38892126a960c62d053d4afe2eb918ca57b20bc3e0850ca5771764058822ca573455421552b7869e1b2495ad14b03114ace2cd921e8f6b033427c86a70bd610ac3d887b50e161dd43a688390316122436643f3a31a16e41f952b1812616e411652af8bd61b2a956c4f902760e448d1818a905720ac14447b38d961ecc215437b86f639441f8809304554aae38892a6a5531e3441d52a789ee0e4432f84a7088a1232952c65f0d914a8e18d809d02ef04540bb52a18b2607c23e3c7c710754a7e2cd906686ef0ddc269482d8b861f3404e882d0f5a0fca94ec471253711b494cc04f10414a5e098865705894a562af924aa527159c02181d8a52349b413f91b8a51f015403f42738f7211a2084c10904e54a3603a905e8f4b1c2c3d247ef80e61fba945c04903b1071e13e81c6a50715cc94147518aba0a0c03f8751039949ee026927aa3c315cc02891e0a513154c92552878ae601441c652858ede096a941c05124c9466e8cd81cca4af01c492b52818aca1cc28f1c05123c5418e02790628e63012c398527f8f5a1e9292bc0f124ad49f62ae924a8e2f161438b527b8ace0a440ed527980f646b2936c27f24d949de913807ea4e701e48d6526f8b220a92936c55d0399499e093829ea4c30f5c2db525d84d20b128dcd1b905a5466e8cd8116a4a3167c0f9524f8e32027a925c035043247aa91ec57103b548ae1348357058948a625b849ca44714cc8d45221865a45c290ec0b10815486e0a0810aa40f010c03691e2a403159c0ec4a3f883228fa8f1c5930ace478692381f303b63e2c0ec51df8ae6076a8edc2fd045947362b981d8a393010c0ea51c780de46b28dac06f0109466e3958754a32301140424411859a0b1c1568bc48817102c25d8410900f176430b47ef8496201a3f5c7eb09021fba842c5110eea1f6a841c59d03e541c6138907ca0df082c2a5446b88d60e3282ec23f14093ee67dc9012a0b7136435d475b80c61d6a80dc78f0e6d405e26a846e9fdb1e2400846ff8dfe033a7d8c045143315941c4480d8476203241ac0e503c11fbe24590848fd7405c23f901a8fd312048cd402183ce1fbc0f380211f6201bc3f488348043008401f815503ce03cc7da87eb0aca49941c484db148228627f4cc91027631a2520c06d010928660f387eb02be416c0ad8a411fd20a842388a1909821a2c2904fe98d0e1faa520d05b23220b1c82e90691fd241248388fb924d928665208437083228647f4828120dd290651f8a41142a12a47f682812105) (ReplayFast.packedGroup 6 0x399c78e830902d60bdc17f816d1cc6094c6ff823f24ee46dc1138e5904322e2293bcdfb22de36a492aceb5077a3c02913cdfb22de3b446fd916f1b5246861d88f00a2df18340024f2985b20a7a784c7e503c9399e30180049c3b38741d883a71d61387675483bd1d9937ee0028dfb0c0638726fdcdfb1c3b38746d083c11b4938761e383c51dc937ee7338e1d078e0ecc6e98ed91e12398c7298dfb04324a249a3934c9db3134426384bf099a45bc76c8553251215e4761d1af0fe6168a70ece1d0009399e0028e671c393a6e04e89ea9ccf05b40b591b7000a0efc3078ec29cc70c2417f816d02d2039c8d082a49c471c4c03f4e1d8c1e36ea70cc5af23ed215e2b585308eaf073c113453187fa0e221f3c16b02da49520fbc7050a61071e1578bae800b215c00281c71d7207dc1cbced507463c120fbd05f000a215c0fb8dad008639749a481c71d72376c79392950ea61dbc8d68f19076e3bb49a6923b1c0507de0028857038e3ae40fb83bf1e3107de75c91ad074e3b520e3c02b00a2011402793491cba36b471181c71e0a4a3c1d883c71c063b549378f18838f376c38991af23d64a240e3855d1e323a6c34a8f28800b215c17b8309045a07dc0028757099a12fc022804108de13442078043072e08741f383ed187e398c70e83a320be3862731c167150a0bdc1828115182e38160af829a87cf011410e8eb11c0a0f9c7314e05a0be3aa41d7934e8eaf0bdc184822d10ae07dc00283971b4a1d5c82f8d9d1b8b181c1d78da8971f021c04f47579b4a087417b8309045a134425f840d1b420fac4f980fb251a0ea46ce45578c0a36ea1cbc4d1097e35f402280430082103c6e5934900aa375c30383e71b86372c25f84cd1ba611bc22e8c3e80ab0eec6e9400583ee001402a905f1b99015600281f70766375c1d69350800b07dc42b800500aa016c01583b3074e3ad40288e59039649dc3ab40558056417c10e8ed100aa1c4c3b6825b04664d6c9478df280ab13440b584c7097e13340b691af039645bc8db83bf1d5100160fb885700560e5c2ac924b0eae489c6e28b8f0ab2492c3ab92270ea61c7410e802b00fe001402a809f07d6155a6e2c60703ed2e3e02d807e915322a476483c31d9922a61d683b11dc9155e6fb928d1d910e5e10e81f705ee0c2411684d102d612fc0b68397236e103c5c7860507da3b0a1cbc6051ccd07de18481f70466215c17b822d072e00ac45492851afa01140218dcb269237142ab8e04a68f46bc3b65285843a096c3b687fb235e49d40e58e2d9c5a01440228d8c9c5b36640218e469153134425f8ddf1b6208749a5439786120bfc0fb824f04a608cc42b802b072e4d2445485591c0b47ac6f5d2850ea50e5e18482ff03ee093c129885702da05ac8db8233005637ac1cb8e048ee3096c93b87709c0b372c1d38e2c9bd705b40b591b700b638b47028deb1db138b66f58dcc9c0b087412d876d0ff649d47548deb8b3e0a92454c02b09a2131c25f84cd26924d7412d8771244e01fc02d935e83ef215c17b8309045a22a49a48e05268e37ac6c681f71226390a0fbc8a9268e37ac6c682f7061208b442b8e05269205b40b4935d03ee38b438a876f269a4d628c9c4ef265138b601584d1098e12fc266807f00b6015c8b78e2d0296464a9afc2a522dd4d762cf85931c960ecc72c535981ce37a26f5c55926b24d1c17b8309045a215c4548e050b524d240b6816903961d4c3fe876f0b8a4d341f58deb1b424d746c04deba6b20bdc184822d10ae22a470285a9269215640e587530ffa17141f5876f269a1d5c12d823d1bd6489c0b6816901ce215c015807f00b646746f94deb82da05a46f58e7726bb03c406e535985ee0c241168857115238149a482f7061208b40b6816926ba2e229a3c2f7061208b442b88a91c0a4d249a38dc50ab201142d4802b23d61d4c3fe85c507ce4d4c6e0823f17114d4e0b6816926a54d1e25f84d110ae011420782f7061208b44548e050b524d240b68169268e15640e587530ffa1dbc93a85c507ce4d349a98df0a69b08fc12d5347808a4d1c7234e63810627ca702d34909a212fc6ef8e631c0a36c49a5c045081e4d1c75e4e059bbe00ac4e981cb0ea61d5c38e8e04a68f0fb45c74e05a44e4d1c078928f1c094d1e6ef84d1097e103477983eb09a2131c25f84cd02da05a46028b1f013e03140738e0691530bdc184822d09a205ac25f816d236e103c4548ebd1bbe0fb410e8b8e988b164c0f948a9897e13440b6816b236e103c42b804300560bdc184822d188a35f44548dc903e6164c9a38dd6988b05b40b4821d26960fb46028c4501ce3a12622cc05098e0bfc0f9859d0dae31142f58c3ca69708746cc91f31cde07cc2cf85931d520ecc75a51f3847a2e22489c23d0b0a016412d91f303c924261e38eb0915305b40b4823d0b0a01640f28763244e039c9478dc090af0bdc184822d247222a417b8309045a05ac17f816d26964d24489890904a6093c0dd802906e64d341f380f110ad4d366ed934d1cb924269a4816b02da24249ac8f27047a3a040dd80290a7e07ca9acc90902da05a4073816b02da3a140dd802906e64d629aec23f01ce37029a4d35d2692376a9a5c8a905ee0c2411684d102d60bfc25f816d081e0dcc01481bb049e4d6c742890926ba4d2c6ed535d8432087472e4e85a6ba))) (q (q (ReplayFast.packedGroup 6 0x1ec928471384ba01540af855781f6105a12ec25d0c02180c0b384c7097e05a429081af00aa133604080fa84bb0154301810f80d201d4454829280ff1334300805500a60bdc0b382ff02d206bc1b1836705c205740af89d7052637840b389a710a22134016807f0e261c543b7825d13ba17644e980950df6043c714425d813a0972266c601098e12fc290441782d226f42688309098e0bfc25f84cd04a6277c4ea80cd1bee381c742841700f637ca182c2f7061208b402a807b00ea014c30183051d0a00b43b8430580aa014c6e4892b1bbd0a4e02a830905ee35f41498d8100e60c1451f822d1b5a08742ab8d9106120bfc6d8824f23e528fe6dd8304925708f491f8716860b01541498d8100ea36746d4830507563682182c055052636046be8305046624aa182cd8100e6364402980751b3a162c0f2875f0ede28fc6d68013060924ae0b4880d81e2038a149cd7d00aa004c4068d9d00f6364411d82931b520fec3af876f147e36b4182c92b04b50a4e02a880d1b3a01ec03c82ff01860c241268d9104760c140d98d891afa021c029801305ee363449585611712089c14981da860b36246c882ff060a36546dac2c11b0b0ab45ce429384ea12fc266927b052636946c284711b6a117c07f8033125a1fb63f681169b1b01544068d9d00f6364411d82ff01860c241268d7d05ee08b46d6821d171128fe10e825a901b20346d2492b841e3632406c38f0186015426384cd101a364403b8d89093612044958da101f628fa495c055101a364403b8d890902131c266838f093635f418482f702d224ac11f8db10c0608b46d6821d164a0334624492b901a3644061830905fe24ac6e282529b1b08649828d8c9257015403b8d890902131c266838f093637146d884231921203602a858b1afa021c029880d0832108c6d08dc51b61039e337849880ab00146fd80e70a62015248bc92b122e0e941dd8ecc92573aa475a83af1d61245e4958ed08a6315ac022853080ab245c0738dfb06120bdc02a81b9044e232c42c8dc3043248ec0dd8dc905fe4ce46e0823b119d370e2a081b92352373a02ac2f7061237ec6e58043044e245c0738dd7008203e402a8dc30432274a02ac4cd097e010423780431c0a216410c80549c0b0bdc0b383051726299408a8e051715375e020804300fa12fc2668e2d1c1e03e4729846f08ba27826e5c16b02da372c0144dcf874a392a6e5c0e71bf6214e07c8852922f245c73380e692570e8c7804917922e039c6fd892b2476245c78e830905fe094c6ff823f122e3c746eb80e71bf60c2417b935324a207cc6ff8ed107ce108c02182271cb20864603492b9e3a0c2417f8e7d049e08f407c89d4922f45bc073c0e7122e4a1400240e79bf6039c0dd8e471256372c1d583b71d51372e07389170b3246a2495c00501ce37ec0dd8e47122e17fc75a83b51e01245e6e58dfb01ce06ec0b5816d122e24ac6e78ee91c860dd492880290466010c0f38deb9bd64a22721cdcb12563ba46fd80e70376391c75683a51d9124ae6fd80e706120bfc0b681691c86010c1f3892a9c8737ec0738dcb122e06ec723830905ee089c8ce8b911c860e841db8ed09c873aa420b8ebc922f083c7398e43122d39ce02192389c8706ec7238859076e37a66eb82191cb1372e6fd80e706120bfc0b681690b2624ae0f9825301da037a48bcdcf120f08640f348599ce6372a40cc2df029619dc16240e781ce45f407380ed1bf5039e17b83091256089c0738dfb000a245c40c8e850bfe216410c8871120e0edc9aa4907808a3bca438cdff047639f242cce43047637a240cc91705fe0c24126881905ee24ac11388590a82241c10c91a91c95216607382ff0612093440c8dfb09a205ac25f816d1c8e102442c88710051391e0b5816d06e60114014491785fe0c24126881901ce37ec6e68dc91b8208ec48b49298db21afa48bc37502d605b443888cf005121c626884bf008a10245d1843317412066073830905fe21c412688191b92370420c823b1745206617f830910e2093448b82f71256089c0738dfb000a05ac0b683a11c8e011401492950bfe3a14483892904322062723ce471be239bc10c84190476301a9a3c9a713ba02744e9529587560ea4780491790e2245a739c2191c8d245e184800509a212fc1b9840901ce0bfc48b492b81ce37ec00284d1061205ac17f84bf02da06e48db8043081200a442c8871122f093448b892b1d0a17fc73983ab1cf939ce11d83a11be124ae493892b07d210646f849179b92370420c823b125521c648b8dfa90b30dd46fd8dcd1d520fa443880ed06ea39cc18482ff049a37cc11d892681cf37ec0b5816d01ce3b241ba88590372010c014485990b239dc6e78dfb06120bdc17f822703ce0864076824d1bee489e11d8b8881cf39dc6fd8859244e373c07380049de705ac0b688cb119a00a2073c58b00ce05b40b480e71bee021c40684231de64a163008efaa44f0c2417f80ed049921668be8e771b9e37ec184816b05ee0bfc0b6824d1bee08ec42e88590052010c11381e7043227aa731c27f171537ee6fd8e63250a22a26fdd2851bf6398c9138da91dd20eb476852859cc637ec8d68da91dd20f0c78052778c7a18aa772d2771d620ee47725277877a0f0c7565227800a36ee3058dba871701641c587169cc7489c6fd916f1bae) (ReplayFast.packedGroup 6 0x5ea33dc67f0cf53c261278f0904a53c9e8b9906f061d3c761a0833d16a13c66024920081c30cfc0704f0980e6491a070c33d18dd009e42c854b004e038273bc26d061d060e09d8182854739dc1514f05861e45cc780c2070a953bce0e8822a9ddb012c1c64ee9839e08aa283c50706c21b5a772c5fb0a9519ee33d854a9db3081c9304ed5867a45aa768c79b06c93b3682c8ec9821a3af631684729d730d040c44eb189c63ac275ac333017208b2758c333017205740bd4ead840e16da754c13b09ea061a742c12708e53a061348143058939f62a58e7303da0b0a73bc303045d39ce33586750a9539be19681d11ccf080c1144e5d8be217d42a54e59868e4ab23a8c0390ea11e8635387a08aa301642a84e5386324d026f0c64f1bc137262b78dc89b4313a46d041cd8aba0732725c4492621391e27d92b69c870cbc962444786e2111a3b3c1b70ecd099e0db8266840306d41004701836a1c021eac36f07a91dce1b787729c5b0c849a24dd789f6375a6e9c3491ba536261988d889c530c940ba4e1d80de2032707c4e525f5381e19192fc9c0b159c0ed4e038846160c11f9236882f15bc20b4dff80a24732378c32b0de137ee272931e9bef01448af4df3869e453441984fb1bae061c32b8131093937c61b29169268937a67288fb3044d04ae095817a9bc309a40968f289bbf13ec412914d106606246edc23f260d375e1a786c89bab0c9439c915122b64b0482c4dd389e64a926e7c66b0cea17426e6c4ff06b61b4a6e5c4d7087614826e4c38509c64cba6e2c4fb229a20cc0c382b10d91370e27685109b83193c2384dbb89d214426d8c5f70dba03026d6cdd51ba6134a248c491030d1fbe28383610dae0b7c0a187ef08051fb604380330fd936a62888da5a3961b226d0c4a522c9367628383610da536661e584b49b2b12dc2608d918c9e4b6a6c6c14306b20b026c4c6490d79320e23f8fa8980f19bc34e4a3f8bbe1b0248bc35f0bee1b42454c66d249921c61b0850701821b4c2f9924c88070d848e243f987f2100c26947718ad238620c7c18f06be038a235c0591f6d105e027846a880316749234305887a2902149c06d0b3a47820e6c283039901fe32386be800b01fc2008da5060a36843b88293000a105c6ce9253076a366220bc40100fe0c1420b4771880201fc1828da11b4a0f046d4430580fe10046d2800505260c146cc83bb0c1a36a220bcda507523682200ca3f0802015417f806d061201a412689d5082e01bc0028871122e14c460383ab07823b3220bc401000a17fc02a806905fe01b4184824d1d0a2752200c401082d155e0aa849c882f00140b3816d01760e5e2ec80bc80ff001420b807f1c3a215c454407f80fe01f4002839700aa01d42ff87710aad0e5e0028fb31dca001420b839690b3008c8fd4771800a183403f4417882e001403f801300aa012c3068771074e0ee476447719d520eb47564417802646b403fc00500fe3ecc3b8807f000a3ecc92a439781ee0e5a182c56b0e6101fe03f8005082e0c1476883c51d920efc6c08ea8882f01fc00283051da237341e28ec90c063b62182c3b3234101fe02a807d000a01d418280fb00fe105a182c05500f60c1417f80750612093400980050c06215c42c8e7d077e39ba42cc8591e3a0efc75e4859a3f2320c1228b8910b20efc6f44c839bfe0efc6f8430580aa004c002856d03b2083c17f8075061201ec126807d19063a144ea830501f536061fe8e509907015403a80050c0603ec03f4c079cee08ec6fb42238092088a004c0090279088e2b6822303b128fe079808100a91006009803f00a90e5e2009202830309142118fe9166505fe0bf81811ead001600283971c0601d40348a3e89a31574141919a872f030c6038e81072e3ae4002801309a23bb418482f705fe093411d89d501ee08b48e693491711301e002807b00da28fe76a8dad07623c121cbc3971b5a0ef4782455184760ab494791f503c10e5e002806f072d0f9e4f6809d1425001600284d11dda03dc51f8f1909a23bb46c48eb907ce00fc1df8dac87cf28fc78c84d11dda360476a905f1e4e15e41ba8d891d7215440b5816702da0f9c05d8c8300520a941078e810372380c72e805f048a00f46034d8980960ffc9014d81947e3c642688eed1afa0ffc1d28eb89afb0c2417b816702da02f405f8049045128fe2688eed147e36b48d68ed500aa4a041d38eb8947f0014406c0f50e2700fc04244d188621c4c4068ddb147e0c2417b822901e61342641c16b02da06ec03d8028980f3c248f544d189a2059c25f816d017e02ec0258406947f28fc389c7131b5928fe51f806f1daa0ea47824a3f901a376c02481b902d605b48db802906ea3ae41d08ed49303122c4c0480d947e20346d64a3f947e380c0498069000928fe049880d1b5a28fc20c8ed500de001251fca3f1d02030c21884d1097e024c206830905ee059c17f822d049a08ec54d8c83013a301a51fc80d1b5a024c0368004901b024c21884d1097e10341e283b91e323ae42b2838900260012148c29108e11c4e1e18f0484bb13ec0c4410f8e26097418482ff02d20154039824f101a1c4c087805492130c9435a484da29e0d92389c71300aa004c306816702d224240d7843b02be2132484c71300aa004c30680f9087a2136149882124aa1dc61df89088e2b)) (q (ReplayFast.packedGroup 6 0x50fe02a830ea82f0c9439c91511c521ad40499416a2eb45d435a543d828e07ac163543b824205ea725c4df1c9550e65e38bb9059e2f3aa1bc0150026037a2eec5dd0c8a1af215cc261068e0ae20bbc31d02ed50d60b1816514bd50ce32792668cff0ccc33f5219a43207a2095c4df066602cc095543182be1a829d0c349274150be282922ca7b70d5c9ed42dd86a20b729fec32b06a24ff28c0c261230150b6195807ea8570c4c14447d7a6761f5aa14c3190d69508e3349422a84f19a42278498a84b19a433992eea84719cc2e85421846a0adaa0fc347069e3442a0ec1fb06361da275ac5d91d69150e29e854284af030c12b541b9d522fca51fc335147d4f569ea915aa3030c748c093d0a83319bc91654178b7208aaa0ac2e706cd504e2eb93b70d79504613882c2850f098414353a786864e9aa07c83d0d9550368a688332349502e27984f71ab94e8627993a0a81316e431686b6a80f191c41353e9a2b6416408693e8a80b195c24f5403a0b24f6632b93d8a8034f448bc92ea907b0c9441e47f58fea171241ec837107a4ffe9df8ed0a7fb1bac16ec2dd06cd01fe26e807ea30304548c053fb84de0b129fcc8250e6e0c748ad827b20b14fde2ea86baa7eb0cf41a18d10a7e7085c3c545db89c2176a12bc1310cae178c12b45db8bb64fc632286baa7df16442a553ed8c8e1a8a9f5c6470d75053e1ac814ea7d318b48a953e7a0ee312a9dfc325277d4c0e39b873b0f161dec981421184220bba3f7c6710fdd4f960f5824ca7c709bc18753e184e24f7e31f907ca7bb47fc8b853dba29a20cc94b830323491c5633b814b08ee1c5424f53d98c5a1a729ebc04302c14f561419058a7a7192c35153d1863a04548ad482b822a20aa9e7c739279b1e5c9e5c33d06c94f26192873922a24f228d2c34f23493aa61a38ea8a79338a48bb86b4a78f1e2c0fc822ca78b1ce48ad53c380a2477a9e0c73b0ef60a129dfc73922a2456c96cc28120b10ae609d84f505724b640c353bd8ef61d1a9ddc35306cd46068c08288a773192c2a553b7845a08a4024923ca76b1f5c42c53b386f20dcc23640478092011c14d4ee58bf23b92945c17925154ec69c886bc9b8b0d246e28736a75f13ec1a781868ca70cc432984dd0d854eb61a78dc484bb0d3c12e447589b6103c2648474a757159c2b182a0a753178c0618250a70316949c053a7a5b61b2a9d2c1bd0376093a95ad307069e13ec95a51ff84a6093c03991fea7470a6c9cc81d8a743197c366539f84d219343208e7ca4831abc9204247848e48129bbc83326ee1a9c1a38165229a20cc12e82b301861e2c0fc825285670d2427d8dd70566061a9b5d36b0e6d39de3568e76a73b094c1268599248d24a6198864912514e6e32486d91bf504a6271832f02514d361ac934c825b193c26f812ca5174e64945829aa52f13ec1a7914d10664a5a980c35b26014e6614d8571053d4e5e3d487bb07e212c4231412d825a454a9cac74b05dd4e4e10b8768a7230a742b68fe8a71f20ec366538d89c21754361538b8ce20b128acd15920b1053e282814f03214e26386883aa6ab0d549aa53878be61b4298fc5ef263d4e16154878aa70712dc2374e678bae399a9c0c59d0d354dfe8b483648923111427a84908f6713dc3d947f58ffa1fd29bec06900da0932978c14725e10a36181828d04514dee1c692870096089a9bcc32d039e4d7a200c49f00da10029bbc5e3260d4dd6192915aa6e716943505371889e19a4320906ea6df06bc928c32d24a14b161a784fb258a4c1a9a8c34f26a14db613482c0a6d713dc9685289864a4a221cbc397044d4da6181822c81bb01a4042801501b94d9e27a834f1ba604ec962428b85160c3a9b2c62d0d3d4d8e0868160a6c309a433882c2a4ab0c9492a535f807e089a9a8c203049a45ec06185e326a209729aed2d503e21b429adc253049a16649acc06d248d4d563728366a6a7056c14d5351a2964c1a9a7c45f0d6545761ae915c9cdf174c737534d8cee053c162534b87d61ad2996c269247e3e2c356932ca5bf136c96f534986321aca9a2c64926831b9c6fd532f8262061a996c2691f160d5c3578e7ca63f172493053118c9e049c15052fd8dce175c6c452fb8bb208aa438c0c10bde21c28b3d16723a11b062ea86c0a55f13dc95752db9da220f2963d22f093d4b168a58186a52f375c94b8186a58312e4264840ea56f06340b052b182aa100c0d752ad837e3ea2952c20306be17dc48b8f090b3a45ea94ac1ed22f548e61a19238a34b4c1c8d2825ca51f454496352898d6a45e47145285812616e4910527b896e4b9292ad1510e720cb46ea8e290d6a0c0c9585251823e19fa926c6af040e0c3a91fc32d03a2193414e523b8bc6185a91cc825106248de6e28ed0a42301a4042467f817219fa901c641053d480632685a70d4547ee0e8864d054147e636e920aa3eb0e4421351f38c5a47362249210a38b0d2c0c451b782d609ac8ae519b864a466c8ad516581b645928d0c1cf02460a828ced09f20720ab4862412982524cb28cdd17920b1023e0e7808e80ef01dc0f9517d9bfe11ca8a7d14f031145be09881609e4f0c0c17a83091e4d459606c8028a2bf0464014506f84da18aa7f4c29d053e01340ec4fb784da19048e74e4f8cde393a7d4c26b00513d5e196915d22e609b42a5467f89c6) (ReplayFast.packedGroup 6 0x3e742d38687223a1f940ed88dd80ca00d494847e588aa09d4196812724ce402446e80ff0fd90c1600085a7071249943459281060a01949498e05016246d48838d951b9646c2182c0010b4e0e242028f5d0d0e1a2c182820f016246d452091912136447488c806b0aaa09fc81a81c9055a46e2182c0010b4e49947ae86870d1603cc8da911d22fa09fc4eb429391b6238416788d680cb471c83940018b4e3d7434786870d1601949408293075244bc7d6928101e629048c8806b2072467424080008527169c1c484051eba1a1c345913d22721554149908704fe086c0798a4123224294035903f03921f943e942939e263c5c94982931c0a02c48528275232248442c5806b1fba40fc11d91e680cb1a2c2c785a7071201947d2830506e62e44852806711d217fc2ec913b252624ac10c908691d31a2c8948fa50b4e0e2493284db06e6103489c861909860f5c10e8dcb11d12e460dd806d26b2420c3358dcf1cba1862474c5a70b1e3bec5c888e904563e3e4548e05244217f277dc43707222fcc47a86690a950c1629883050c0e44e4852913b043a019c495406587520554347858f0d163e3c81c848100ca0a9c9ac919c80cb1a2c343868f0b4e3eb481c912f1eba00060328efb1dfe0b4c3c38785235e039439687d3027a427c000920724da079a7d6c27503b653d27c7c5a707123d7434583050c0e10f49088fbd1f1e41147d6842313bd3e3e2408f8e9f7b09448548fbd084641727c7c2ad13c619dc4ec4f5d8b4e1a3c34590cf216a54341c48f8f1eba471c85f83a9218a14c41828607087a434c84890d5232248440358fc301a2409a7c7c3c30762431485f87310c0e49e47c790d52122543e016838aaa1b433c00980451eba0ec48d690beaa07169c2c7840d256646b41eb866910b142d6347868b216a433c2c79502aa1743b41d19106aa13086c0e45507894a36eaa82d02d055a425296dd2db25d95146276945125d9540e1d183bd1eba419c85f5501a1360e8c84a54ff821a11caa7ec4fd258553ee26a846d227f130429050fba1f644faa7cc15b08e51e7e05d871286ff1e7c1bf4da589da3692a7bc4db08d953d60f3912f04fe4312a79c3950cee49aa87dd13908b643eaa78d1870a1d53be26b92330a41419683983a320c953b626a9152a9d74dd49218186a9d313b418c83430a261f643ed87e3106645443cd92ed0d660d9432b862d059a1a7a933c26905ae499aa73c5d529b953962ea86db0d75538e19586ef0d8150b6375942ca9c30d7c36854df8b22487aa6ec6e727d5536e06692b8a9b30c748ad54d780e63112a6ac34d1b514d8616c9360a92b0c5ca4a45dd866a17720c1c3470305502e276940aa55f0d349574de1865e37820e6c03903990c2618480050b720bdc116417f82ca05fa3dac34f0f6910460988410a9a72b6c2528ad8a9a30d24632537f862e4dfaa67c7cd1bbf0cfc6ef52d189da4b44288547f86ea06eca3f54cd9ec60edc7bd54cb853a418c14d4fbba1463eec11e8fd8a9930c8c35954c7864205d2934c14b24d145f6093864f22fa4c42a62c4ed09de2c52a61c2f10589530691c87cca97f1f345415495864252526b5c4a9095635aa988c2e5262152f625484ab13114dfe9bf817484d704641354b8389da13bc2748b82a97713b427789d0a2f345e43e654b98e7238a4049832d045a0c0c6ea54b79baa38a41819148a3db0d048f654b5847e0972a59c7cd13e1282650489c0a9633194640936718f552be35387688177007400980baa95b1d0c28954ab8b3e152aa54cc9b094a3282776c4051dd9083610685b691db12ac4764beb895612a45f554a789562fc2151c2a3070d5296a4394899ec652247bd54a38a664652a50c4c9097611c2a4fc32122b55146a28883a9b4b369428952d1a5a21f62a4ec4ed25d9522e0dc948a811f0cb4114808f0459526e27286c2a9330d0c3d05497860609a47845495864a30e2a49c12702c152461df90e49be30c846f846538bae194aa47c4a916ed46860259264851b0cb40e791a1051a0a6aa46c31702e9521ea4390ef074e4422a45c1bd045152261d28f6aa90f0ecc1df90d8a90b4a0c20554838262127a135c45104d5520694182a0a8ff167c2e8547d8436079aa3dd4670c2d51e62b18567053951dea2a8a2aa8eb408c86682b5211951ce4fd8a0d04b228ca151c05105450a36196828c9b5313b46d4532796aa486e58e8e2d14ad02b6056802884d709ac90d418589de4c9c0c24a0993fe3aa4504547185f641f2782c32d1e0951be4678259119551b66778ea91a6951ae39c8e2ca8d3440488f83b31ee9519e2b583849ddb15ac776515f8082457aa32d445160d518e18b831506322a3aa30c13b28b5517e037945d808602123a1c743030d516e2779327030d453e1a0914ea8b310e44ee42a3865a012c02782a2a6db51344e3407180e201cc9b654578f86510aa2aca0304b227caa29d44113b53ea68b98fa9061d51463e08512a14708fc11d90a2a89f01c40348160a89b26fc12c89c0a89713bc1a094498a261d0c0c45447909a0622a22cb0304b22c02994c4ef06824ca2a20d44113a9510e274848ca88309644e951a590664534101835723494ee69e892431d5104be00f8013025d18fe31f93b8a7d713749f5530386860d045c2520982c6045498193d083af37fc0eb92090815)))) (q (q (q (ReplayFast.packedGroup 6 0x517c1ba830b099e06e407a8e1d01de024401481d504d63ed20eac30b05f207540ed856d045903d607a83fb17221c7438283fb1722517c18582f90a991c76a2f8f1906160be475b854d9bfe4aec72843fb81ea3c641fd8eb71e3206e42b98efb1cfe23746ff400b901e204c37c871d0016027a1fdc0f5078a0f1c2a681b91d6637fc2b985511ca2083c77d85770b2e0f7c3fa8f0b0aa215dc2d180591ca20f7c6ff820f0fe61fc43fd80e524b60e3c1fd8d811e0d1fd64018e870b521fd43ff454d81ea15346c28eaf1d76183c7634d85a7864a0c3278d84972303d46cd8f191b5637e46d18dff0ae60c2c17c8d810e6208b207ac0f5077e2e441dd83b71bfa369a789c24f1e2537f60dc86ad0d5e0dd42a585971df6010ca2f81d9041e3b9c78580ef1bfa39ec02f892a972303d41dd83bf244601bc6d340f59e322e446d5806f24463c645c88dab00de010ca2f837503723bec0ed8e7f01ea03f677583b51e0503d60d9827506d60c2c26780ef01ea38046ec809100be00a48af80fd1c421fb422e8f029e3306e42b388149e2708f45ce4f01878e3b3a77dc6af0d5a0dd4a554e83875e369a738cda31bf30f046d343fb87f61c5c77a8ecb251a37e26c2c54d0a9e3cac6c08ef697230ef478148e98d5e0c2c18086ab0b2e4a3412685fc91bb15442cb8f1f041e244a41ac3b91d96184477148158d5e1ab41ba93ee900739e47388d811d051ffe2a685a28fcb3c0c1d98da68f0b3b8c3b0cec7074e36fa3afc2af056a38ca3aac7551b4e3b3c1d38eb28eab1d546cd83b11d551d561d183bd1b3d1c163828eb3076e3b9a3a8ce97075e3a42382c3bb07823aba30fc61f074a0ebc759461f9d9e0eec755455b8a623caa2a8c6af0d5a06e41b985730a95125676b85311d95124e78385311dcd1016036945c87ef1bd417193ba871713ec1a690770bd60dfe3a5938e860b10f42ec8618857f0cc426c92f480b71e5c3cc80418e7245443e0803582e64162018c03506fe3dca016c4a9225100062d386870b1e1a2c000801b00260064016804f008a00c4a7981f3248e014c739860d0c0e082c93085b729421b52018c68b1eba0004016804f008a1a1c34780510542012c0158013057e1834303822b0062010402d8f891f0a09fc10d8b8a80b70c141d8805b227a1d448074305a1360e2c88d42bf80a60e7c0b0405380a60afc88883ad22510afe1d883c3220d014e7bf8f7907523dca020cf59210e0ec4839402d8002004c2c7868b005a46a401bc053220e438c1da9110805b0004016803f0c1a010c11586870d1e0104150847300263d743458031006e0afc13e827f20210afe5db8b8b043643ea032c27f08be2eda018c58f235100b62c7800100261a2c01a82bf23520dfa000c5a70b1e1a2c000802d03c2181c3438f5d00ca0afc1bf926f060a53cc1cf8251006243f484a902d047e0ab45ce8677256500c61de8031214a154481f437fa1c60ef488843059fba0ef47e542bf8c0e3d743458f7324de3e1c7a2823f073e3d4c959922f0cee3d6c1288d8483c307847b38f7f076a3de20f0c1e107860ef487641e1a1ee0ee4894402d8d16163c34385a71eba00040328389005a3dfc8889279073e429481f8305057e10c415680590c324a347ee823b0aa207840178761210e1e2491a8e04860b10142ff8fa52a1e44ea016c5a707121a2c2c786870002019418283c3057e0ff420285ff220e3e848969279005a0e2c84f42bf8b4e49941c484db1eba1a3c343868b06fe4a04303843d07ee124c88c8f9d223600b410e838b21360afc4e9822b29263812249c5a70b1e4acc8d68669092612549da437fa20e3eb430c839f24f24a3481c919d213e0b4c7ea80570f0a08ec41a43058d163dcc34592791eb60e7c7a980630b4e49941c484db060a494c2ff85d91e823e1c982892b04323d62182c68b1eb63d741cf8f53055a018c7c28305251a181c7a29503047607843af876f04b6083c10d8f191eb10c167ad86191f0e49bc21e823d04a22752032c03506e649941c4845507be01941d483b11f123de494088570c0e3d047c28f87043a15542d485c50ffe200c40a870524963d640dc8e0503b209d4196863b045a187c7804065806a3dfc78b8f13075a016c894928110ae181c21e8fa5227244ec10e89df13a624ac211822b214a3f7403991e2806b00d47bf83a721ed00d61d183b11ecd00067ae86870d16000401a80530c0e014c1c78065074643f487f80f914824844a80815b04a208f4239900108be2e92032c053227a44ec2c180f914820554852815b207e08f4807828123cd014e02990f7074244a2029c38f0752542a01bd065210d00d600086870d1600d401b80f3236900de8719111223a0ed422d950b0c0e2034034806d1fa2094484d823b29f22e9201ac0010d0e1a2c01a90e3222244747ce855b076a116c01b950b0c1a181c88c911b24ea0fb41bf8800806b163c83340018b4e1a1c1b992650712136c000830500a6019401a81f502b6454a032c43d09b6169c2c7868b0bb2103430c822b07ae06e47c740358d161a1c88e85a70b1e0e2493283731eba4a4c032827f0aba3e7401a845524da1d5440a863b0c3e4c4446b8b8b0ba2087c88c40538b4e49947ae86870d1646d452091912422426c7e8911d1f3a014c0359035055a1f9494988dc8fcb3d7415681b30d16) (ReplayFast.packedGroup 6 0x21430387fb0742079c3c291208ff7006c01183d3010a0dcc83090f10f0b086c46680f30455160e1f6891486d30da48728559874a447a1b4c3ab074243ba0fbc0f90109039e00d802307a6021407380f90c2d039e41f836906e6039c30c86f30d221a5c34588f9102607dc83090f10f0a43942ac821b04b610e492d87fb0ed907de2c183a103ce448489290c1224e00f42af85a924da18840fb4813a2460e8487940e78036008c1e980850a7e0dd407788eb072223c40739269120a491c12888d3214617ac7ec43d386e60dd4409883507a618440184835a90e0ec41e383bd21b5204e1e988450c22204c41a484586e60dd4018481386ea0dcc409884387460ebc7b24475864e4d521e9c3d308e920d61ba83732911039e28180e690273d7c2a3c3bb1ed911d61ba837308ea3d8c7b583a11ee911d61ba83730a920dd41b990e508c30e9c880441989de0d1ca5643d38a8e0dd41b9884280ab0fac4b64027804e0dd4011801b06e611d404280ed02b6055401b805507a6439486c902b1f920eac20c90ef000243d424f898087a70dd41b983d307420edc8028fcd22121814348910d221e11cc20d846087a70dd41b991011fa6402c1d2911f0c0a1a44891912508e6108c2304055804e0dd41b984750036008c01b808501e601540aa815b01da204c1da883507760e8c88186910c1611cc20583d31315204e1ba8373006e204c86b9029075e12048738691000211cc24f94bd132d204e1ba837307520f047e28ffb21b6181434890df21c211cc20d845f12f911d6013837506e611d4409884390863d7c1d48f6090870ed41d18f6890273dd41ba881310830e847b5481386e63d8a23ac02706ea0dcc47c84750fb6151c28a854987720eb486c4547877a204a23ac3730e72454423a8e291212024c2dc840b11cd11d61b989071b02204c8724027804e23e21bcd1791c59009e013843106e6151c2a483790fb61ce48a893751c524164484810d012618b42dc847510f10de628a85130952139c27683791312039c4c945498882151e21e80f7004e10c4011805507a70c941b9819903520f4c27585130fb21f6c3f1914d0e7245443cd937520b2151c140854926ae23a44ae454986e615222a3c7391c524dd419286a506e6151c2a4c8e91181151e39c816306d241dc2a481890196151a2a4c34f068e0d044b5894712a224e449286ab1f1638b44884547830e03fc3f68545836a06dc3b443d3864a0da442288bd12ae13bca2583410a261f643ed87e3229a1ce43cd914326ea38a41b2805d01fe4efc3f640278862500447c84ab0a2a1f6c39c9151121216e40138545087a25b449d8e2d07a51516013887487a70b94a5c8918804f10c447c84ab0a2a1f6c39c937522a2416422c81110fb250040b186a509d61e3c1e583d3004e15144319151121216e482c862d0e7238a40499375021a14e400d922105ca076415043f7864e0fda2a2c4310a2a1f6c8a889090b721ce47149375006606640d4821d01260da404f87190a8e488445888430a8a24e22a3c3691156210448885458dee032c9944027886223e425585150fb61ce49ba915120b211643ec86a502c613ac3c783cb004e249c21e885c804f10c447c84ab0a2a1f6c39c937522a2416422c87d90d4a058c275878f079620cc8a685490a8a14fc29c854720ee4abc45c843d004e212c0b7888903360dd41b986dd256200c245cc441033222e228bcf9f0a2e3e921bcc37306f2465c46e8ba281cf0dd41bc80e69b031ce48a88e2907da24225d1c4db27652e461a18364920f0c9439c9151269638a2474c73922a23b349ba48dd8c5a04348cd483588b611748cd481386ea0dcc1e1880f8762435a401c9071f3d1e16119823f047a3f24a6b90928ec311249c192c28eab0c948b5890888d708f4235471da45e23a2230c46112f9088e0ad8e2081eb05646df406980d21c741118e5101ea1d5430887608eab1d541d683a71d5d1d566d183a11b3503d603482231ca203d438e8d9f106a3aaa111c71d00d203d43aa92830f0a133c25e84090446101a3aac7550e3a01340938e048f0b18443c2475580d203d440193c30ea9200e25e84cb1b811c7638e806901ea1fd66d58ed307621f9238ec06901ea1bf614883fb87663c02148ce831b3d06068f88da307663b2a034c0f5008601a470293c30302187c769418180d24f0c0218e0501ea060430f8eb683030e942a6406986020fec034806b00da008c07a86af06161ab418381b9010206046fa8e751c6a0a4476985670a9609342c7823b05963b7c15a89fe85230fec03580f51c6a01b473a808106020c1c14882cd055a0b044ec418187f60204180806b00da0c1c0c083af05220b341608e7b1c72128e15689d8852303d425e84cb0c3e1d4494186fd052106061fd830100d21314035806d01ea0c2c265824d0e3a1fd42c7858d0946057c1808307059613140c881811c6238f46f3823b08462e8a0c0c1811bda37bc4018e08830306047368e891d0e122c158823f18d906060c08e9d1e66200e24584108feb0c04185824d1c0239fc11d815f1c7639fc18083071b6a3a6238ec3fb00461abc35681b90aa2152c2b38eb70a9b0e8c78143fb8086021407c8043010a03d418582f90a9a07560ea83fb1d9e0e8477343fb876a0e8c76541d59d563abc1d48eb281eb0fec5c8804300de)) (q (ReplayFast.packedGroup 6 0x166148816d01ea03f42088059245e3b4c1d88f0280b339fc349868d1e423c8c78186210b1218240348e5b0aba39fc02c81b106160c041278f1f047a1c5c468875d077a46bc9248eb724fa16a41fdcdd91f663c6a148c6fd052203d4349868d0fa20f1c1fd8f111cf61c742bd8f0b0fee11aa148c6fd01fa03d4148871d02be0c2c180824f00d20be46c98db3047a183c11487e1171123c62bf8ec28523057c148449380d2395c10d84930c3d1bf60af922f0df91f4603485530a9e3992208c15f1b55079673883c5078e3b9a07ec15f01f9060673c83c11cf503f60b680fd03023bac6d583ad1da503f607e816d01ea01a420881e50fc21f4472d821b1e351f860348d8f043636ba3e8c0f502da03f420881e5078a23c477841e580d21f8448981e71b46154c01787d1235e1fcc2d1857b03c9244e2088913251a185a489c7e105960f149178d8306160c0412692271b251f867758dab0bc30f0c78141cb80d217840e58e608bc3086c10c8ddc88230b2c03486af0d5a1aa42b58fb30bc21804a3f84110fc2079c6e88ef51cf208f44b647e186160c0412787e1078a364a3f0c0690fc2244c1e28d8e922708641e28d7e8fc32e241e2823d1b6510460348e5b1b56376478f8e7f0432244a165c06906160be41138fb3119907963468ef881fb05b407e87051d6d03f6382816d01f9072e10e8dc682db1a5c07ac4111e4a0794771816d098a132c34787e109323c5c0e583b101e9072e7208f3906020c1c0e58e8d05960ad45e247e18d1e3ce423f8f168823079477183af1e2d0aee2b78efa83cb3c5c20884c50996079476382bb093a0eec1de8f2503ea36fa15dc1e5057649cc79242bb87763b1a0f2c41103ca167c2c88f2505760f1c0aa8dbe85773ce47928e8d1c82120c15a90150fc21a620f2c4111e722604792857b02da131426583c7078236fc77f806f20be14c415291951e6a3cbc705849d0ffe0aec3f88e8d01ca091402f81e493031abc356856510b246a2208c4111e4a3c5c2cd8feb0d5e1ab403788591b7e15941de8ec68823166c4c090671b7d05b60b68dbf08223c944c0c3c71e2d1f868318e2a8823000434e816d1b7e3c5c2b18411102a0ec4771441180023ce40b68dbf1d4a3c5c0348e6b03763a343f0827d077a38ac8318ec682db05b4746922f1e2e3b8c0e5c01b03761abc35683af07463c9476385930aca152a0b6cf171d4a055472081cb1dc61f4c3ae91af02d9072e7208ea5055a0c0418381df0582072c2cd80011e2e1abc79286a30776236c3ea8ec6839739040ef8f171d4a13142658f39093a120c208416d80d239ac1d483af07463bfc7928ec7250214c46f281cb1e5d01c6224846c808f006c1ab820304d23e2c8db816d0612011c014807127c925f618182f5053525c60288dff2442477a4b6c2191bd502b600d80a3015925ae00d856d1c312576957914b20ed255e16b922a92a30b349ed494785be4f6a49dc2670f1524e61ac814305ae49723d5c7bd0f5507668a68833228607649764927a65208fc968492589fe1b3a48cc317172124561ad83dc85ab0d4416a4911815e089a482c6eb1b110b5616a925c91ff50348c2415982b2127a47cc7070d6923c6034947c919b0c2c46648eb80d2089a469cf6711a63dca474c0c32569239e8ba930691a70e947c148cd80d208a2460d323264122f619892f291734cc471648b1864208740ba48ab80d20c2c17c822886cf0c9c1b34893a9e24f42444c13b092121e636c8a3e86eb0b7c1ba48758a1e1f763d687dc90c70e44212485d84060fb61af83ec90a747641b2484b886a144a422c3cb210920fe19382e126a9204e1b082549017453475447fb8fb214523c2c5d526390d9e17183668edf0b5423a47538c921bac6fd472786b23a022c1c5d71c1d157e2ea8e0e8a7f0cd42eb86bc8a730cd495f445d824219fa1f6c5f704a50f4e19b817a86d30c9c1b4437584d20d6c9c54373a2d2456a1b4c26905aa0a7a11dc435263107de8c3851483e70d0c6d441d982625012074c7db22a24baa073c35b26c101863278e8480ab472c286402789fa126a00dc0e9004e01541d481f303b2039c1b983d30c0a182c87590e9003603b40798fc71f2601847018423047e021c011c80b0e4e033a00dc3d30046006c042405587a6008c00d81f703e60f4c074802701ce008c00d808506e60dd430590dd0c0a437c86b80ed01e63f147c8840b083601520f9c0e9004e0f4c1ba802300360dcc1d183bb076a0764881808501e6056c30586911f32400c882840b08e611741f6897083b3214c1e940e987a6008c00d81f706ea0dcc01b40e786ea0dcc07390db0782435a073c3af0752439a01ec4fd0a41009e1e985390046006c042803d03b607640d092fd112623fc0d58026807b0dd40738369221241a400d802307a602142c19101007a086410d8f9b221603a42ff8fcd221a106c475403d86ea41a41b990d90abe00f429f8023119a47ac3a9876f04b608cc0f99097047a08ec8868fcd0bfe03a4115458386ea039c1b4910920d20dcc86c801b00460f4c042880d0c1a10f47cd822b221608642c1436986ea039c1b990d90036008c1e98085076e03e488040e786ea0dcc07383690c1a182c01b43698036008c1e9808506e60da2073c01b00460f4c042837301ce0da607c836881cf039c00d802307a6) (ReplayFast.packedGroup 6 0x4c42382c2691e511bf6352877489630fc425884648bc3178439b46938cfa19e40c0468d89da1c1c975467b894a1114287880508cd18fe101863e8cab080c8cc863f849a45c44b582268047008c2f64373862e0dcc48c463b8e7245449f446298fba0fba30fc5030d9d01c626c84fd0a424fac32394ed00e2013c42b46098e7245449ba91630d6517868a690768ba3536c83b45ab8b1e18a40c044bf8d7e12dc25f86d322e60c1a2d1c3310c924ec22d0c53b05b209a429e85330575162e2ca918d0b5e071a2c4c6711b9901d603a83988aff16bc2cb818087c3041415482670e5e04f2100c165229a1e3c3c58189011a16ac1f084150ee608022bec07f29ba0bcc17891cf0da217cc0f2457b8ce2470a2bcc83710761ce43a581890aef4dd43f68e288abb04fc0a380ac8ab713bc3a1850e8aa7012c776838d0ade1b0a00dc01b1e09153600d92ac8a97006c7d445318036457a267c01b0c7d132e00d9422897b006ca12449580364e7a249c01b1dc911b600d916488d7006c7ab445b80363c9a208c01b10e10fee00d932c8693006c33d4307803622a2180c01b1b9d0be600d8e188597006c3b842c180364bba15dc01b1cf90a4600d8e5c847b006c739412580360492102c01b2679079600d933483c7006c2e840a1803602820efc01b0409075600d91f68393006c8ee41c7803647420c0c01b0a9500a600d802881fb140c33786ce8017002c31d40ef81de484207ac04303b5039627688f880cf2ffc60c80cd163101660228386805f00bc03381c701ea0164033802f01ca18b4034854f01fa395c0ef922f1d9e15f47618ecf075616843f280691cae124c0e440fd81ca18b4034854f078e0ebc1e0922f1c9a07546cf8ecb0a623b5c3048edb0af21ffc3f991af2a1103960dd80e51d2e1d4474f83bb1df615bc74740e581fa03940dd8181075e0f041dd81e503c608f41488efb092a187a148c56f0ad23aea11ecef70ab63b020f2c3bb075e06ec0f28efb047a15bc38e8f30847b1c7475f41e580361abc356861f1dba3b6c2b791f683c706041d780690af248bc30f8edd1c9a418c70d87ff236647a20c0cf0f0302071e917861e8303006c0348e570aa606ec35786ad0ade418c2a58e1f0aee3b0c8f440fd83760f1c1d983bf1e1e3b3c15d8eb281cb06ec6d38db7075e0eec6cf82bb1b3500be033805901ea01a418582f9060e06040f280e501fa00bc0f18d8f1b4e36dc1dd8d9b0ade418c30787310536361c6d78d7f045e071a0f1c0690616133c17c84c5097a0c1c26583c7077e395c7878eb30ade418c30787310536387c783822f1b5a071e13e821f171503f674b83c71b2d03966c983c71cf500be034830705f218b414e8301005e363c6d3827f075e03f46cf839f0582362c1568bae805f01a418382f90c5a0a741e383b31cae3b3c01781df24da071c3a7839f01ca1d6c71c418182aa06020e5c2cf2795060607a823d0de60c04034830b05f2060407c86090c1e093c1149452830301641808307058201a403385a101ea0be435486ab0e0a0604165857f0522195c342829d0fa2168c3f880e503c60fec0e58bbd17762ec45dc83491b520f04a7443fb80d239141568e2e83c72e345df825903c50a4638285a100d20be426283070996127434f906305360a443af8baf178e2f142548e571d2e09f470f42919e220f0477c423d8dea03d20e5c1df0782072a0eac1df075e07520efce9704fe3c3a0eacedd04fe3a420e3c30706020b0c74b8e7b038e3c420b6cc1b155e027466140fd9b72365c180830703be364a033c0fd00ce05b20e5ce9304fe3bda0b6c0f500b205b4348806906160be40ea85650ac208a4034823d03960a4472b83bd1c910a46148821b1e0e0ef475d4291971609fc76083bd1e1d08f60348d971b1e1f847318db683ab01a418582f9060218140ea93a50c161bd41148223a8de23820eac01b0d5a1abc2d2854a83973a5c74783bd1b2d05b603482f9060e1a4414e406781fa016407a84c5099605540ad816d007e03cc520868b093a07d403386910479019e26584c5093a01a418382f90536072c0ea80671d9e38e473d87df1e2107567198e6d1d421f7c748406786020c1c16081d51c6a38c471f806723c907560ea8e891dbe162c3f441d58562120c65741cb9c2a384c7068e2700c647920b6c069060e016417c829b01ea0c2c26784bd0996089c30581cb02da088c7d8846f03aa158c11e8c1b06fa3acc760845f1c2d08f6034823c83ab132c25e846f0d5201a418382f905361ab432a861103aa08f611e8e451cca0a0470841d5921a20540ea423d9c4a09fc1418e14844712f426584c5099e46ac18582f900d2089c1838059053603d435481cb02da3ec46218c17150a11bca008c3e82db184420640fd80b203d40b680fd1d6d05b60348e9905f20c1c11194cb02d9088e0348e5b04fe09f479090631c4103f607e854d1da503f607e80691cb63a64148823d04fa088a148c06905f20c1c9a9423d82da48bc11e86851e063adc25e84cb1e4211b422d8bb6847b39fc74c8301060e3c8c0efc2c3038d05b60348e5b05962e2c10d821907f503f66d587f501fa178477540fd9b560c04183816d245e03f4161416d9b563a6493580fd1cfe3c8c157830b0602077c3048f131e3d03f673f80691cb600bc74c839f1c760ab434292911e41))) (q (q (ReplayFast.packedGroup 6 0xd048cd94eb22b61cdc39c87410f2e1f6c41883650a2636ec484827908fa08025d8c3572672080c12681eb03aa18fc8cc82cb149a080c582835726722594589824d03d619548cc85e310ba2c541a1883d0d9620642798b0e974306ac5fc4221a786102a0a6c3572332080c1f69339049a07ac32a81d5014205ac1878329016218fc2f1814d14da29bc53d8a71068613dc365883b0f82212c0cfc1ab14ed05361018357267225948cc85e3049a07ac0ea863f012602c432a80a102d60c3c188832907da2e841108e29282e1cdc41b87db033e05345d88bde833f2efc27b93db09da2c2c0cf8be4977f2fa427c84eb162a067c5fd4bb1829a2fa44259244829b0d5c9ed86c70d96195c1a182c5029a2c1a5d0cbd114f22ff45f3817506864daa0eac3570d5a46643578203049a07542e988aa8cab0d5c179826f04e2028432a496586ae080c12681eb0d520cd44b280a102d64f8a4b2c3350d520d5c1018309237a1952165c32d059524864b28bc105be24842778bb117b22e845dbc7d9095214425d0cbdf068213bc8a6883303124c1c11f93db17412ec64b28bc1131749a44b4d22f08ed25964908bdf26ce2f644b291cd14de262c4b48bdc9317112426e875f1b2204345d982cf06e525a64908bdf26ce2f644b291cd14de0c5c91c94290b7225a49ab82cf275a2ecc39b8061262205d46ff809317aa48844ae8ba092d311243ca87971be612dc31d49658c5a193c3238bb317ba0c4c497d23926912486472834109de24845ee831912662f04497871d059e1c1c5d949338dba47e416f86710bde17cc267869c925f04c409d87ed17b1248647287e58db21f942bec6470af924461ab830304e20be224ac2d909291fce37687f2908705a48ae47f18762210a01ec4d500791f8636d87e08b5706fc2d5475f89ba1fc22c4c35f0ebd0c2e17e830a8acf1b7c2c440f58ace03d22e6c5cd1db12376190920891af0c949f448b38d52459a15dc3570575225e18e93d491070cbc945449586ae12523dac1650f690a36091828c8547519c151487d85f6525a1fdc2d907f515462a891e088b70b94a19430b8616116a208c6dd082121ae28186930da52196138862a90a7191c8e648058db201fa3ffd3db0f291b8619b83558db61b0214ed3db14cd09fe3238337024247542398fb307a509061aa86e104a908e61018eb4846b214c288422584de04fc90240eb81624bea00cc8cb0032089446581bd037208e4a45822b228e0c4419a833311c2235c049888f053a0cfc120937f11f6058c04981bb03721a9471487370e8220c482c827904fe1e2c11a823701d63eba120c7f5111e06e4441887d100a0904432429d8fea223c0dc8933053a24ba11cc225119623842dc81bd0372175c4278911111e1fd411c8933125e4a240498227065a235c14ec8050482248211cc5d7037206f448888fb067e223c18b81630b7206ec0dc86a512121d54412882f059a1c3414e937511ae09dc13e878b046a08e4829860120a1114e1668ed0844b232c22987ff10d6035c45981bb037a06e411288dd044d08960dc81bd1222225c4b485b9012608949448e6712c925a606b88b30376522c46ec2f126a2207c4b447ff919600660d481a30031114e46581bb0372213c06b8bb108a6207c3ff8bb7059a23ec45288dd1202262c41e88cc976f0c5c0dc83650f2e505c47d4bb1837206f45d7c911111d201618b880492230ccc488496d92da4d5a474c1bb037a093c12685e311d12e8e6ed825c971b195c15c4b89859e0984a15481f837606f440f4453866a399a1bbc45306ed290630182508e2b0b7c38a4871894a516a40fc35f10e109060dd824108ef0b7c23b4241837606fc120867106b60b7c16142419202235c4478a410ffe20f45c186a5062e058c0dd81bd037e06e4a4e86cb0cae2e243ca8797229a1ce48a893bf228a38a49ea9349121209ec049878b05be085c16182c7103e411c1788131044e09048a18b16971320f4a4e8657062e06ec1b282cd277e0b1c3a2813122862292557c4a91b7529060dd81bf05be363242bc62d10ad265e984852093271b7c12a498ba82e1d1246ec8d711960a7619681bf03720a7446e829a93131e6c48c48f989fe23e24c0c4ff262925b63ca896ba29a20cc46649138de6372a486c3191daa1aca47cc6e31b9523468ac836491530c5c45448cd84ba4ea498348c789c25392454c4ef06ca4dfc3ca8799012645343e081890a26030c21880fa90e317dc1274857821a53b206bc1bb037a0d7406b484d89da1b2a1e9c4e507a520ae419878b04721b2a06bc0d704990e5e0d4884e804b0e242374019865200640de81b9004a0e5ca45481f837606fc40f481589fa135422491530d121272402c2cf282e4f323ffc3410686231a3fbc26110551fd60d5884e8fe713646e5843b0baa4b923f5c7eb1f7241a223bc14b08ed1fc632391528fdb140ca0c47e989de13ec27c8d648fcb19b433381e529b90ae616782b88fc3171c3f083dd096e130c8c682f50b6d1f8617882fd231a12ec2db47df869247023e8c67d0c3d1dc616791808c7f0d5c101825302ce0ccc187826f04e218fc05280b300511d7e2fb86d685f3094c17c824c8ea3272c21a89c88e9f210c7af474384a64e9423642cb84d2011c3568069119a0b2c14e40bd803a004c05e471d909a061a383c0611ca2) (ReplayFast.packedGroup 6 0x500c36447ab87e21eac23248eda2aa1092465c34b123d22fe983841b04b922ee80d937490af454439c937510ae416205dc0bb0731226e27e922c88df0494014838308dd01f60d5807c8fe7474c24746ed8c32135e31e821c880f012c8ab407d8dda1bcc03e84d7087623e448984c309ce140444d85d529ce176c20387f291370dc41b788491196221c442887b02ca1a9c3c7877512d6209441b886720b2375c16f93d890b723843d1c4831bad01f603e886e8ddb01f427e891310dd101e8d084068b37487c1cc853300260e2203ec19d00fa13fc3719313035622bc424887310b610cc48f407d87be01f43d186ed0b36226a376c4d50dda1484260864729ba53ec94c84708b3701f426a859b0f461bb429084e711961a9c0b188f48b37067435387a3259a10fc2cd884910aa22ec0b788ca917705941b8836f11da211a44dc43f110d1e8e0ce81ab110a221c46583430d4a0dc41b78163109213ec5d188e10f1a1dd425a82cd026220ec41787450e824c1c6eb905904ba451432b82b1047e219c140885b245621822cdc4fb11750f262cd82a4834f0e1c1c28013244501f60ce890100fa069c0d58876834f06940d586a706e20dbc4238163062e212427d878f0e6e20948a2845f11ea1acc442407d920224cc45f807d1136069c43b407d89f60594353836b06e20db41b783170f1e1dd443b87370f4620943a2843f291a38b412e8093123a030c966898d01f601f49a583c8926724040d2896502ca13ec37981ab06e20dac353836f0f1e1ee4231862d0e6e0f7c42393d11c5a21844998854915f0cfc1a088ae974705941b8836f261a236a5d0c99b125225024b5c6a706e20dbc27992a91ba525960d58848923f033448f4933854643da45dc4f71175247e1b6836f09f2468c0c449018356221a47dc657003123d61b8836f03564b3442a88cb11db406c71648e9a4fe0fc2472ce2d123d23860b2837106de12d43a6818691b70c649ab48cf868214b429388370e8a1e5c6eb818724be4d5a465c1ab034a211a459c1ab10d91f261b8836d0276123c3e4874d1d5106461a48190914b28e421a8a42911f080c179826f045245c40248028874f223c87c83a7222d223e1df83b321c521ae6b88d7b15fa500467141d583aa294a427d14d10662e8a40fc203276d1fd61b783710ee90ff61fe94668fcb13b42778b7c8fbf17ac3d047d58bae1862391c48308fe4082349c6df1249168e810902508fe408a2d0c62b20fa12e4264840d250d006600c87228b1700643f2419f8032067a2bfc01910d515f600c89328abb00643ef454180321572298c0190af9134600c857e899f006434944cb8032162a25ec0190b41011e00c8046815b00640564495803214c2249c019099d11b600c84ca8823006425e43fb803212521cbc01909250d2600c846c860f0064208430180320fea160c01906910aee00c88b285270064183429180320c0211ec0190581088e00c82ba843b0064148421b803208f2092c0190249081600c820483cb00640f241e38032078a050c0190141072600c87d4838f00640e441bf8032071a0c0c019030100a600c8028837b0bcc35c862a837716e491d41b989c24fda01cc45f0072134206bc4fd2329006600c839712ca035a00cc019072e238200cc21b109e22940dd81bf06c606e40de89010032096410788cf12da23a4166835705261b9c2d141bd8032096440f88ce837306f40dc8315062e2ebc465421b84360684427421b914a0e5c47088fb0376223c3fa88f5035e259446582230436096410e88cf2852207c412896b1201086e1a0896511960de4472843d09de0c642a081b902ea4a2439b87390b7245343ed927b2286062428881310186086c07d802120ce4b0c476422391c20d044b288cb06321a940b281bb037e024c0ba928926fe1cdc166914d228604c410a8223240a1e2c15488da92cb083c00c40d79196238412c884f01ae233a263c2e50b450bfe17f84c707b9230699088c122560efc7bc48e389fa244a46fd2bd25d523668a68833275e4b846eb41f1a5aa07c436748d58c3616bc30e454d8dd2416a0e7c1cf0a991bde07f805d0ded1bfe02e80870dfd134607f84d090bb19ac13882c48e47137432386e729ba173c2e386bf0d320bcc2d2907d030119562d393d28c7f1a7400086a28c030cdca4d45518ac6158435d4201856204f20eaca6125d629720cfc16b01420c220a6c34309da503a067c19906ae4ce4101824d03d619540ea814d06120c3c194863f2332178c4b2820f0466067c5838a6d07da2f4c9628bd117a620645e6834f09f6238c46f8131027204d416286570d9a20dc41d87390e961f04714937504ba021c01986fb0dee1c8c38c81ab019e027c4258bce833f0d5c99c8203049a07ac32a91990bc625945d8819f10ba2ff41a08ba125a220642548bf4833f080c1f683572672080c12681eb0caa075431f91990bc6080453d92c502620b1432b867714ea067c165c4a903e508061ab9339040609348cc82cb03d619542f1820106820a9c9629307252e20ec41e87370f2a1d2c46a88d91c524dd448c825d010e03fc01982d300ba3fb2100c3572672080c12681eb0caa07540a68309061e0c448cc82cb03da2ef440c8bf728022fc4184820f046617c40d584cf17f6080408684730aa208ac16086010bfe208a100c4f50d4a)) (q (ReplayFast.packedGroup 6 0x1af42b783848aa7219c255891c86db003c11d886706da12ac4c8436d86da3b8423c823b0a5a001c29382550cde1a041af8f3720961984745881d0eca47f4751815f0cc501f6007817d02fe05bc03e81af048208ec44344a18aa61b641b58ec506da3b84250866285031924140400f801e18dc43b45538476154c4334663878636f2188c64709ba05fc36c880527d60bc4188915b021a11cc238856b09821b4c1ee85af052518de0078867095218da31cc23b120518de11d858b1335003e433823b0f0a1cd4007845510ce1e1427785110fb21f0c358823b0a5a0dc4293852306da1f24a218663102e204431b86471e19003e0bf88670f0a0bac27785110fb61ce48ad87bb0fb21f0c358823b0a5a0dc4293836d10a21f24a218663102e1ca4408800f27a224cc4c8400f8a5a0dac007800306e2148c08b863908c5214611d87359266266a140c3310e0908ee140823b10ce13b40bf837106de1a9c0b1908503522152140c23b10ce13b40bf837106de4cdc3ed851308621a9c0b1878d105e230c3a0942d0502456c0ba810d01261cd482c86b5269618b42dc94a110a246ec0cd88b690a305fc43384ed04760b9ca168735069e1bd447a4735914608ea140c23b285a0b9c0bf886706e20dbc2769337106e0ba418e83250d92251432b864f0dea1a72005c2811162002a300c6e70d3a1a8430c863d07df16940f2423b90a222d4453886706e20dbc0bf9337106e5274353816309da421418b83ef0c021cd411d48b590ce13b40bf837106de4cdc3ed85130e8a20dc45a930704ba106c4aa485183322142462c4dd038e1aea424c1a91091230e0bf886702c60dc41b786a709da12d245dc17f11ca25ca457c17f06de0dc40b1878f0e6e22bc0bf879d0ebe24dc08694d8915f256c9e8887f126d228e0d4888491431a6c2d388650301227e249869b0b4e4f840c048958ce24c042608891241a482c2f985ef03ca4fc40c0489184e249da43fd3711b12192417281e50ce61a72315c6a9125236241988649097212dc2e785c7097e0a4c17d862b0d9e17cc0f2487790ce21dc254898690ef12ac43345cd85261b4a2b9c2e500c24c4432785730d3a0a4c38385ef0b9a37fa439c99113464fac436c0190b9e171c334c6730cd20602433c07d11ed21860bf816306e20dbc45d485b821a16c6316870485ff1d049e842bb8d560f7417f82f10576134c2d8918c882f17bc3f04195828a1fb20bfc17f00fa105c44f417f912205fc0ca81a110ab12ac43b40b5814e02d401447a590fe22720bfc17f04fe0684442438d90761f0442542018dba0d8412a897e82ff08040ca81a1034605fc1c6886d09de1a940b287f50e8a0dbc1b8878f104a4d24443862d239a21ec2be8ea910cd0e360c9889482ff064c0d0817f10921a941b8836f02ca13bc3c787d910de212c439417f8326068c0d08849071a13bc35281650fea1d141b783710f1e20943ca852d000e11e4436887706320d048a188db28524bac0c4886107c205fc928821510a91806007800706e20dbc0b283410f1e23843ca813d05620d922a9c99b094a26421f7c37106de059495483ee8403064c0ca82010aa6059444a455389da1a941b8836f0eea20dc44a83ef869e216a100c20109da1a941b8836f118605941a7878f0eea1f6441b87450a261b2c1f7825c871b21ec2528876840311e40d081a3032613b4352800f000e0dc41b7884910da05941a788e1071a0c6411d8775103a20dc9388201293908ee1b8836f02ca1dd446741958aa6065411d81a10d4e1e1430043ef883625fa11dc23b0aa50e6e37382050ce64dca1c6c4fb02ca0dc41b788db0dfa1e5a11dc07d082d065e275823a832b154c1cd807d071a0fbc0ca889d032e26541208960832f1a943d2895f0f0a065a3d2c6a506e20db41b785030cde090436e931301fa36744aa89230bc622d427580cd02ca1e94217489d933209044b34195832a22664cc887f8cde140c03e899d06da0dbc36e931301fa36744c28935115e178c46284eb019a10bc8aa8188832b01f40ca8417834221fa0cac417032a223444ac1a11091223633787be832b230c0ca887a90eb13ac4bf47bf8dba36721f7c39b0aa60e341f789a28f0b0dc41b7816509de42121f7c07d133e105c0c988c8871b1b9c1f7931d071a17544bb438d87de0e343c28972871b0cdc03f8dfb263a1efc1aa838c8f7f18f42b4836b06da03f426890d887df01f41b5837106de383c13f9341040a1b9c2dc862d10ea118c3df87ad07de10e44ca8847133d21d64c38991108f17cc07e4553908e01f444f887509da247c2a9487580fa227c4518901111a0e6c44e8503082e228436d9313112a226403e889f086e232a20bc4ef11f10e6e1cd807d113e13a443a891f114623e4450841712671b6478a491f8d4e105a480c199108d21d61cd88470aa70664446439b80fa068443f8901034213a42a9836b06de21bc48f839b10ea0f4a1cdc36b06e20434090839b10ed247e21a8872920306842af85538aa618060c988488aa7154c442816509d2180247cc1650c030dbc1b886a52109154e03e887e882f0dc41b7816521090e3619b84e50aa60f4c0278417071a15ac30044a180de528c2504875812621d41f848b386e20db4a2191891b7501f60d6807d1165065e0cb88c291eb058c353837106de1dd43c68837105e) (q (ReplayFast.packedGroup 6 0x127c93588cc8297052c4ab41cb8626072a3e8c1490fa120460bd80b3814a02ca3fecd1d1a2e4bac65a47f58406089a3f0c2cf0c6a243237cc44909b6364233ec43923ad19e6101850306be17dc2c486790cfa1be23eec5f71c9d1f460a080288f970b3c4ec47c98cae245a3dfc2c1122d1ede19a807e8f4f1b9c19a85d7103e14fa3d2c5f70fc24c4c25b89170cda199c0e281e527e1143e2ee829287eb12ac1be850f0fba0fd20e2c29329c102ce05980288387070c0e285528f1b03fc3c2c13d242e00423b2c59d0d051d0e18c93bf26ad19862aa86608e6b1f6c3f193bf13111ca618e81748e0716e49604701887649ea1f8c37d07e11bfe22f915a8df741dc69146f9847a4f72330c66124b51b1e17386f5277518ae27786c68aa7154c31546f78bee0d7c10191ff24411b9628991830f991b4e39c94b68d8f13ac5b746818e0218da331c6ad237919863fe86368ca32be49578ae48007000c37b463980061bfa2bcc0030af115de00185768023000c008400d8006003231bc0030f4d18ae00187ca8b6b000c92445af80061eda2c3c0030df1154e00187028a5f000c37d41278652049a05bc35d02d2176419682031cde488473b88ab016e08748db87428a5b147c87b45298bd21b1c2c384248a4f1bd41b345238bee47e467f44d184d2375225fc4f91ab912861ae814305be21740f682c5047a223a1fec7450e8e1da43c1942086e313b421a83cb06df41dc06685eb25710db617291fa837703940dd92d086d710d42f5949885ab1f6c39c915105a90da63e6918310950d861a786a702ca453441982b30f150c4611493c308e50b7639b882505ab22c448442bb87ee06ba100c34f26fe3714a4641d185e24a5a0bfc745106e375c9d7865702620b52093c6f505b9003e36d85388017136c056838320d9001e2278180800718e4001888d0016001c433800f03a2195c0bf812712b60c444af417f90ce2524188894a824f05fc18b820103a2195c005812710ce4f2c16782bb062224fc11d898c8623129445942bb840226644a0823b8db218aa100c00b0006219c100817f064a1a94433816306e20dbc3c787370fb2209482c817311dd07463df8002801f1fbc001400b801e162c005400f82fe219c0b1837106de1a9419281d1001e08ec15d84e90f1e0ba639b87d9104a38a49a585128577000c0cc887a801f219c007817f064a1a94433816306e20dbc3c788610e6e1f64412810d1c52144c82c86b5012610c431685b925bd08ee352817f10ce058c1b8836f12e613a4254908483a3065400141278f321f043cb87390f2a000c0bf886702c60dc41b7812705760ba436c881303a213a46dd878f0942144a0e8c0030db2204c06083610d56001c11d817f130e257c9e8914512822e8408682e50c92362419884e1054216bc25f81d111750ba6003886712ce2634a83889885771e54001817f10ce058c1b8836f0d4a1e3c100c4e909d60802093c7970e721e54001817f10ce058c1b8836f032a0c4400586a50f1e003e27488748017000c0cc88848007000c45340078006066c424400390ce000c3c286a5000e23f2001c00f10ce13bc0bf816306e20dbc00581270d4a0c9425a878d0fea1d343a0882f0fb605d482c86b50a26024c9a581730b72000c218896f12b649ec372897b262641dc496400b80161a94093c127000e26643d2800e824f12a4433400b801e001c43384ef02fe058c1b8836f096a1e343a6882f024e002c316905905763aa42be894c857705fc0b1836f06e2219c277878d105e049c005862d20b212d43a6800f000e266415d914302621fb215dc00702fe058c1b7837110ce13bc3c6882f024e002c3169059113a003a093c17f02c6219c277836f06e212d43a08007021a2184a6c81271289002e0bf886709de0dbc1b88163096a1d34007800700160ba418b831d064a23844b3894502620da44a68ea913320b842248503245a058403ed29f0935002e0bf816306de0dc443384ef0f1a20bc003800b0b72242403e897520fe1124254899880fb05fc0b1836f06e2219c277878d105e16e448487f50fb6001c03e400b82fe219c277836f06e2058c25a874102ea024ca5087f50fb6144c218878d105e115400391bb001624244ba807d90962612005c17f10ce13bc1b7837102c612d43a081750fea1f6c289800707d625d4001894f035221ba001c17f02c60dbc1b8886709de1e3441790590fea1f6c28984b50e8205d41f5915b0f3614bc29680030a4e148c294834100160d92007c00710ce13bc11d817f02c60dc41b789a30d4a0c9443084b50f1a1fd40868741105e1f6c0ba90590d6a144c049934b0c5a05cc2dc843112ee4b7c4c84007801e001c22484dd0dce01f4281821f26860dac35f864306da187c3e882ba86db132c268849886d7140c17882f707ba4cec2bf421f8a06112426e86a90d76463432882f105ee15fc2da83dc80fb1b9c11d800708aa003c3588872800f1b9c43380071e2a1e12003c86709de05fc0b1821f06de0dc425a87410f361d34007847900fa22bc18b834106ca450ca4691450126001c3c8821306da154a003c52d000e0daa1b6c33503f2175c116407d835201f21b5c27707c10bae19a8a3f070a519c2b786bc843f219c277817f06d60bac762836d0a263bf43ed873907fa4a0c0ba8f2d1cd2087c2a98335147e) (ReplayFast.packedGroup 6 0x518c44e920e916752540ba408b81160ca44598353282a1bd404548af936a10d44d948ab915e2732002c00511560c22464c9ab12ba26d2461ca0d13a2033452248c18fb61b4e8a886d2917727542f589de916b0ca4a0a82fd282522ce45a808b033622ca45bc271030122d6120808a916727544ef89e912ba26f2369d2c90da522be4e193d1134908a67288de9045122ae2dc8d7c910b0d1c0c74535896e48ca035c06b00de4b0a03ec4b9096e01f444241db8a6a076a453c20326fa0214021935e8eb31d148a6873922a21f6401a416b82d61d62012c64b004915b6116856d044d228e2f093d08c3f105c26781810be6187a44ec31f063a2b4a449c4ab112521de1e383bb1ec10106192804090e703340c7485f8fb61f3e25585108daf14140a28190808320dc020883a8cfb16940c045878c3618642d2823c89330cf419f89fe83ef081c0c041cf840e4c7a05cca3b086a2912045c50b017206bc0a2808b04d6141417281f70a1602e40e7887283ef080c1ae819120f2048c9bc92b6839f22340d740798892126403c922c832b073c113408b8172142c0458a11136228b421b84eb0a261f6c39c93d1145e53640869151063a21dc51888970d6618ec31684db08e6110472881e6811702e4045818d029e06540e584371316288a0cac3130f2e1ce4a4693d1086e28f443b9151148628f431d934b09b628d20c6c4371369053e21b8a14811702e428587cf01720634045819510ee07dc27585130fb61f8c39c879b27a2072c0a789cc83ef28f425581f6832b0634285858709d6144c3ed87e30f3606bc0e5873927a2053c224933f144e06549df89191451053e0a78a248b0f272c5219401147a112499f8a2303961e643e081950a2613b4522408b82c6270c50a84eb0a261f643ed88330e7252348a2808b0dae287495787a713f9022e086809309d6144c3ed915114364d24a14862d0aaa16e444e808b089241fc095c4731ca208aa045ca1b0d4a00cc275885f041e285c22c862f028a421409583cb07a2022c50e809f0cfa1c642f48586913b14142558a17032a05149168a1d000253a20c6c9ad134a26d427585130fc61e6c0e589af029f19dc0a78969031921de22484dd066a191c3af91d5104e4a6a43ac4490a0619bc3f6881d8dba207430f4859a7a232da424c49d103b12640a4905e902750bc3398848902334c465f93d115a91fde6728d7327a22bfa3e5c6e7147d04be8d4812f02c10f260a2850524260f2424d46d78db2204a01bc053008a00da0c6c18d093d07de0fb93d08cff175ca6e467d89da0d0c36592d1095626dc50b883d148d19e621c85130c531f6c3f1879b0e85141e3a2914d0f2a1d0a228c451149111de4d893d1142111464dd8a1d2802292a207c55500190c3e17891da85470c4c9e882cf279d08be16787f6825719bc15140a9903a02a401440b9817204ac22e887483a745340bcca0120ee28b208ed09d055a4302084c333005202cc08e817a817305e433781930a060ccc28586790dba038c42380fd04aa17bc17e81d3021202e433f8440821305e436e825505fa03f42f7884703260ccc33c80e30cde140c0e9849f093a0424037844f002621642d386a11d620e1c46041d3866605240a080b320be498ca138091047a06043e881d3045d092e3e589d6831f13bca2440b98cde221422080b91d621b742074109832619bc28186ab0666059c442849d265620442278451016605ec08e802903be02440c780e30dae0c3c125847702110a8e151849e8807081c11642a38a0e4a34201428d89de2d8a0bcc58302f108e61e5862882f308e41468179147610e443b8a1d1496292425581932976237a0bcc28d047205e40c98877068613b41518a471472273c50d8313095619f411a87d90ab6213c1668a2710cf4f6c50542a393162274151886711560c64276855b0fbf10e4289455b86861f6491b87e285470c641a184ed1b8608d41518a250d1a283a0bcc4ed051a08e42858a31142228ac18f84390a261f6c8a8888f0d661124316907b051a13b411c8a2b0872144c3ed9151111e112426f8a3114220c7c359862d08e21ad42dc8333267e05e48b887de851b0a344f442a3a75a1f62146c167047204b4151850b0882156c14683010e29156e5238a3906fa12ac451428d847204b42ad819305ca0a341b68867114e22ae2558a24914f0c642769239269218b472182fb095610e451e851312ba1f649bb8a0690cf12ac51b436d89562732146c319023e0db4172834326e20ccc6e181f325a203943ed86570bc616e48a8828d269218b4721869f060608b42d280a503021f44433455b832608e40968a2f138e28ac1a784ab0872156c6d481310cae047c172849f110a05840378810914710e4872489d939a27143f089c290ab28e44258a428fbf28ac5168855140210d43ef4899946e10d451e488f945e28c49758a10910f13ac522487590ea392a408c333023e09ac4084885897248a243dc5b7030121de725812b10eb4b5c8e64239847221ca207d32b0d3a418c2ec840e903b2074014487393d227544ed89df0bd610dca4c486f8c92209a433d32b0b6d0a8e1998dc905450a2e91f801a80d301a41454861868621561a694d083230d740c84851895614521d3c3a711a5212622484930cd20e04a7b481d83be462a40bd14d10664ebc6eb81310cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c1898d111ae2359413082cf022a0df414487770efa1dfc3d6879307e211a404984b3278d10ae0b1819913162e145bc8b7116fe1a9c08a837d079609ce2228bb104e50dbe3f4836f0856262c10f8c991aae118e2f583cb15bd087e3b893d1043e31ba215c6a702c610ac9e887370e7645343de8463079641dc5d88c9e88c735741be8445094e118a215cc991aae268c6b4436f994a35c44518d64852b1b9c28781a115422bf4573843307960a5457384f706dd087e2f08d008423087c32186e70f4a08442678163085630a460e8c5f10fe1e743538c5918a613cc2228c4b07964aaa215c7110dce10ac17286491b12131c2e782fb060609b40f2821d2702093a3afc2fb060609b417c4711899e38b439b914d17722f1c43f941a899f06843d286e7099e2bf455986a71b1222f443f879d20ea2bd457784f3088a0df4573807507960e449538ea70e2108465ca821103322c42108c21f0c861dec35382750f7250e404e94c70e6e45343d293f502ca0c4c5e3826104223aa446e810d17e61d7c5f647b9834229da3bdc7a517f506fe20b8917262612dc0df4643843e068437389570a6229dc3218cd7183a0274a46873d0f5a0fc4668464383421b9c4ab8a77033250d42a8864318be314c35393d10e6e312c1e58bb113163162321c1a114ee15440cc8bfb12a22c422bfc7ff06c9087e10f8ba8899f0684561421f843e096462f84cf0ef514c6373897a899f2574625442b83322d1a160c6e712ad05de1e586a702c604542228bb10eea1cdc3dc88370f6205dc366842b085e0fa423f8464852b066452f421f9752225412c8c2903422a3410f8199164d087e10f823b1839087e14a8c59043e314c9e88737229a4f9a10fc4170db6087a14ac2b92772195c2988c52843f087c14a857f099e190ca3841c7882e1b6c46281c70b9e0b040f2478983322ce23bdc19904b22c9a142c8a31a8500463c4801084230274a63873b0ef61c34167826104220a125e6c08100512f162978e229783046409180288e5704c49b1421f8892087a160c2c120e1045e3958116836f06d40db878a890f121c21747678ece00425dfcbb110490f8e9a583e325c52ec62789316975f1e1c16943f1879610cc1f84ba38bee245c3368f0890c713c41e5843310c52e8636e93008f6703343d9494d89f60594353894d1be52dd626a847092ef25dc7544aff8b4e174c30e4609864a182256fc4330ba12a4e427873680eb01d490f49519c5a1cdc1a189511be12a1606691f493470f2c21987b4933f10cc72c493f927e1d124cec3152981154636d855093374e9c47088369333147c8614995a1ce447c1de8f7680eb01d44c8474fa94a20d43a749918b2e263691782509313129c248457781fe15da4c3c6df26351a4e3378692930b0d0c41e93070e861d14a5a489b8262226a3c8c5a703011c3e29985f30ab91b3e54c8259150916be353834d29aa1e4432c865d0b5d134616c84d08a1f105c29c853f0bba143c25b86ce86cf1c3c5c440e7a416039c1b3837491ef23dc565497f86524d522a8c4170bee4c4c3df84b70b9e154430a497b866219246c482d904d24e424abc95727d525de3a5883b274124fe39c9151127d1bde62d825919411b3e31e86cf0be606020cfc19f0ded25d636e85f723f24a922a5c9b71c5a27da0cfc6ab06be46dc101832d07da4b4c069819f01421d5c2a54873886a21ca4b9cbad04b22e624b7cc2d04b231ca475cb2b04b22cf2421c32d040623ac421496b8c5a4d224b4d3451415259e18182f5053d16be3b385ae92cb1b9c3ce496193e238b44d8495f8fb21f6c41991511ba627bc3e68a2692b710d454d49578032173c2e3821a85871a8416282c30b4a01da4aac4e909d63582186c2dd063248e41b082151211011e180830d008d0a36275828c929f1bac45e421f89ba4d0c10f494d88861e3a4a5c315062627b2465d4b31461198e52188cb136915b63728b52815f0d5c0b38333040602bc8b8856d0cc608f410e92949293034c06a8028928b2a043e68ac4808f0b6402345538aa62b52174c32505d1237e25588de928313ac627493f864a53ac714810d01260a7ca04822c926f1cdc9e849358bd610dc3d0493389d6461c425492d89d613b45ba46efa45e520a2ccc5d31de50d9e2cc807685c71bbc19586491b124bf41b382e305f64e42494ce9b1355248e275884a8cf71a946cc461f89d219ea14ac6db0c3d01a614a80688a1f1b64287487f8dce21fa2b9c6dd0ae514c636c853080e31ba403847a7a5fa1e9a3d2c6d90f49247e04589e2908f1b7442348918cd6224244ac6db112912f61ab84bc8c770c9431d48d1862e234238ec3410e39076627681d880b70c9402d4047865a011a361c3350bae1b0a48ec33f06860d0459e490d811627ca481c3190469240618c831715bd23f618b823483770c640dd48f9887210dc68a48f79c5a30c22a9ce2d1875026e82c86211c52242404d80970b7616fc2a948f596aa347c4ae8d148fab1b9c3ea472b8e560042477c4eb09de2d5a439c34b10e5239655187cd14f9238616686d28f5f2a540e58a92884b20cc3d7834d0bd61b34212865725d1234ea5f8ad290db21b4a6e405580aa4aba467c0550d95232e1bc89f487b728d42e189f4841b28ac21a8a2c83bb4dc43268180809b0f6c106404983ba013402483d2913b) (ReplayFast.packedGroup 6 0x3940f992d10fb6156c02e85c122a20034317934885570c1c1008911165e2c5c59e891d26da0aac8be8b34855713b418c8307115a0aac59b84a501ca07cc48185c10b7a196432e865f0b6a2eba155c4ed06321a940d0871514a22cb40b1804100b60b74a4e89190556266a488c573122225a417289890dba23844fe89a3174927f636e82690ce20d6c16149a386822e9c252950728b61f6c09d873922a23004a1488b103422a524cdc78b042a084c9444989922225a436e88e113c626242528a0693130d04a2d813102760dd44ff496992d215cc63c49698dba238463d95070fb2453475480e718c92446597936d122215cc59a4911962e1b744708b372a0e1f6c39c9151285206844588a508403080497e8baa8c730d0427787d90fb6453439c9143031218e48a24201a2fa0802470c2e5108e301c07e85ef03b9080618388e1122208045d54639a91a044c08886388403192419884ef271a21fc3738531047636242dc94b1040225044b493670f723004a358c6692d3304464e8c8d129f02741fac43907e925065529367152908066438ca3153e302c636809d0401244659d8a510c920cc458b938d10fe14c411d8b31166e2cf471687390f7123860d083070a1625a40d748dd864613bc0b286a50a221f6c39c91511baa05d435a825f04d2085c4ff83470ed12316196834109de144447e88e10fb515de02e857722b521de277914d10664eb48a18189260e4dfc1b98133083621da45ec033022d228e210802285130c84a63809522b600cc14448878a062e8243bc0330c7121be09d841890c310845d844e189c2253a413d4c920b229fa403d0f7226e0e9488847ff87224402381c7db2a0d1986714890901261c0a183c199060d179e21b8aca860f066c18389da823b047481b45af89da14443ed915125a21a9c0b1832501ca1acc2a2866082030d3435381fb0642058c6dd92d129aa03943ec87db0fc6179c32f85c10f161ce42a285af0202456a183c199060d1f1e2548ab08f7b02c42ec948501d51ee641b87db1ba6541c63547b784b22a1a3d9c25918991e7621b8d608f2713b42758aea8b1b2b942528ae2860b02c418c84ed065a4aec2cc8303040e0c142f185fd109a4e9c2ca858d106e0b348a8936526911686058831709da0cb495d85990606081c18285e313362132182c0b1087a176420580eb060a201c2d2868b0d2216840c047898e72454445894288f0b096460c477d89da221a39dc25913ed1c9e27689408ddb197c6e987c71b410c1e18386ed0e764bf44fe46ed860e1bb44fe853104761b9c43f849913fe28343ce89e30cbe281c2528da88ddb0c1c376853104761b4443f89e3067e0d8c12c947328ee27bc21c865f1b490c1e39d89fd28820d641728193065a247c50589ab13fe0c1c3be8a0c86b30cb4172816906b209a4393923f249a086a3bfc32d0da61f6c557477d9ba61b4c41b477b8fb20e44a2b473b8e76275a3bbc66b27c11cee183873b13d11dc646095068e770cfc28588bb23621e82388c2e50c9e116c933869d0d4609b42d28682860f0b9418386dd24011bb612c89ec8da31b9c27088bc844310f405885d9044203aa360c165068e1a9475487450e721da41098e2883170d2c0c546bb8dba17dc30d46538616093a309c6a505ba1d549f9937e88df136c23741d7887a075a2edc5e50bd216d2238c13f27f5087e1ab929682a3118c10f4017802e004c0a8446388c621dc4ca4463876a0f041e18f64850b3ddca3483af1ed1087ea668f7484230f7436884c1096e1a24238417781563ba2070c5950301014610885d701c203ac21e921d00a2194c94140518422038407585d7087a4874028923d104d03860d4821125fa084410f87a702ee21840708c7d1a3634941e585eb086606643d985da81c308443d3861304221e9c10f84fb01c105de10887a70cfe068410f81991316176ca05834f050a31f465d8ad11a3634b46928d33019a05da142c211043e262ca0587a70332176c070c0e1198e318c2318cd081c308443d3867f0342038456e8c89050a352a309c1990bb72d745b380e1168d087e10886b1043e176c8c7850e8bb7087c0d48d3a843f06643098211066a06842ed886f0162177c4138a3f23aa45c431686d91ae22e1457e821f19c5176e1b182110dce4bf43d3850f0bb5190e001924e8c2708443e5836304224bf43d388950bb7338c0708d528a73096459c44cf8276197c4c441bf837e16741284425884a34ea108c211172905de2f581768423084425981a908562f3a108c1a9179e06a41088bda898f138437385d50d7618f436082f10bb6105c149938703010d56041882084df175436d841706aa231417885f30da2163c309411b84de046c96744bf95ba10cc57344b38dce13842ea843d0bb61bb435d44698dce0d5ca6e807f0b8e173c48882f504364f7c17c41c78db6105c38781c6885709645d44295815a0a52212c95d1a490fc6109836086df0a4c34d4295881610341c183d900510a26088878484e713d425f4049866e139497f804881c3084419a85d70dce1edc28785390a7e12e425b862d052a0dbc21580e1051209cc0cc8b7884e703840b181150f1211a427b83cb04e606645a88b89086610943bb42738d4e0c4c139826117121ddc3be878b0f5a07e48a483f084e70f2c686837d04e511a60cc8b708513)) (q (ReplayFast.packedGroup 6 0x144486781df019a230c3ec87db09a24eb45114711895635ca37fc8c91375097e01a8173060e097a02ac4ab00a91386930818084bf06a412f436d81062f3212fc9c903461be4270808b04820b84193892d139e26fc35281fb064627441a6836d0fb21bfc419825f255e1e2c0b18a5a86db0db428846ff8fb21f6c4198dd514c64abc52d46f78c32186c121c5a503c500d60b98307048600d458786d390e62f8a267c259164900d601a8bd9048700d40b983070da6133c2d0887f0dee13bc439824317d229c45f3884f05d1090e43985a110fe06841218a4313ea533c52246f78b422c2c1b58b148da7133c36988731791114e2298d268da71684992887f16be2d844e381a10e0e295c22bcb5916ae058c21a83cb255e015441b91510dfa115c82c44cf899e1b4c43f85a10e0e1bdc5eb86fb0dfe25745ea46ff89de35546a3817720ed1bee56b895d15c11bde0d0824328a91b4e2d08b6b10fe2da426782e50da629645b18259255e2c7c92a88368da706844e444cf8b4223d2229cacb06f230c2182c08b136228c41bc89f085570c94277919328b614448c385768487068448f41cf865a0c643ed87e308a61b4a096c8fd059a0aaa030c259163d00d60b984cf006a278c12181cf069604b437b86fb1ac24c4403083051bfd1bee1a5895d019a1e740c746f78486278c2b9812d839e06845f5812c8b9b096462441cf8da2357c368843d12ba35e436e86f70bb202c43b88599039e49ec2e642439a46090c4ae85731a6d090e1f08acf0da234d42778d2b0df605de1928758825b0d2c27791931206096406682cd18920aac5724035825a090c36884cf02e605dc37c87110b42518c38a80350f66377c54986b304b2311c37f8a868f670964627403589de257483b8745229a096439c91510fb22a4401a8c568e2b1ecc4ae825918c1133612c89f483bf290c4ae8a4a82ef090c267817304d6168499488ad01860cb448f85d9257602c40bb81df087a1332096c12d0342514a159c2b31ab104b60968710856725746b9424382e6133c3de86d10df2168445184ab0b420d2c27781652326144438a80cd0fb21f6c6948acb1a4e33a48a688330d4e213419282b304861da23dec1730b4204b445181a109561ef2456c259265203341a58927189d228e690895d1a6122261a584ef23261444a2d80cd0fb62b2c69389530e7252542bb4711923e10f438847bd8696464c0668a2c8ee30bf417892bb123d133e1838b0f0df2133a3a9c4ab16451c463de891e899f0c1c0b987110da21d4c267843d0b421ef449682590ee2293c594804116451d4e0d087528f73169c34c477f887a1ef23b8c25911d64abc5904753899e1c463888b588e57520420547118da22d7c4778b57138e068452b8041255e2d842d0c6dd11c1149e12c8b20899f022ca2643e18342278a19dc3e10f150806412882f229a1c340c3872b26e9045e4bc811682e72e6c02dc2e5060e016c19385a102e61bd40d492fd024e149c045891f03460bec17e833b17061c4410084cf0ea6250452847538da61ee2267cb3d18e62a94754813b127d080659d8ca718e252a464d865f111105fe268817e82e706a40b9917d140d05ce0d489eb02e6080426781a9064e0b9425588dc899f068c0d489aa840306a44e041738ee206a450581730352241427085b9040213bc4f5894f140505ce0d18aa30dea1d4c43f897b154a05cc54f8a95069e133a3b8cb3b162e2cf43a98905285a13842768a510b722cd44a78b308b4320fc02d4201941650b45034173954650b454e405b85ca0c1c1008173065a1dc4456891d1232016c45181a111b616843bf826908b6327454e8c97118a1b4c41b87451bae120c8a1477f85ca2a543bf8c6c8b4313bc38a896918e631ac2d08d950892230463348db860e08040b98771115a247448c88a305ca25a4277832d0da620dc3a28797228624ec46d49698342299a451c05b065a228c4ff826908b6281a451c91f26ce283202dc6a51146068402d8969118a12945ce8715174d25a62778165154a2a5438a8a9f094a111499492d1210a108454d405b9146068453384ef065a0b94020805b11b61b4c3a2914312770ac43648bac91470b9448f88a3094a541c13488c50fb645449a4862d1c8626aa48cc307160522b61968b2f264a32044568c791b2a193c93394b1025a1be42248a9718ea23066f982e8915b320450081a1152e0104983832d05ca1b4c3a287db04ba144c20d8c768ee30c1c100817305ca2c0c3b888ad034215cc36e88e113fa2e944608a9518da244625288c491830d045d384a528c122b6172857313fa281c451c91f06821294a2d813b13fd1dc619682e51402068454b85730dba238463c877118f50aae19688c10a2105ce8be82ab04020c1c4888b9f09de0b94a2981731146302464e8c9726ce31ac13481a1153a0b748a68833252e450c6eb82f1090613448f748a386820c6427781650d4a22b46058c11094a1114994945b01ca07cc968908500ba16a432e808d114522b62de8ca3001b12ac00645bd86820c6427781650d4a1294a83890328b61f643ed813b026a4544169934928521e1c3178215127505ce0d0871502e6302464e8a9d061a31aa0b9c31909de16f46088c0114fa156c91c805b23da4d249d6873702e516f64b98a67061a2e72006c341063213bc288932928b6) (ReplayFast.packedGroup 6 0x13bc16981a9187630cc02081771bae23349d7865702620b949158c231d524b1c61a42d387ee27c2154c35f05ca1b7448b8fb7240219b418582d284cf0c9439c9151269e456a10fc4ab13ed06361a083250d4a13bc0b285112652516c3ed873922a215148ad81750aee1acc35a86390226021c2aa845900061bf43fc83d1079617120c2c105151e27e462a81a9187252540c28c6109560d042778511046a1f642ad82cd27b630aa0c2c10513f206a461c8341151e525462a84ab09de1444a2d87d90fb604c48a6873906ea456c615810d1d52077462d4105806e04145268105031a00dc0c2821f05aa24b4288421f830a04140c6803705ca1f7431585110fb61ce48a8949f02e20434316896705a506160828037162504160c6827502ca13bc28887d90fb645348a8818514f21a9419194c90d6a1f342aa821f03520fc41a08903228608543c58623020a0aa41338bae87e316e427785110fb220cc8a68ac9087a0aec56a834f1b524ebc1ea88cd0cae0e5e098833ba58e2b3a15dc5f70dba186210fc18d09de14443ed9151030a29e419186b529921a943ec914d02ca09d44db83f70c5e087c4d84185831a13bc28887db22a21ce419082bb03090bb627785110fb61f640b2945b232615143c5805d0ecd0b4e1af86dd25f22e8a15dc8b10d6906160c684ef0a221f6c39c949f021a531c04a809906421f648a6816504ea0aec172818506824ca447e91430186017407f82ed06760b4c3c3852f13421a9c2a2433b8ab62ff2176c6dd07da245c18182f504164e64149418585ca06a427785110fb61ce4a6383210fb234bc0c28d3d27b60fc467741858fba061215dc0370a160aea0c2c1a909de14443ec87c3229a05946938d35088a3aa467783750262123ca2d818505da107c84241dd85ca4dc43378e4f0bf617e41cb81dd27561a7a10fc3412652240c8a185bd042a017419d418d806e063410f84ab14b9087e0c68037043e12ac5bd421f831a00dc1bc84ab139a2d940d4843d16b2087c3f28b7d06860b7441982e50d96178c2548b7726e21bdc20294e9086e2db2202c60b0d220f2210fc43d06be17dc36e8834831b063410f84ab15e1087e1fb821f031a13bc19184ab15e62b342548aed02962afc2ad8513086e2b8a1e4c5a70b4a1bfc10e84e0843f0634277835f05ca1b743ee92f90b1a245c9008fb70cda0a4c185931f29a6212c1b487d9229a1e720c6c4ef0642087c1fb818d095634bc6b98d6b029634242ad8513086e35621a4ce2d17b906361fb82e509de0594255818d06920d0416e914d1066450c0c483c9061a4f6c6eb88cd090634141ffd22f03b10f2616e86a5064209d44c7857709521ce43a08d6d0f2e20c40a583651212342c10a938486930de41fb827505ca0c8469889591a2e10f42548d2b029633ac1a487450e724544a63949f20b22424049810d0c5a16e4395434983be195c1a784ef275e0974098805d0266127c2bc8297a45e23320efd2151c8e077c6eb418d945e292416e830d031a2892118cdd7275e233432b86ee843f087c3ee8d6a843f0d7c1bc84ab05ca1b743ee92f91f6e245c900866d05260c2c98f8d4919ea202c16e42098aaa0f520c6c269043d052e33b814a82e34164a648a4e824704ec38e4119a4d6193492340dba48e094201bc1991b6200da021c5110a2a13ac21c8a34806f064c01b826905ae050c902804302b6036c20282a081b700dc134804305ae050c902934d072a278c97889390d0a1a1c04280450952201a021c037127209a416b8143240a4bc41ae8169269a21741ca8161021a04640918bc103220d2410484c3098a01a40488043017e036c35185a70979036e05f80930ee2278c34584bd052215d41ff84a902e20634a344043852e08c201bc3c9006e1dc44f1866328b2144a01bc2e506ba142c0a2907911ba1b5c06d8123256e0114021844112fa1024a2c912921da00dc1dd91ad22551026342849f234e419a1e4d17d0792278c20484a513c110261e487710a22198c4f143c985ca0d740a290790dae048c0b083c90f3e011425c84c925821024307846d0c1a1a8236bc26b0dad238668f8dd319cd152e2a58a3691bb0b94282814504d6064409193d70541236e2a98d1e8cc71f6441986629037541c222881a9187258451548c1928a2aea12bd2d11b52464c12b945a897b087413482d9097a088c0f18637861649821eac1650a221f648a687db069e4b446d4825d275e15142d485810cb2122431b9085084202341ea48359f6e1bda3f8cd130fba343a0bfc32702fd1ef65799367157d05c699981708147082406983d9014602423cecaf71d522b12315c4e90c55100693584008c9b167424f43fb897a193432083fb0616078c10e92608e9f4f143ed4547a94a1d3c41a87f10a8d1dc62768954875b0eb488447599efa3d442458f6a8eaf12e496e4715a4820fea37fc30305ea1a0ea3c8fe88cc727646e989e88a6f142c8d8453384060cb43ab425f8a6e14cc34141dfa71215da01ac1df006a06a44f141df806a077c0d4830702e6097c43f81a3011621cc33142e1a66638b212fc1a910fe022c0d189a5137e0de44e741df806a06a40b9825f006a0c1c41f81df1476257451a41df811645f4a7181a305c20d2c19386f50dfe077c38a895d095628f238ac4ef1186062452581771491077e1a584ef2326))) (q (q (ReplayFast.packedGroup 6 0x2992020c13b0dd900de0208275006e00d4183805b013204040da817f0296040413a803700b60264020803509d20c1c28887db0e72454412c8b5f06461ad40d088b114ad06fe3ed873904b24c9a0dad17d094a09645ac417f84ea00dc01a84a904ea052c0d081010132010401b803509d20c1c02d85110fb61ce412c921b0da22d520a5c10100820fc2080c1a922fa09d401b80350202129402083071399040613a8037006a13a428887db22a20b8c04c804105ca0c1c37a89cf016b5324316863e8133010413a8037060e02640d49445163902660208275006e0c1c4df4041820202d413a8099006e00d402d804122fa068425283ee8083040405a82750132047c1978041006e016c1a5803509d2516c288813b0fb6454412c81a11462287c2d894c882030264080814b034209d401b8035094a15cc4fb414b8202026413a803700b60d2c01a945b02620dd40d0814a820302640d08275006e00d408084a5013227dc6f089fb26ce27ba080c275013200dc02d803509d214443ec81a1109e27ea05ac1a30133040405a8099036a09d401b805b069600d48c9945b019a04c409d837504b233a205ac83f013306d40208275006e016c01a817f016a0a9c04c810184ea00dc2548034813313a428887db22a2096404c8ad315aa234c3528323019303942e083d4813313a428882590fb6454439c87d90696516c09a9193019203140fd94951166102404c81011a7a1a9482c862f05d904061a5945b026a464c06286a707ca535205ac17f036a010413a8037006a016c8be8101094a02d2080c34b28b604ec12c8cf115720404677417f808209d401b8035064e06fc134845b03a212940d489b7064e09a422d8a4702fe29220e8c35104d20c9c13a82e5006a13a428887d90fb64a5c0d489bb09a2292a0dfc275006e00d40df84a522fa06a45249367144906fe0da804104ea00dc02d834b006a516c09d81a9144e26bc0808a28836b00dc17281bf13fa09d401b8035095206fc0da804104ea00dc02d82e5006a13a428888ad0fb61f641348c39150630ec0e884d0836b09a4020827505ca00dc01a8479064e116c11d8dbb2a0e06d462a817f151108ee1a8832704d21f643ed929718c2134454841bf84ea00dc02d803509520f420a5c34b0551010613a8037006a0c1c02d850b0296047c0d181a127360a040208405094a02d4144414b85c609d401b805b06960b9401a84790882259411d814b0da214c432b846d0f7a129424881bf02762ae2236c47908da541c05a446d84b2087a05ac259016a33aa220c275006e00d42548440851311e414481b4888309d401b805b06960b9401a945b027608ec0a585310cae53546164409a92a0524a4f94c712c622f2202c34b28b604ec50f825913dd0fc613a8037060e4db21f7c259145d0f9632c82ec87a30d2ca2d813b2326033461243498696464ca2d80cd0276288a01bd17d006d010613f8040866310dc28942d58fb61ce41a4421f8fb21f6c41987391c5a238468c41dd904a20bc8a6870d030e05268a686a502ca06240db8576808350b40d740378082068401b40a796a62e1c6e98b80806f00dc4de80410342029a094c6dd2625029e02082e5023e0cbc05386dd0bee245c989866d096e05ec43e8882814f052402082d5268a0b9405389e3023e0cbc0ee821f02524e8c17d8303066213bc28887d9281a28a20a4c04103460b5417280a713c6047c19781490dba4c4c25b817b11060c0c50f85f70dba0b9409d8419041a480498f81c4843f087c198c4a51449087e27785111442257c51441dd86824d9c09d945b094a29220a4ca1f016b0d1c9b3813b10e234c2053c04105aa02d405389d8816b0b54172826b023e0cbc09484e3274605ec17d8303016a0524a27935b02c1029e053821f0082047c0ee887f062a13bc198855b0a2622944ce89dc8663292c51d80b90dc9087e05380410346087c2558a2e843f047c0ee937103460b5443f82e509de14443ec87db22a228c450f8a33119653241a393ad1b5228ac31690cf0cae101434f40a78082029c4f182d506620d0410f82a8866301040d189f0814f010408f826b05ca0b540ee832f014e2e641e4833112190f2640b87d8866313bc42589f485ab047c197816704d20d5c38a8704814f04a427193a302f60bec18180a7016a1f449be81608553516c09d89ee851312949b38c26836b315c2528c5c8083010419881b4837f13bc28881f30fb22be44058ac6836b0b94324887f0a621b9c11d814b0d7a097c2e386a30b564e420c2c6a706820c8427781650a224ca4968945b0fb21f6c2ad805d0e72151414488610c7105c62fb86db037e53820a5c3310dce192435f84b90d7a1a6c83783ee820b13bc2ad8513068221dc0da8360808300dc082814b16522c8c52789bf03522c740c28b2b09da0d0c02086cb25da16043a984ed149e010436583250a2203943ed85a90e7245448ad817502e21164317933707ca16ba0c2c03716462c8436e87dd122e2c9432b87532a0e11143bd414b820a0aa40a589a915122a440d48a8328c60b940c282d38956370a0c2c7d90ab64f6c540414b855206142778105046609d419282d3031a0b5448d8c5703be195c17284a918a2052c9b88c270ab648e428986b30d6a10e431685b9187e0f2434f42d584ea08cc082818505520b4c255818c85a7) (ReplayFast.packedGroup 6 0x306c0da8c210956074618b834109de00dc47e8511059a1f642ad93db182506d601b81b5182e07440b98873183107462558404836b13bc01b843d183212440b9907702ee131c60f416d83f205b41a883d509a606d412c8317068213bc5eb8e2d0e6e1ce48a688330fb6450c0c486c909c6144a0dac1d1067a096464281b506f2225464d41d182ca0d040e884ef17e24be42828cf506d233f2282c17125f234220e8c2a7059e0cbc0e88df102e23532269c25909a60d441ea8ba504660c5c1a084ef09662fbc41e82dd0c521b248a6851322860624271c48304c5138618b81cb020a1e52269c35109a6096464e8c8f09de131c64d83318c520cc2269c43d17e212461f6820b081317dc35d86dd057615840e2432f862e098419743d5862e0d042778165006e23f4a2d8511059a04c43ec87db0e72456c0ba810d04ee09f410981610f16472472a435189de0d4214ec29d17be248c5f442a9830a0a760b892f90fe106162598bfc82db07e41a084ef006e0a740c2893d02da330ca46837904b21cdc39c8cd902e61f6c0b8851319b621dc4a88cac853b07e401b8185053a336c1ec84b319b20c3416e894719590a7621e8317068213bc01b825902e605c466c81dd0d6a16e415d4185806e12ac18b84ef0a2209640c287db02e61ce48a888b10d6a2ef40b88bba83f329941ea82a903f22b64132892315c5099613287d882470b3c0914265a29a0a720fcc25903f245343ec83d504c907e61ea81f907e31f64132ca6f124629c20fcca67228613bc1a0818905520c541ea8165053a1444289950704c60fc41f6817103f20994491840904c21e2c3528ae888131f7429142658fba534a131c83300ba059435386cb0d92106c2c084090f16098c1b082650cc910260fe81ff00450fc6570892315d50e3618a838c853b0c5401b87db0fc645443cd935703960b34204829c87b309640b943d594ca0f54539426382ca1a9c1b0878b04c604f21eac4ef0f9e0aa418a87d90fc60f643cd838da6ae072c166829c855300dc53440098e421cb400441d58286075418282a902860e345918b6507aa38b21c6c38d02864f441eac7390fb62c244918b0a871b050c01b84ab16890aa615483f107aa36ec28884eb16da50041c6852716650fc624883f0898b248c52d438d825205c42818b8083ab07540a184ab161907560a184c5071a07541ea851109d62db4a0084c716e513160a182a889234f4439c87db298a1442237c441186611b69e88c14888338b4a4f8d17022a32d2204c4090882096483b8a8688831ebc54c889511c910260b892f91181101601b823302e2063460f43f18fca2d9428887e30e8238b4591417187da0bd40b843db952e41dc56543d98fb61f8c8a8879b039609641eb92eb157e4be454e43d7898e1b7455192f71589075621e8037149e296c27585110fb61f8c8a8879b03aa072c12c85d5082e1b6c4638a5514a218742b187be871b050c182838d1b860f563ed873927a22c321c6cb7d28022e1c25988ea860b050c52642a9806e2c1214eca7b01320a74535428985be50f41ab84710051050e0cd819928a636c40a1414589b6134c1ec846e8287066c14482a9028606644f1819307aa00dc44e8505028a48b432b838d060a22941068343293a20dc41991510d6a0f6c21a89f3142626cc0b193bf27f2184a182c2890552050c0cc89e303260f542828145245a195c1c69451060a28aa1eac2a90286066443689e2871b06644fd819313760a2405c877d07a90a2615481990286278c0a2816909b6112428288130b920f5c3eb41438326050c144838d03320fbe4f9843513e90e361f7838d051206640a182a907e20de471687371066374c21a88a50582288a1f8c19913b90fbe1448199028602e21c6c199028622bc144c19b07de0a240cc89fb09d20664154803713da0c744f894510a26195c3ed87e300320e321f7c289033226a21eac8b914750a260cd84e90512058c0a18199006e0f5428987db0fc61ce43cd88c31c5a527ca6383d114750f565098a11013a4cc4a4641438332050c4d489fb07aa06641f2c43713e90f560cc82a907aa066c4f843d5806e27b418e84e90a261f6c3f194e7071b1e6c4fc93bf1721050e0a181990a6d0646518823b144d050e1c6819b033213a415480370a261f643ed87e310661ce43cd8dd313ae0a240b1949f298e0f4450f81430236454439c84db29ce28c430484c10cc228b41c192af032228021e8c31b0d4e0d0c4148b90871b06644f44375985e507463a432f859e184a154c1930551065e01b8c2119aa332c0cb8ce4855306641548375071a0aa4197432784b2281a154c2a9111a0c9a154c199006e278ca8387db0e720aa40cd8476855306644f195070fb61ce41c6830727a20aa21c6cdb1064d0dd60cd8a2e867b096464e432f83321cec5034327864e06644f0432783320a24193832f09da0cf41a8d3d10e72217a19ec19b006e2842197c19b14650c9e144819913d213b41a1832727a20454a0087370e720dcc41987db059a527442685130cae178c218860113cd0c9e01b89d685c70cfc1a18aa4855326a412c89aa851306644d3428195aa374c55c41b5981231ac0da8c848477374c39f81ca83a3315c6858d4f036b0cf41678df082ff1dc454f8ae515b60e34328414b959e2a7c12c8a8a8203256c54c409984b2)) (q (ReplayFast.packedGroup 6 0x4544a6388970126079a000c16d0296065c00082650202071c033858b07a9071e0e3830d07b630f2186c259038f0d040b28173180a162c2be8c8b065e319a080c2650002065c0a5816d0d9e13bc08088730f6d040601b810114fa144c37287e315461e6c0e387ae84cb00040cb814b02da050c132830d080b050c01b83ed04b22c6459089230fc61e6c0e5857d16350fb658b81f916650c360a1814b032e0182132ca4f14b229440df84c4842b512c11f949883a341dc45f8c8c80cf00dc0b988730f0901860308b308003065c0a58143000208540a183ed09de019c0e8826504b221cc33c8c4c84cb14140dd41d1806e05cc12c84050a45019e033826503a209642824067828600dc033830d182d0fb619d83d1163e0e3658b8b2b06d62c8210ac793042a0b2c27184390a26512ca4c87db047e45444724001832e00040b642cb8df62a6200cc17312ba2ab2000c14300321b9c436865712ae18ac91882cb071a0fb428984310dce0064000861a87db1f643f188330f3652740e5896e871b00dc0b9849100cd0b2e47582cb0719065e0b6819706630fb410582d58bee04a436e84c1096e07142d393430c2908565278a5914b60da453041df9682248c5a14197829605b422a844b09de0854131819703be09943ef8629172d09962778c3d0662310a0efc4ef04ca141c27782330952074427081df0a2610dc679898b1a81077e31482d483a313bc6a383311aa9065e18b834109de059401b8197182e308460c890b183e10e435381d10796248c0ef82e903ba512ca4c84a90f1e156c8a688270d6a032c312840f2285065e2778037032e141c186ccc919960c342548ca9131633120cbc317068213bc01b8511032e23f43ec87db0ab60b3439c93db1c5a32a2283ce2d08724cc2132c317068213bc0b2851111fa1f6c39c9145291a38b413b8213295e2f7a10ac16d0296112c277803704c62274283821504ca299210ac4ef042a1442283c03714fe2aac55683691569112e0a18037060a098c22583d1163e2cac5908b290e6a248a1e8c92d07a211a621c844087a3144c3ed87e30f360f42225cb1916820de45a44441886e2d8a1e8c739291a45140b18e2d07a22daa17ccb191c5a2d02131c4dd00321b9ca6e864708d221b412f807f05e20bd417c844b2539052e0b68037087a052c137889d04c61102269c03707b229fa220c4cf087a09bc22084d307ab21d42be83d50952141c1ed85cc87ab0d0427783d511fa144416786291855134e0a1817300ce00dc43a849187b612a4667406782e600dc994825900cd110601b88750afa1b74220849109522a7c1ed8ae489230d042778511046a1f64167914d157a41dc54a444182e61f1c55680cd1fb9098e21e8491029705b4131844109a6052a291c2591841134e26d94e709a614144ae8a93115a12a412c8c49189a377c46b450582e61384282851582e613bc283898b18d20cc4638450782e613bc6488331194114160b984a9155e0f543148c0e89a706ec1ed87b2837713bc0b98ca7066232520a5c44104c605b421e94e709c600dc44e8143123a06ec0a5898b079225743db43c989de2a542698a9a837712a449384a908f22a6c55183c929be06ea271caa507b62baa267c14328891106131814328c90e362678b36867700dc1ec8b1884c705b419d838d09de10f4051810b0e721f6c2898737229a450c3cb803729ce2abc21b8317068245340c482330882072c5f1898b184a098c681444199a6333c60c8cd5061a262c655438d82da00dc19d843d29ce22742208215895229d44c5834109de059401b84e3071a144c21b8a8715d62ba455e86a70396098416787970ed20854729438d8fb21f8c3cd838c89c713bc55b8aad154e134e21b846d8ab6144a220c44109de00dc28887d90fc61e6c236898b14d20e360e5838d150111b6545838d1561110623c807509de00dc28887d90fc61e6c1e48a87071a2ab21e4c4370ffd0cee051843d028600dc496830502161ce43cb87db0a262abc21b8b4316de072c4c58b4e82174514a46810d012603ec040808302aa00a408d844d02160bec181939c818b13bc28887db0e7200dc4878c1518061ca4a6c834b0066464ca2d80c50c85051e16f814702c107e64998e2c83cf079c8e480fa82db05b419e81f906760f2463c8d2107b70d2c0668437031d0f262548d2b0fba34c42778d21131610dc1e48512867712ac0fc429da0ee248c63a41f982da2f2c0b6833d09de14443ed8739006e0f6c0fc8ac9053a05b41ed8037067a13bc28887db0e7207e4564915111a61f64419914d02e2154c1a793af1b52233409886570d4e1f640b28acb07962ec419d43db82da0cf427785110fb61ce401b83db27a23054a638093006e10f40eb816d182a200c21b8cb687b713bc28887db22a21f648a6803715524bac56984b307b50cf60a18b06853b2a5c4398aca83f3110423641d5a29a20cc0dac7a3275d05b60ea81f902da06d414e81059726002618b834109de4f4439b87391526453441981050fb6450c0c486cb0a26541c12d805d083600243b5429d853a0d4462b8c09067a30fc4398c46867b131c6238c550553141c83b429d89de0a7462b83ed02e2082c62a86290a2610c4204429da7a2500439c87970fb6072ca8382a9053906d601b8c1b036a308419e8173080b257460c433d806e) (ReplayFast.packedGroup 6 0x10f4082802901a61b740fc8875005a30c2069c0c5005300dc0058061030a0414a73889d04ca00dc000800b00c2050c4778185020a539c44e84db087a030c06980d5024a05b41a7825d031e1d1439c88b3012642041c18029089a182421b8d2682db136c69e819702da144c08d87db251e0a520b6c197110a33c2082c1850016050c477806102c600040618037020a22740ef816d02e230cc6978d2118f21a941a5907703f645343a593f905dd077e01b800b00c20004061889d03be03140da41df82c600dc353834f04ba464c3a2914d0e72454445981df27a230cc69793f927261ad20efccb904ce32f20dacd3d1a62500465f4105818600dc25984c7020a06243a28739102202244ae885911450616005833c82e34f44a00873718fe45348e2416d89de32e465e817302ee4712082c34f06963202044c17327a231e2030c061028646fa030c1430016295c2778a830002030c0308ac901120414565843510e6063c54b83470aa22ae2082cad306d2112a044c00b15aa050c0058a57069e0184564800101862b2c21a818e80c3002c0308ad50286295c56583db018a2a5a030c1430016295c00080c3069e179c0c7400b8286142c0d7800b0002030c03084ef0682512c0c48745229a1e54044810502da10e461e83db180905b639c87891c5a0964645817327a2072c64282c118cd041627780c3068206248a687950e961d14a25803702da05c43a18105188610d462641058f4a2e6408288fb1c8d05c660b8435183105b61a0831723da1ce4a46914502c600dc3c48e2d04262ecc9e881cb04ee0bbc3538099813235546a6857d19f102663d286e71a9e255c67d408989de030c1a081890e8a1ce48a687950e96512c2188089013205b43a193d1172e539c5c9416d806e2e2a04cc739291a024c1a0831723da45140b180370f12096410988b1043205cc9e881cb04ee0bbc353817112e6175464d857d18e102261ef84ef01860d040c487450e7245148a6879523da523401983170e96512c0b18233013206143a1827704b61db438d809f011205b20c2c037086e306204cc341062e13bc0618189229a1e548f687450e724514a46874b02c61e24109809904ee05b617786a702d905c62058df71cbd05b60628184813300dc2598bba80c3002c04c816d00c2050c19d8b1f02e206d45949401080a2c8a0dac8950b162c6c1518b2282e3050c1c640618286002c04c816d00c209641f6416d8296050c0b6817125f21f743d2862b036a1e5c3cc87390f8238b42208512836b072c234856d169905c60a183d102db00dc17c918703bd0266267800b018a02640a5c1431601046e09f811a8133050c496850b09662c4c3c487db2282144a005c00b00020c1406184ef068206248a683f08017050c8df8001018600dc18284ef068206243a2914d22a21e5400580c509a602640e587af07ae15f49758a9c8017002c0a58a9114fa2574543414b84b2299a005c0c301a6035453284ef068206248a68795006e29a40e5831526ae0b3421e874522a212cc53d8e470cae052c0928a6b06ae11c40058288829729e49758a7282032b149758abe818b1b7421e85f7122e199c37b4067906e1d143ed81b50a2100060a1850b035e052c033800102da0404062817104c509be439817284c700dc2c5857d0896098c352826f06f221cc601426f82ca32d463a8ce7069641dc13083750e89098e68e887318fd0316080814b00ce00040b683df02e221d40fc8c35095203120fcc037087a09bc44e816508aa15f436e8875037e1a940fc802d18ee33a4691834b03f6087e13093951d5100b61ed8437005a31ea0fcc03702e6124444441bf9a4e0f6c63f417182da0cc4033414b8286000452b8b1d00ce23bc5ab8171029606fa0b8c14316ae23bc58e817116be0de45aa814b887a052a033c0010286019c10f81f881cb170c41281d501c907e620781bf061a098c0fc8c771a2a2a4c47b41f992ba07e463a4263952e2b241b88aca837f2c745978b5516ae06fc491421f86c20004033840f069e1a9c1ea816502864c940b682630896087c4878c2f1872248c21a83cb05d21f6c0c78da50f421e3c8a6873922a2032c2c093af020e026a225c4531a29087e1a788f90a26063c3d087d90fb6087c210873922a2253471684b711ae347210fc7d9128e087a207c8db1a3e24cc69443d586c2019c0a18001264a05b45418ac915aa2b2c1a786a702ca248c21a83cb06d21f646d2878f15a645349d7848910da2b3a1b0c0670286000452b832f963a2d5471687390fb6248c5ab430d98062574618414b886e052a033c101028605b40008067061a00dca73889d04cb539c26d83df02864c94197826518ee30c469381fb0192348c4c58ce906c21cdc41288d684cb539c26d83df12ba099463f84370192144c63d863b0fb50cbe64083db1a510c365b08b2f16ae071e1a6893480cf050c000932502da019c08081c7187630c4132c34f09b6539c61c84370a26063c3d087db08421824221933683cf453441988be838f0c8421e84db07be050c99294e70296065c21b8d270192348c31d88370e8a23346eb922f0cae127c1a7932e81931a9c25480c8832f10dc694414b806e144c3ed8739298e024c10c81e682030004536406782da050c000932514ae2d5c0a18b1d006e2cfc21e94e716be10dc28987db0e72)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce48a8804306424f44a4f8e2d02ea270c50d81110226032404a8ea90d4a242482c862f08a2283c10b92f905da0d2c0b9404380f200dc4d680d51371003600094e3001a269c9e887390fb6010a006c143006e26b44e1800d1425050684990ef0eb640aa03cc1a900010106277874f0a2100a666c8cdf19ca0104659400d89de0b82005cbb10fb100060148001001627c2000c029001a050c03c800b0002083437284ef138d00060058001005228c2094c4e909de2d6a000c079005200040a1800b0252278c4298e0f073623bc2dc814101260fd45e5414182ba0f4a094c00b00f200a4000827f268218b40948a2f0002383c2dc84e907e904a604983d3145e0434252881b07d2187a014c0290016274a016c03713d900a603c802d09de002c014800d000204a40a087970f3245443e087cd10a905060a0800b005209640e5814513d21f7444389fe828b00b418a9357001601e401b8001005204a416689e7049651043e693db10490506016800b00f200dc0008029025213bc50d8369142904a618a84ef07360b349ab87990f821f7a082c7990f82248c4e540e988722142030c4ed00c1039621c837d095603943ed850d095e12b43d540e58f521eec2584079801600344ee404989de34fc4c5843708da33d2014c00107c203a403c834109de0004014804901ca0c5401b8105034215f404c85c304b2394c0b982cf13fd04961378cd2820b03a403c834109de0004014804901ca048418a803706be002c36e92f9025217dc48b84c30422199c336865506160a4c2db85b901320da47298a15059e288a04cc125143501e600083e10002003403c80e906820004014804901ca048422a86c5001a00dc1af800b0dba4be409485f7122e130c10886570cce19b432a830b052616dc2dc80991ca628841678a128133332415c809881d300041f08143000200a402484e901d20394006800b139e1d4437240e9801a050c00589c881cb0cdc4024079834251da024c0e50052000407483e10002012403c810502d901e601b814109de08cc08286dd25f2245c32b82b91a120da403c4105820a06844f3414187b213bc0a08cd906d233320a0c341094a0414a2d813b25f232ca024c001006e012436c81410f4a05140b6c1a1064d051627283370d7e18b41a084ef062a11142529507046a1f6c3dd846704fa421a0a0c2590f4a05ca074c0e5005200041f0800d006e03a40a0814502da0964642416d8dba4be448b8b8d19e905160828bdc828333242de8cc281d3003400081a10f4a51da072c02900020f840a18001006e03940d089c3139a03544e740e58286002c3d2944c8053002c4f180e900520c540a089e9028a03944f34145801a24820a0c27f000103a600589e302862e0c18a800d006e00a40a0814502da0394074416d9492041452541459472041451b414180520034000814113d24d9c0118a2505be1b9c10285a50cea1a820a0c341147628dc9b38259040a12945108a0303da095a072c0e50f99008e353834102ca541c22284a50fb21e3c493932925a207cca2d83cb079a0f3c02e85810045034e23491d7291e1432006c00b001a27c401b800101a6050428186e1001a002c0a189c7028a209409481d2828305040058aaf13c5053e4f19507145d0506069800d0016000401b87db22a21b840a08145942228c4447831b23e61aca0a0c00b13c61f648a680370286003406987db22a2000437089c7111e3aa42be8a1e81a7003400589f1028600340058001006e034a099c5ad0bda1dcc40440d3a64a271c519855f01a6209441787c10a26079c51640d39462284418d83df111e532431691cd0192278a006c1410016003406989fb028626fc27781330a2221d425489e28283002c00680d313f600dc4f681330fc61e6c0e5857d13dd034e005800d028626fc06984ef026f0f942894133801a002c0008143006e26fc4f689f7026627ec09b950713c6157c44389f90fc227ba09bc03713da1f6c8a892eb0abe27e2099c9f705a6034e1a084ef006e252c3ec87e30ab64534419879b13de06244269357059a08fc9ed89ea80f3323c97c8cfc801b00040b3800d0d5604cc281866f01a61fb4224807902820512069c00d0266002c06989e7110e1f741ec825913c21f844ff4133805a00dc00580d3001a279c0a189e3020a27842be813304b204dc50489ff229a1e540e5413785aa082c98f4133829e21bc50741258246289a082c0d50b7903a61a08a1b148e0644a8384a505be1f644938866801b034c01683150016000401b80e913c6041400691cd131618b409286b304b2209491c914d1066076414b89fe824b1a9c1a084ef02ca0c5452188811436289c0e58261059e1e543cb878b0e3a4e9c419877903fa07fc09981370bd25274143865b038500364f3800d13c1041600589e881d3034c016800b07be00dc4f482590a6e13bc18a80c91436064450582df27b612a43fd40d581d2541a069c55f000101861a18234805b002c014c1431379002e0d080018002050c005806100520cbc01686dd04c615f41af85f7122e0b54336820b1e1100060a1800b00c200a419780010186103c1a788f9031d00b6014800b028623bc0308001018600dc19e846f0e6e1ce43a0914d0fb620c412e81890a26103c1a5802d0f4a112c21a87fc805b0a7463b40298286142c0d781850016) (ReplayFast.packedGroup 6 0x1f643ed87e3229a1ce43cd9143291a45148f68131012604341668161010603e401280910215009626484bb004a52820c2c00b030a016c00081df02e624840e186d3086a2fa4196864f24ce4d9c5e141df830a016c00681d983e607461a087d903a64534419843903a2351202dc4ef001a144c3ed805b17ce0f6c5d541858cfe0002075c001066a47542ef8647001a1f643ed87e3229a1ce43cd9143228a47b4098810d059a11cc1aa816081d311ec1f1937f062e058c07481970e6e209496c914481d309dc13c919a81cb0f2c0068163000206148bb80e480b7000439c9151282e034c8a2400b8002002c0cc805500b62d5c5aa8435079625d45b086a70f4e2d7ca62800d02c603a45ac88df030a03949428b3e81d3000400580550332016c5aa87a716be2d5c0068707167e248c3ed873922a2505ca6c80d3a0b23944764405b80160034000819912ea531423485130fb61ce48a8914501a6016c9e49059065a03a45a58b41168a116499b83cb168503a6a0081d306862df2069c00d0e72451408691510002016ca0b90591ca23af202dc0010f4e0664589400b8002076400585d901d610f490e814b0ae64a0a005c00103b2066400681df0ae6168401a805b0c5604dc0b180e916aa2d7c5ab8b590d4a0f2c00580d281d304dc19f80e9039e2c4a0efc1d903be06645838001033204dc00680e903f22c12074c4690a2613ac315828d10ea03a45b641f98fc61e6c0e58b2d16a60cfc0e941df8002066409b86dd001a15f45d082df0ce247e40a184c109ce17bc450862d08d2144c3ed915120b22d244498b7a83b300040ef832d03b24aec181845b0efd076601a84e90002066497e805b001a1c1c0ec8b5516be115c5b041df800208840ef41f3886e2abc21c8d4083bf077c0cc8b0683bf066458181d9962a2c241b58b0a83af09dc0cb41d3863a1f6c9ff87e2824b049466441c384422ed44398bb283230c5c1a584ef20ee03343a293bf288d063e0438bc482ff13b447f400d8342003203cc66f109203f2006c00d000225d40cc819114cd00360d4800d15aa066452b8acb12ba2a5c1a787930002179c289818f1b4a1e843ec80c30cae178c8a68833234a09449d78281072d00668d28816801b29ec000817f03a6006402a817f03a600643c981a9033200040e1800d00f1070e0bf81d30032070c1a087930872144ca2594991b4a1f6406185e30cae45341289143245e04c40eb8319001a127c57b41d783be000200cc0350031074e0bf81c30f26000423c81d30bb202c421e877f2376136c26481d903ae48843e341d99b2200620e9c1c303a600020bfc00104ea08840ec831303861e4c000817f05962b5c21b81de82ff076418981c30f2600040bf843903bf144ca2594990fb2156c06185e3234a09441ff8ac082ff076418981c302fe10e44c582150791076613a81c3000208840e9c79303a6076416541d383a6076625481d7a6ce1a9c1a0816503e6464ca2d851125a212243ec9085234a108455e41d38d4e0d040b284a903e6516c05a8489108a2a6a0e1c793033200b452d888b14c6003421b8343038e298428994991b4a1f6c8a894292692155431085db0eda096a0cbc34d0d4e20aa0c8ca7107b62932072c4390956475c1be80e50fb64e5c22c88e8830b10e48eb837d047101e65558ac912022b5c52c8047086e061428940558bb203ac0a580b1244100360d487930002175c19a86e70d7a18f48c684b7097247542ee87cb25fa1e9c03c82070302169430e86150862178c2ca8055001a29ec1a686cb107220ec38587c10a1a21248eb858d10c62bb2006ca97154a003417188ce80ab1e4c54c8ae115b2015456b40198332294c00c8ab683131a941a084ef02ca0c4ca258513046e1f6c3f1876922a21e6c9a4827926ad06162ad8aba82eb129440d417186ae4c3a0b6c4f90ba1052e11081d6815702ac299414589de09ca0a1c53b0e1d04de373850e819305cc631402d841e00b201ac2750069016e13a805a816b0cfc4934095868a0ff203cc3352825010e27b8528801b12ac54e4001808600b40008143016a01e44df84ef001a27e41f785130fb6454482c862d05ce0252006c001285a003205ac00d000250b403c804309b600b405a89e304821c9c09b87db0c7627e205ac00105ce0034a168079008600b455787db13f2454419286b30c5a025637a863e808700040d1802d00f226a2016c001008601e401682e70dea18fc31694c9105e1f0427785370a25010e03c800d000250b44f3404182e60f6c5da402d828601e44de400d801a00b403c89f6805b00040d1800d00f200b4006804100f20d444d440418296003600081a3001a01e40008143006e010417389cd148e1bd4021824108a202d42778825105e453441987c104ba4c1c289841b1479010e37a8a47136e285c17389e3147a2abc1ed83910fb6281c9df8075217d010600086eb0656003403c8143006e273450b89b702ca0c6ca7186c70a9602fc51b8a070e6e02740fd834b1bc61e2c13093fd14490036255800103460004173807902861bd4006804306420254a0081150082273a04ac037138613bc28887db1436454431f862d104d010e0008079001a010c4f1824106c6050c01b89ad012a13bc28887db22a24bac4dc4095a2fe1a34530404380f200340a1803709d2541c3ec87db229a)) (q (ReplayFast.packedGroup 6 0xc4de8117001e05cc07d803701ce000c48f85730692129451b88731479045e07d810585ae27f207dc00b13ae003e07d800f01ce000c3f78db1020a045c4d38001123e1264094c1d3155d045e0738001026e000c4f3410581ce000c4ed40fb8016045c007c00b0326000409480fb08ba003c4e4857d138a04140e5412981f61174007857d123e13a4189812312ea28844ff8873144503ee0458001001e1b744f184e9026e024407d80d5139a035427483130246289207dc31304ea026604c89ce801f002c0c9808b001e000422e897501ce04a410685130fb2453407d400f801e04aa096ca3101aa28ba095c0e704ea04ac3ed9151111d04ae045814e824b1ce4381400f89ca003c000411988ba000208bc0e7237d022e0458000821711dc51740fb82f2271a076c91f0001039e00082e712fd0396320867c81a70b7c10d86a0816317241489373113d02ae26f943a8153059410f4083863a09d40e093c329fe020a04ac6a10d4615c414940798cde1a82003c0fd0bde211c28185a7000e01e2048d1f90bde050c16f867106b64be42bd82c30b4e22da044c0ed0041020e9e094d880c313040de405d85e6530a02dc1e30c321874024c5ef0f21004600882d080833aa409d816506260b3c1308094805b0bd4784402597124ef475440198cda4e1a006c1d527b60b34030400b8352000e000801900aa006400087a712ea00941018003001613bc00688f90a261f6c01693c905e20cb40bf81b4805b000c47c801900021e9c4ba80250406002c2778d2f1a7a347469386a702fe0bc407240258002006402a80010006002c277800d11f2144c3ed873922a2009400584ef001a000c47c85130fb61ce43ec870700020064419914d040625d43d38d3d197a50348d288cd275e5364178946d245e04c408682290ec10066016805d003100b60008019005310f40544025a82e034c9ba40198006002c277800d000223e428987d90fb6453439c87bb0032022483b8d151a4212ac1be8893196e0cb401a84451d5205d4232885b19d1006600584ef001a000c47c85130fb6454439c80010cfe06fc19290590d6a4dd4714862d0b720434049812a80130d042548aaf0c520aaa001c001001225d40058009003200043bf800b005a0034004801907be000443c8003086202a2001c341062e13bc0b1944b0a261f643ed914d0e72450ca4691450066021c5c7871900061514352893120ee260a00cc00112ea00640068001004a00a41a080490082077c01a81cf155d01060209401032210e469f404182e6500421b8c8e8053042c012c4ef001a144c3ec914d005a006402d802520ee1b74014803501ce3aa45e1402989de003428987d9229a00b402d802520ee1f6c39c9145000200a40c481c28053049408a8d58804b1f6c39c914502e600a408a8c9a803304dc00040098002010402a8041004a002c04f8001001a020c2188091001202ac0238e6f00324dc4135821d129209442c3922f009249543a291430262127c208868b0c2d012621c84371a8900661a0831709de00645f5812c803313bc21c8d6b016235542ad85108013020c04f823309de00340ef80091316006428880fb2802012421b8d5a8093262c18b84ef102e0ba402440fb8e2213840584009813e13bc0048beb0a2102c621c8cf8801308cc006802d00520022041c09f000208cc277800d005a512c28980c30fb21f6c3f1914d0e721e6c8a1948d228a47b40988093021a0b3405880fb0102020c1c3802900320cb40238e6f24421d7c14f8641043a08f412885a5132204646b590e501d715648804019805a003411980290fb61ce43ec800102de1fdc00c800880531f6c39c91450fb245348a1915106820c5c27781d320b203ac22f814880131f6c39c87d9001a05bc000802d0fee00a40048bee816303e405840eb8682074c0c640b1801a13bc28987e30f3647b416687db0e72451408687d9229a45bc8a1402999ca4694014409f8f4e0002020c00b004a010402ec77f00010106006805d08f2027c01a804103be02c427781d10a2200b4a53895d00122f82058c51509c206ea020c479006a13bc00685130fb21f6c3f187390f36451402091ec813f000404f843101610176000805d086202c400681d902e6077c01a84a9265223140668be681630cd437392fd0bae1f5429f85dd0c3a150c9db85a503ed017600684ef0002512c28987d90fb6453439c9143291a451402e808701fe00cc04f80b102e6085483b8d611ace045c4888cd48163045431482b31935010627780b10081027e00684ef0a261f6c39c948d0126027a058c31702c6045413b8bf1032e2e9204fc001066a1b9c2eb853f0bba0bac116863d040e06042d2861d0c2a03e42cb83a6804b000404f80250df20882012c0b1004a002a058c09f08f2000401a82210016042c277851301d6016a04fc00b0a1605f42848185000202c4184809f0862061400080a989b602c42ec8221237613246c8409f800202c41ef8341001a0c5c2778163005a512c28980c30fb21f6c3f1914d0e721e6c8a1948d228a47b40988087021a00cc166809f02c21c6438f8081010603e40178003100202a4840852b0a4a151422683f90b8a3bba0c2c00b030a0096085802483bf10e421b8cc0821710e4490409186820034166815f11510096000820309de0034a2585130186) (ReplayFast.packedGroup 6 0x334460e81dd0116242482c80c90b7218b41ab93db26a21cdc0f5937501420434115897108e502d60008cdd168e4d9c65840b380022f1a055c001277e1d145ca80cf018601a2053c1ab014b000453b408d89e61a9c0b182dd06f2453441993af04ba375c983865d09121e3c04684210265027e5d8893681171a9427a816507964abc41b883910761dd4385874b01150266210878e811f13d483b83cb072210cc06691a2811713cc0c585eb019a121a041c5d5037214d4203927a80e7057c35140698fd23ae2033c15108c6019c4ca83b921dd019e1e29490806f14e4593403580022f3a011c2a51319003e75681808017000463e842516b900263358864800b0694001c9e5000300140118001006e0cb4101800b001213a4007816906ba39dc73780b7043a45ec1298073011e03642dc85d7000600d4033809325125234452933080cf080c1968195108500d6011800b134d000e0018001001e001401b80b700160d6400484e907ee083428987d91066374c50f4003804600040078005006e02dc101800b06ba05a41968e771cde0874129808f0bae16e400484e9000602e428987db22a2019ca14803480cf0004002800b00060fdc519400f8002002c00283f700cd00360f181810b4e185a000c00b000a000400683290d8d0036004800d0fb22aba006c00f0132020c0348a1106860c9400484e9000a000410188331ba64bb44268a0f0cae178c1ab82df001a05c4129943d0116270a04cc001001e00143d38a1a8107003c0018a1c80d3003c01189ac801f003c2548008801f002c00740358006292a007c00f006a020c0048dbb0fb6000403489e68117036425040838046269a034c73929b245449df9059282e18b413d8082801f000401a84dd066a003c0024067804646fa01ac08b013e278c27485110fb61ce403380690686026401a81d317dd02660118a7301aa29e2034c005013e008c04589e309d214443ed873900ce000410187d91066374c8a8800301320d4c0348329020250349e4819b014d0266011810a80d31ce40338023000a0b6c9ed819b1155019e0118003016a1fda011c00b02ce001400080090326068c034809901560d0c01189c324a20c044e2865f0ea23692011c0990012068c0349367004604640528707141d008e004809926ce00140b380010326068c03480ab013e13a40339251060228840118a2480cf019c8a886a709d2286c50b83190d6a1acc2528023041102ae50889c706024d9c50f4099800a00040d180690012064c0b38003143a27449288301145204ec05c841880d3039c04f8193001201a411d80e9014a2714002800103260024034831309d2027c13a80e701d2029404c83330242080c03391510d6a1acc2dc862d0621029600083330156029409084df000a080c05940e98012279c06a89e080d3039c04f8001032600240968069138d039e04f800909d20014000819304060ccc0018a4b13a20c7c06a8a4909be068c09080ab146602940918a2901670d5c08d810926fa051a04fc09f0009003e2eb881f0d85001600280098002002c48f4005800a066c07380b30012002c07483430002003c0028307135619fc0948a0a81d3002c0078a0081cf002c0078003141902ce004800f000a0c1c00589ab006a281a007c00f001202cc07d8005060e02cc1a680010016247c0738129038e26d2073c005060e02cc074800b0002247c27680e7022e03b45574117a80e26e2073c91f0f96039a074c00b0002247c189834d09da1a9c08b816301da00d46e18513113219fc452814d107a17ac36480e91469045e4da836b136503ee00581c7145903b60b18313069a1f643ed87e30e721e6ca6c81d706c9039e4dc8035148d02ce002819b000a0c1c059800901ce0cfc0058001123e000c09489ba81cf000c0058a32816b000c00586b108a102ce0048005060e002c000891f0166000c005867f149502ce0058003149226ec01ac12527a1003e0cd80048013064c002c00b137a000448f80350006142c0028a0d26ce02cc4ff4005806a000448f800f000a11540b2834b016a1a9c4ae936701ce23240338a23024e0c942a280091459019e277806681cf000448f93670a16289c059c127035d00d6002803500020ccc26f812102f6247c2778003141a4d9c4ff82df023602cc0a3806d11b22eda01ac03501d902d600183db148900d600081a3000a117401a8069095202d2034d367066602ac0908a1f05be046c059814700da2abc46c87d8806b000c51d88731489003e000867f000b01a4007800502e6281c5059401135500160078069006a257451e800f00d2001401ac4ef0006114452489bb149600dc196803502ee541c75487db09a228a2034c001001e01a4073891f24a203ec4ae8a43142a035451e40e78006292452580010006247c92880d5143901a604589e300d203ec0d180e681f705cc50380d51415039e0028a37145e10e410a4005811600144f140698116278c0018a49141a292c00080d52a0e12941a58333143a1f6ca2d811f22a204ec51481a30e0a25ac519400f801e000428592fd0dce22d40d7400f8b060002002d507109e1f62001c00f000636c4183400381f600dc0738003065a1aac285811706be17dc0cf8e6f040645ec2ec85cb23fe001423587f50b3a01a42c484b7233d045e07d803701ce142c001936f01ce))) (q (q (ReplayFast.packedGroup 6 0x1b9c020861a803f007c03983c7077a3ffa039cf4d07763d1a00fd00d1e960efc7fe401d8732007400f8376805b1ac4026818909b20104373860d0b4a4634178802c809b01342e385cf0dce034c0ac84d9009a1b9c30685a503ca44fc448404d82b2010437386150b4a169c30c84d90a9a463431e86950d0e0bcc17882f503020b141618253009a495a020c6b1031206d40dc804122c205340dd81b50dce06f435c8072837b06d437384d9099650c20ddc1b503721b9c30e41b5a59a17fc2a686f1036a06aca2941b98c061ac40c4843f259a06e437881b528a506e630186b10a9a06220dac64509ad068e1e5816c833f19142a6419b8d4a0f2c9718e06832f00940d74195834200120c9d2cb061d06460d48002831b0b94900418b86320c8c06c418982b2030a0c2c20301e203dc520830f0499059e57f821d0b0d0566028800282a3419c0ac414f8606091a0a6c14d02a2053c0b38f6a82ff0dfc12e417b818603140528379019d05de124828e82eb1b54a3d41738b0a1f120b4c5a50b4e00a204dc6a70d4a026a07dc0e9016a0464a0080fa808313f4020416782a20eac7bd4163922a07c20a8c14d029e0f041d48f6c829f0f141e183ac829b0a14a3483c70762440a0a5c7232179052623f84812085051e1a192da8097012c50c41458826123a0a1c5a50b4e172c305821b113d04de0d0800a826709b41729202825b199c3208fb704da1a6c1788682825701149324001800210aa028c00100a104a60009438824f00049814125800250d2091c001283d04860008d0c823f0004676411b8002344208cc0011a59045e0008d5c82230004699410b800235da084c00116cd04060008b5c81f7000469c40ed8002346a074c0011975039e0008b2681b3000461b40d5800223ca064c001177103160008b94818700045fc40b580022b42059c00117d902ae0008d008153000469240a780022f92050c00118f9027e0008d52813700046bd40918002317a047c34f09f6215c41b87451bae061c32b889a811b02f44064089843a0c2c1294043800206ac69c404189b21ba429040298d5a1abc0c0400b800200940cc8b5d00a234e43528cbb15a20c746998c7d0696002c0148c3703f602240548cec8053000463e8d3316ba34940448ced000203341108d1b0796267a005c0250332002a012c1ab018600040d58199286a1a940218025156600045a38cdd19a202342be8cb11d521d1439c804112ea00a40474041800230747168040811b00046688cdd19ae023460e89750442023e064808f198d0236000844509ea02346588ea90e9a3664020ccc7018a0102046d2f90083096406440258002010c36e81ab033250d4352802515ea297c0468aef0afa2b0c000804105721f24550408d8002111431a84f50d4a2b9c0468add07962ec437e88250f62381c5468975097e2a14550408d800203141108aa104b22a32012c1ab004a00de0008bf2804b00040cc81ab008600942be8f1d0d4a00dc045808d041e25d404882cf04c204ec0208ea919261d243a3843307961c2c3c18e5910c60adc065892a81230004680808f18dd023600086dd06321a94059826100820ae43608657122e3032045c001162100de000857d06321a9401b808b19ee098402086c1191225d4620408b80020c6435280c50442022c13080410d823032045c001011500de0008b67018a088401b4025800206ac012808d1ad22de404d80911a0d026e00083190d4a098402086c1193225d462940918002355c97c808f19310236000943500024a8c0488b7f1aba31644ba808c8123000431a8115088a0224048814527724f4468087410cf502460008b7116a213c41b3867a804b00040d5802516fe35746a88d69018a02369e885e1193d009600080251a9603141108c9904b2314a012c0010dba045431a808d16ce00940488cf6811b03141108089000208bc045cc6f04b230a2044c6dd0121010e0d580c30332000404481ab00a221ac0d580430112029c0529401000235a45bc8d571a960aa4110808d18a5010e0008089035601440218afb1af600040288ce1000201446ba8d6f088a1a9c0b184f31ac60bfc6cc4043835602240cc80010d4a50d40218ce315fa35dc6b28d710796027a021c001260650d4a0580430136022c41e940106f21b2c9768d690142197c05b8d0705be02aa045c0010d4a2dfc5b8808b16f1026e00086a515ea2b9c0458aee80870004a05943506321a944a18ab319ba33445a38cd7079611145d886fd0e6e209441b87450f624dd4714934b25da01a402181110196026a045c3cb177e4baa044c1ab0186000404581ab17f600040cc80a7019e10f4110814b17e608ec059800103320b7c0528b11000206649818089011a02ac60640899bbe2a4c05a88970111033e0008bda814f00045598cdd198e33445a3822112ba023460e408b8356029c04580c3800201445fc40b589e60c5c0b182011526261482c93750f2a09ec0cb408b80020664981808b28722fec352831702c6502c1bc80b5107a4dfc1b98365274e1d5446892ed012e09ec3ca8581014216fc2dd86310f1606dc340408b811602e60008bfa811700040cc9303062e502c045883d0d96028405b800103324c0c1bc82df162202ae18b80ab0afd02de0008ba8814300042f58be4811700041bc940b02360b7c22a8cdd168e) (ReplayFast.packedGroup 6 0xbf418782270b96183414c836e8193181c07c85468167068406c40838342029201bc0c9019e029c05980c3018a00dc27886350105041608290e5101e3d82082c105077a1182082cf6907463dd207dc495067205aa076c08b014e02e44ae80b681b3036400e92f90afa041407d40d9800e1fbc97c8105032d03068a791ec816b066400140438bee03040d78051008603b405a80a9079625d406c8433105903860a6851f01c204d41d883b3226d01fe1ca835712da01fc166828e817f033405f41359ee6445c1e39110801f08f4007412f825e04d4241848b1f9904d66418fa6825f3f3c7ed84811f5503f67c183bb1ecd038e3fa82f1233103867bf8f83075e3dca02fc41b0b0a017c12287e680af03fc02b818e81a700b401340bf89f2129c222813b07221fcc0c140b18b4602c485c848b219902c6240814a813b06b400140918d461a84070861a80f702441bc809e80e70c3c8cc401182a2000c28089c709fa278c3798011145e01cc09d8a1f05be01ec21d80b1025e186203dc01d01fa000c28089c709fa278c039813b143e0044517877702de1bcc04e8093017e38a439b914d00f605e204ec003145a28ac1e58073003a03f428089c709fe28cc1a786a702ca13f44f184e7013a38a439b914d10661e3c12e848908fa1b3420d8516813b28ac0018501138e13f44f180730276287c16f86f3002228bc25b84c1013a27c407193430286172c06940e3800628b40088a2f0eee13fc5198501138e04e409a82330bd603340718fdf0a3204ba09ac9f100061bcc09a413993e2000c5168a2b0796004451787770de613f44f184ff146614044e383eb0f6a04d6500807b8a32059a039c01d01fa0c940b78003002228bc28089c709fe28cc1a78a2d09ce13049d794eb0e8a043439c87a922a2405c5ba8e290c5a024c35b85b90e0228ac46183cb07d60dea008c00309fa278c2228501138e059451684ff1466139c00e80fd02e6004403993af0e8a1d1c37e8709028901ce0b9801d01fa000c28c851b09fa278c22a80051362111427f8a330d4e14044e38165145a139c26181310276287c16f80730e8a1d1c3a687390dfa1c246cc93751c52058c2468a2b021a024c32b81610f0201043504073800614044e384fd13c604ec50f82df0262004428c851b000a26c422284ff14661a9c0b28a2d09ce09740bc841506ae12d442e874102ce4f444618073142100460b9801d01fa000c28c84fd13c6115400289b1088a13fc51986a70a02271c0b28a2d09ce21a40a4807b027204d409d8775096a287c3a2874105be09749ba93d12182031c089801082e7000c27e84a713c501ee0018a2d0a3228bc27e89e309fe28cc28089c709ce0524098813b143e0b7c0b1910100f64acc1634163869e107c20e848b02fd052622293af0e8e1c241c8848e825f000c27e89e30bc613fc5198501138e25dc50f851b145a13043bb81490cae0e2c50085f1043a04bc0ae86548293000c27e89e30bc613fc5198501138e25dc50f851b145a00743bb80fd02c628040a4838a82c717c42fa821d09261ee20a4c0030a02271c0b284fd13c628b427384c309aa178c5008179019a1d143a4874d0e721c2c0a48a2b081a024c7148151800a26c20a4c3cb0cf61214217412fa02e04bc5ba40e18c4e0382097c595039104b68058fe50902400a095c25128a503be17e82f10325016e36e805a80531b7401440d781de035a03fd1a700fd045636e812c821f4c2c0b1402586c6009202fc05f02e5006636e801881fb010c51840418aca04aa014c35f1745006e014801a800f03f4003899305fa0bc44c386930dbe1684120866f0082181c3018699276e514a07ec1ab000f22340034079885a12bc2144007800e09040d78005000f1f7408788750b4219bc42386dd0442001c07e825500f21a6417882fd02a24edc2e9860326f6019a087c001048200d2000c001018903be0a4903b091644d206bd0312212120c88a4083888a066a03dc59f00f6035a03fc395073a0932039c3fb05b21bcc0169201001212f2038c85d011101862ec843b29dd010636f84ff005a0102026c5cb0bde1862020c66f103a1272016c4b9227d007e27e8996803b1ac4373818909b200b400e85a50d1e1a542a686bf0c1a07940308520803b00b404186b1031206ac96682bf034a057c0ae80bf003a01c4020801f009a27844d3811507cd013602680731f2e0ef479f407387760f1c79d404d9e7a3e8c1df8f94803b1b9c358804d0312136401682e70356020c96681a5017e01cc0ae815f033a0074323807f27d611cc17882f51042004ca1b939d28a5007626c86a90082019c2a38519243e14f429d801c80e70bdc087918c80830e14a33819e805b1ac40c481ad00e600b4358804d031206ac96680730b4a169c0d684d90dce010429084c301de079431e86bf05e20bd4784945281df136407740838d62062437394e70876020c6e540ef8a9a463431e82f510f500b6358818903564b34016945280e71ac40c486e727da1a8c350864500e610ec1c280ef073e05542a340ef8dce1ac402681890d421a8c32281b527da01cc21d83850a3206949668823035a06ac0ce8041025e4acc3b281b902c2514c128943701dd06e60ad8546825f1ac40c484d90dce0afc02086690ce6171c8c682f50b6e132424d9067025d06d620b829280e7)) (q (ReplayFast.packedGroup 6 0x27c05083a90019028685683a3216d027e85c90c1074242ba04dc09921ca43641d590ee813303ac1d083b722110006a7e8000812f034c000406180c20002013c0270001025680b80008127238c00040918f020002047cb75000100b60168000803f007c000408b811e0002041c99900010206296800080f7249400040799226000201ec03d000101d640a800080d3372c000405589fa0002026c1ab0001011e379800080870674000403588760002017c6e9000100a62908000804b147c00040238a3a000200cc519000100361da90aa80131644011400381c200060048079001a000c0008573008500360068007000606440048136801b01e4004c00303520094001800100320aec01482df0342015400485f106ae056401781690b4e1814006821b0d3a09c4320885d287a05dc19c8541287d00be03480030002006415d80290012009403a82df0342028c02a835702b20534040836d005e04fc112824901f61c940798756804b000c0008019057600a40348035004a05640ca817a804b011c0578024801301a40ca80350006006400082bb0052185c02686190d161a5c0b881eb06ae11c40048159004a011c0bd4009800200340568757001101a6001800100320aec4c58028809b000c00086190d22185a00cc0030002006402681a90051006600c8003035200d200cc003003207b40f582df00d20d5c00082910342078c051847104e20db440c9195004a05341fd860b0d3901a600c81ed06ae000c0ca8069008e08f40128271103101a60ca80a525f206242dc82df0106209404580b500f64f6c034408ba5f20b7c05a809f27b60422041c0031212020a00cc2df003219d42fa817080330d5c04880930116006433b81708127169c2ff865280330d5c048808b0031024633594108117178c00181a925f206242dc80b5047a062c04588e701710066001807506ae000405a81590c36093c8bd825102e20c0c17a85b3029e19ac148868504464e440a6856b02a611cc00c406986f2039a014c095012201e40c48035032a02940148069229a024a014c0350052062403c8091012a065405287e90126025c05c93ad0155024e39b882505ba38a448480930b7204a491080c4812f031c0658195014a059418c81590136453441981b7030e02e49d68dd7260e17a42f284210f1e12243128107027a1cbc29784470b6a044c319919a812b02443f4816500f2062401a83190052056404d8095012e02ac08d8121032a1c741b28147274e029424487950132030204bc00300020c643f480030e3a0d9409d87950216045c8a6896d274e079c0348395084642dc0ca82e50049025601a80910052062418c83650f2a45344198079046202e2048c0b5011501e605a80ec801b169c2d28243043a18dc0064029816a00a203bc3c7077a43e2039c0fd1efd016e0d6819080a30f0c1d483b51ebd01261ab88a6806f27741be89e080672354048401b93ba277c4f489d51176068a005c00100162604001400b80160694019800b09fe1b8c00d85e3122a000421d89dd0862012401b8a228093002c000843b13ba0004218800713c63aa43a4870b13be13d406683cb23e900ce00584ff0dc6006c2f1891507ba0bc4000843b00660bf44ee8049259a05940be89ab1402281450584f907961a9402d9145291a043404982271ca201443a287750886001c80b89e3088a281a028c17d00a1016e39b914d00a3001c50440498066002c21d86e3000210c402880491356281449489eb07965234416873d14161eb426c83f280a305e492188c28093000421884cd006f13e406683cb20ee1d243858037084d006e005856708620004005843b003605f40248a0509f20f2c00389e314120e444764049801610c4000843b0036068c4ef401b946a280c00d90770e921c2c03c80378722001c4f14033835a002a00dca35019a280a005c003000310fc21e8001034201440bd400181ee03c4000800b003617dc039401b887a03dc000822b1ca203e4019922f0a8e4a8462280131c0a0b6400d400181e203dc019843f0c06183c2e985cb00160004973855d021e4d740f780131b2a03ba019c0f9087e061405b843f087a033c05383cb00a2030c35280d5086203c40d08199014a0494045907709f203340b687450e921ce43ba870b26ea38a421380330206025c1c9852f178a1d7438b8f428053048c0938100801710fc0cc800b01d9006e13483090c1a164c0b4830f00ee2174145400b81ee006c07c80f1087a0614917807301c61834005401b833203dc21f860300364884076401b887a03dc301822b1ca20324917905f0b2e061400981db0bf9002e72885468003000c0058037008610f436e809508ea480405981a100361b7400080290bee082c0e24043806e002c02180950dba045430c861d0be60122021c03700861dbc0594043812a00dc00581a90dba045402681a100861b7402d85f30ded010e00580010037001c05a8043003502561728036809b00a42d98408806f06840d480a5000e02d406c8025023e040408c8111277203a200cc08b02ca00da005c1a10322001c36e897500160b940c6804d01ee02547db8018812b0cb436e82fb061e04d414d85cb0c1a0252026c6dd009a0a4c04880e50d39006e08f81010232044405480bf014100662cc8309065a006400d823d26d104d62cc832d0dba) (q (ReplayFast.packedGroup 6 0x5e7aa805f002e3dba00ed00720d6444c00bc28313ad00461c889de801f166c728804d0d12418c2b787310712010c0159437002e04bc06b87eb001e0ecc1d78758801f06c406b800f1ed640147cd8057205d003e02883c709063d3a006c15f008e001c01a86a3001a011496b400d800e00047da80470141001e0008047003a00440af8007004e0b243504007803a0044003800103ea003c0af800d004a169c2d2815b02aa010c02689e3000a4d1c011804d22da07d42d3804701ea275c010822b04fa17fc2e5812d0072007a011c32d0266060411e8402803b011c000801d29be014a00ec047000201540a6400f807a00ec1d483b51f2100262c9812a800f001c0268005001e0024011803e801f013405e8713001e012c0a64009808e001c030801100a5001e000804d000a001c02680ba800f00040268005000e013405e8398800f1764000916129be185a000c0010086065400e8007009a26f44f489a70116279a000c0930002016436a80030126069c000c0090002011c01b4009800200a402680430c0e10c40498007005a002400dc01b137900b602380308053011c00081e0803f018c014802d013a06544da89dd09f610c45168317003a290c4838379106e1d143cb89f5260e4bb49d7825d23da195c1588131047e0b34511801f140a01fc029805d009100b602189ca8023016c023804502be004402091570d4500460af804d00ca00bc04989e300f201140aa83811b2a0214036802d01620b1c1258010805b057c0ad8047005a023c343803280cb011402c8a190712192c0af80470d45018e0148a4480bf3d2c7a683af1e9101568b0861a80a301447b883af1f0101461d883c7222900fe0238052807b3e7c7ca83a11f3500ee7cc83a31f2500e6149807a806f01cc03b9137077e43da017c0011f6900a621989dc804f01d404d4025808e01e403084c30122008e07981950f3d003e0828051020a003c4208f62801f15240824001804a008c0078155009a009c000804502b6262c94191570802412484c901d212e00e47f84025804a008c0078155009a009c0008041008a057c0ad802f00524a0c8ab82a1006e0ebc82790a704fa117c50b4037a09a09f44eb40299fe60ebc7fa40258046003c0aa804d004e0004020815f13161004846908b075e423a011c155009a003c01380010082057c011802500520ea41d7808321a100a60128023001e0554026802700020104022815f02b6262c1d7928322ae0a842518fe72032019482040258046003c0aa804d004e0004022815f02b600944c5928322ae0a842518fe320260194819402580460554026800f004e0004022815f02b63fe4810928322ae415c01c90ba80470134007802702aa057c0ad8023004a42e2013c045236900960228055010a01ac037804122ae40bc8029109244a443a011c00f008a05540af838f00020104011903b071e00048ab83ab206e00943514023809a008c156898b13b1008e0078155071e00040af8041218e0eac8608025219d003e0aa815f0086013400780270052009401d803d00460e9481f82ad218e1834303916d2192432c0688fc08047057c0aa800f005e00ec01e8037005200fc1568e391c6e008c817403f82be0554007802f007600f401b80291d2e3a5401190b8807b00a4012802f001e4292011c023007900ee0148025005e003c8528029004a003c0aa803b207d00f60348496807706cc0148025005e009c007815b02be010c026847900c6262c80780ff007604f43998763007a288c8b6803f018e271201fcfc10eb63f5a01ec60722da09447dd89fe807700ec3c64037a8ea0ab4157903c805300dc01e802f004e003c0ad815502be010c026805508f201f48b68029007e0edc1d080670102021c02f80950131017e8e3805f2261021e85091c7212d020689991c72219019e7eb91c71f9900fe84e9123201640dc08e8fd300c6161407f8245243204f201bc03d02aa011c30e91c70c0a025a017c155005d009e0aa8027005f262c200402782aa003c0af90af004e056c7fe902b01fe11e48498063027a1ccc3b18141238e40ac3e990d8804f40ac15382ad0802424a007c15502be056c021804d08f2003c4c5926b004e00bc7fb901f211200dc15a929f216500de031945f20aa06c407f806f010a00fc7c6802b24b21cbc399852f0ec6021c7df80dd251a08cc858858503d100be026805b008606540ad81551316003c013806724d600dc00389e113b2117c4ed926b005e279c4d389bd13d20c94497402f805e541201bcfe109463fba013c00f009a056c0378085007e009c01b802502be4a7c350403780ce00f42058036804f471c007c155004e113c26484b9093e010c02d804d00aa262c20080810b1e0254014860722da09442d3800f28a5002e00589bc812b1a2c24f40818102009403ac095078201d204ac09507520ed486d4095812a439a040c155004e12e402a80290102027c1dd91168143020404f911707764442034c4c900d1027e1d283a3226d02068718081075e43e204ac3a3220501d604d83af0776435a034c055253e155a01ec03d02aa01a430591c7012d01a603480470d4615a401940678892025201ec06700aa011c03c803d28cd019e033860b03c101a60ab815d02be0154034806700f201d4a33406982be015430585ff007a01a40ba81e0801b) (ReplayFast.packedGroup 3 0x38003006a000450c8015009a1b54021801301be1834728928104561594303804d00b6002400280db28a500163bb945306ae0222000c001000e000ca6f8611009a001401a800b011a00c2005c043000e013400580030032181c3068611006a10c4006830f07ba006a006c05b28a5002e00185a70b4a010c003800129be181c308800b04a200c40aa815f26b20d5c038400b809a45b401840038002011c006800b0d424acc001400b801a011c01b82df001a0004003804d13c6011c01a859b001e1a64008838904be010c00540118d3239441728013009e0af4008801d002e0f1c8879069200a425c2a788f10399)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31810 : (runProg 6 (evenMask 217) (s31810,get4 s31810 0) p31810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h46 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R Z7256 u64 64),(R u1 Z5 1)⟩,⟨Z1065,(R Z4815 u8 8),Z1065,Z1065⟩,⟨Z1966,Z5419,Z1966,Z1966⟩,⟨(R u120 Z2868 120),Z6148,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4041 u8 8),(R Z7546 u108 108),(R u76 Z172 76)⟩,⟨Z1323,Z5090,Z1323,Z1323⟩,⟨Z2198,Z5541,Z2198,Z2198⟩,⟨Z3044,Z6430,Z3044,Z3044⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4310 u20 20) u84 84),(R Z7769 u108 108),(R u1 Z414 1)⟩,⟨(R u93 Z1492 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z5682 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3323,(R Z6630 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z742,(R Z4628 u103 103),Z742,Z742⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z5958,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3570,Z6872,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z7344,(R u65 Z26 65)⟩,⟨Z1138,(R Z4840 u8 8),Z1138,Z1138⟩,⟨Z1993,Z5442,Z1993,Z1993⟩,⟨(R u49 Z2895 49),Z6212,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z276,Z4183,(R Z7612 u108 108),Z276⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨(R Z2240 u108 108),Z5575,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6528,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u76 Z498 76),Z4374,(R Z7798 u108 108),(R u76 Z498 76)⟩,⟨(R u29 Z1508 29),(R Z5214 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R Z5725 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4729,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u36 Z1819 36),(R (R Z5331 u20 20) u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2628,Z5998,Z2628,Z2628⟩,⟨Z3645,(R Z7015 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,Z7385,(R u65 Z63 65)⟩,⟨Z1161,(R (R Z4878 u8 8) u103 103),Z1161,Z1161⟩,⟨(R (R Z2078 u100 100) u103 103),Z5476,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z2976 124),(R Z6292 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z299,Z4228,(R Z7705 u108 108),Z299⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R Z5617 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z6560,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z542 76),Z4447,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1556 29),Z5238,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z5790 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,(R Z6730 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z883,(R Z4770 u8 8),Z883,Z883⟩,⟨(R u36 Z1835 36),(R (R Z5354 u20 20) u84 84),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2752,Z6030,Z2752,Z2752⟩,⟨Z3713,(R Z7121 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3999 u8 8),(R Z7524 u108 108),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z5071,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5508,Z2156,Z2156⟩,⟨(R Z3020 u60 60),Z6384,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4270 u20 20) u84 84),Z7738,(R Z349 u103 103)⟩,⟨(R u76 Z1451 76),Z5164,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2363 109),Z5645,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),(R Z6599 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4535,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1595 93),Z5267,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z5827 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,Z6840,Z3503,Z3503⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4792 u8 8) u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1927,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1927,Z1927⟩,⟨Z2785,(R Z6098 u64 64),Z2785,Z2785⟩,⟨Z3763,Z7178,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7264 u64 64),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),(R Z4820 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5424,Z1972,Z1972⟩,⟨(R u120 Z2874 120),Z6164,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4048 u8 8),Z7578,(R u1 Z200 1)⟩,⟨Z1330,Z5095,Z1330,Z1330⟩,⟨Z2205,Z5554,Z2205,Z2205⟩,⟨(R u124 Z3082 124),Z6444,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,(R Z7776 u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z5691,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3333,(R Z6638 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z748 u16 16),Z4652,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1761 u100 100),(R (R Z5313 u20 20) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2590 49),Z5966,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,(R Z6882 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7354,(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R Z4848 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2000,Z5449,Z2000,Z2000⟩,⟨(R u113 Z2934 113),(R Z6230 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z283,Z4194,(R Z7629 u64 64),Z283⟩,⟨Z1363,Z5116,Z1363,Z1363⟩,⟨(R u36 Z2247 36),Z5589,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z502,(R Z4390 u103 103),(R (R Z7802 u64 64) u108 108),Z502⟩,⟨(R u93 Z1528 93),Z5220,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),(R Z5731 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3413,Z6678,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4753 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u36 Z1823 36),(R (R Z5335 u20 20) u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2682 49),Z6006,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,(R Z7061 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u8 8),Z7492,(R u65 Z67 65)⟩,⟨Z1187,(R Z4888 u8 8),Z1187,Z1187⟩,⟨(R u109 Z2110 109),(R Z5482 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),Z6364,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z317,Z4251,(R Z7713 u108 108),Z317⟩,⟨Z1411,Z5139,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z5623,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z6570,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4487,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),Z5245,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2520 113),Z5796,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3464,Z6755,Z3464,Z3464⟩⟩,⟨⟨(R Z905 u20 20),(R Z4775 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u36 Z1840 36),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u120 Z2763 120),Z6050,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3724,(R Z7130 u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4005 u8 8),(R Z7532 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2161 u46 46),(R Z5524 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3028 124),(R Z6399 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z380,(R (R (R Z4282 u20 20) u84 84) u103 103),Z7743,Z380⟩,⟨(R u29 Z1468 29),(R Z5170 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z5655 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3302 124),Z6606,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4550,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨(R u113 Z2553 113),Z5838,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3524,Z6848,Z3524,Z3524⟩⟩,⟨⟨Z962,(R (R (R Z4798 u8 8) u20 20) u84 84),Z962,Z962⟩,⟨Z1937,(R (R (R Z5396 u20 20) u84 84) u103 103),Z1937,Z1937⟩,⟨Z2804,Z6114,Z2804,Z2804⟩,⟨Z3769,Z7206,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R Z7291 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1096 24),(R Z4827 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1976,Z5430,Z1976,Z1976⟩,⟨(R u120 Z2883 120),Z6180,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z244,(R (R Z4127 u20 20) u84 84),(R Z7587 u64 64),Z244⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨Z2212,(R Z5560 u103 103),Z2212,Z2212⟩,⟨(R u124 Z3089 124),Z6500,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z466,Z4328,(R (R Z7781 u64 64) u108 108),Z466⟩,⟨Z1500,(R (R Z5203 u20 20) u84 84),Z1500,Z1500⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5701,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3351,(R Z6648 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z776,Z4671,Z776,Z776⟩,⟨(R u36 Z1770 36),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2604 113),Z5978,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,Z6992,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7364,(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),(R Z4857 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,(R Z5456 u103 103),Z2030,Z2030⟩,⟨Z2953,Z6244,Z2953,Z2953⟩⟩,⟨⟨Z289,Z4204,Z7693,Z289⟩,⟨Z1370,Z5121,Z1370,Z1370⟩,⟨(R u45 Z2306 45),Z5593,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z6542 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z512,Z4413,(R Z7818 u108 108),Z512⟩,⟨(R u93 Z1533 93),Z5226,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z5737,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,Z6692,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u36 Z1827 36),(R (R Z5341 u20 20) u84 84),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2713 113),Z6014,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3682,Z7086,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3987 u8 8) u20 20) u84 84),Z7497,(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),Z5059,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z5488,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z6372,Z2989,Z2989⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4259 u20 20) u84 84),(R Z7722 u64 64),(R Z325 u8 8)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5143,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2326 109),(R Z5627 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,Z6578,Z3259,Z3259⟩⟩,⟨⟨Z564,Z4520,Z564,Z564⟩,⟨(R u93 Z1580 93),Z5253,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z5802,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R Z6772 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z927,(R Z4783 u8 8),Z927,Z927⟩,⟨(R u45 Z1885 45),(R (R Z5371 u20 20) u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2772 120),Z6072,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3738,(R Z7144 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u8 8),Z7537,(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5080 u20 20) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),Z5530,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),Z6412,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4292 u20 20) u84 84),(R Z7749 u108 108),(R u80 Z388 80)⟩,⟨(R u93 Z1484 93),Z5176,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z5662,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3306,Z6612,Z3306,Z3306⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4596,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z5846,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3550,Z6854,Z3550,Z3550⟩⟩,⟨⟨(R Z984 u84 84),(R Z4802 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1946 u46 46),(R (R Z5402 u20 20) u84 84),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2817 120),Z6130,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3793,Z7218,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7314,(R u65 Z22 65)⟩,⟨(R u24 Z1107 24),(R Z4833 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1984,(R Z5435 u103 103),Z1984,Z1984⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6198,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z264,(R Z4159 u103 103),Z7602,Z264⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z5567,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6512,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4340 u103 103),(R Z7790 u64 64),(R u76 Z488 76)⟩,⟨(R u29 Z1504 29),Z5209,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),Z5719,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4687,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5326 u20 20) u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z5990,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,Z7001,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R Z7376 u64 64),(R u1 Z43 1)⟩,⟨(R u24 Z1152 24),(R Z4874 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u36 Z2041 36),Z5462,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2968 u60 60),(R Z6268 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z293,Z4220,(R Z7698 u108 108),Z293⟩,⟨Z1383,Z5127,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z5601,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,Z6550,Z3202,Z3202⟩⟩,⟨⟨Z530,Z4428,(R (R Z7826 u64 64) u108 108),Z530⟩,⟨Z1552,Z5230,Z1552,Z1552⟩,⟨(R u113 Z2509 113),Z5745,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R Z6712 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4766 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u36 Z1831 36),(R (R Z5347 u20 20) u84 84),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2734,Z6024,Z2734,Z2734⟩,⟨Z3707,Z7091,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3994 u8 8),Z7514,(R u1 Z91 1)⟩,⟨(R u24 Z1203 24),Z5064,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2146,Z5494,Z2146,Z2146⟩,⟨Z3011,Z6378,Z3011,Z3011⟩⟩,⟨⟨Z340,(R (R Z4263 u20 20) u84 84),(R Z7734 u108 108),Z340⟩,⟨(R u124 Z1443 124),Z5158,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2358 109),Z5636,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3291 124),Z6586,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4525,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1591 93),Z5261,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z5821 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R Z6805 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4787 u8 8) u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5384 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),Z6080,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3758,(R Z7154 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u8 8),Z7541,(R u65 Z129 65)⟩,⟨Z1311,(R (R Z5086 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2189,Z5535,Z2189,Z2189⟩,⟨Z3037,Z6420,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4296 u20 20) u84 84),(R Z7758 u64 64),(R u80 Z397 80)⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z5678,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3318,Z6624,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z708 80),(R Z4621 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5293,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z5862,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3564,(R Z6862 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1042,(R Z4811 u8 8),Z1042,Z1042⟩,⟨Z1956,(R (R Z5410 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2828,Z6140,Z2828,Z2828⟩,⟨Z3810,Z7239,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,Z7257,(R u1 Z7 1)⟩,⟨(R u93 Z1070 93),(R Z4817 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,Z5420,Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z6150,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4042 u8 8),(R Z7549 u108 108),(R u76 Z178 76)⟩,⟨Z1327,Z5091,Z1327,Z1327⟩,⟨Z2199,(R Z5551 u103 103),Z2199,Z2199⟩,⟨Z3051,Z6432,Z3051,Z3051⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4311 u20 20) u84 84),Z7770,(R u1 Z415 1)⟩,⟨(R u93 Z1493 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z5686 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z6632 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z745 u16 16),(R Z4641 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z5960,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,(R Z6873 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7346 u108 108),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z4841 u8 8) u103 103),Z1140,Z1140⟩,⟨Z1996,Z5443,Z1996,Z1996⟩,⟨(R u49 Z2902 49),Z6214,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z277,Z4187,(R Z7614 u108 108),Z277⟩,⟨Z1358,Z5113,Z1358,Z1358⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6531 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4379,(R Z7799 u108 108),(R u76 Z499 76)⟩,⟨(R u29 Z1509 29),Z5215,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),(R Z5726 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3384,Z6668,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4731,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u36 Z1820 36),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6000,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3652,(R Z7016 u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,Z7386,(R u65 Z64 65)⟩,⟨Z1164,(R (R Z4881 u8 8) u103 103),Z1164,Z1164⟩,⟨Z2083,Z5479,Z2083,Z2083⟩,⟨Z2978,Z6350,Z2978,Z2978⟩⟩,⟨⟨Z300,Z4231,Z7706,Z300⟩,⟨Z1408,Z5133,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z5618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z6566 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z544 76),Z4449,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1557 29),(R Z5239 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z5791 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z6735,Z3460,Z3460⟩⟩,⟨⟨Z900,(R Z4771 u8 8),Z900,Z900⟩,⟨(R u36 Z1836 36),(R (R (R Z5355 u20 20) u84 84) u103 103),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2754,Z6034,Z2754,Z2754⟩,⟨Z3716,(R Z7127 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4000 u8 8),Z7525,(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),Z5072,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u46 46),Z5516,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3021 u60 60),Z6386,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4271 u20 20) u84 84),(R Z7740 u64 64),(R Z350 u103 103)⟩,⟨(R u124 Z1452 124),(R Z5165 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2364 109),Z5646,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3298 120),(R Z6600 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4545,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R Z5277 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z5830 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z6841 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4793 u8 8) u20 20) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1928,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1928,Z1928⟩,⟨Z2787,(R Z6099 u64 64),Z2787,Z2787⟩,⟨Z3764,Z7179,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R Z7265 u108 108),(R u1 Z14 1)⟩,⟨(R u93 Z1083 93),(R Z4824 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5425,Z1973,Z1973⟩,⟨(R u120 Z2877 120),(R Z6168 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4121,Z7579,(R u1 Z201 1)⟩,⟨Z1341,Z5096,Z1341,Z1341⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R Z6447 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,Z4317,(R Z7777 u108 108),Z455⟩,⟨(R u93 Z1497 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z5692,Z2435,Z2435⟩,⟨Z3335,(R Z6640 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z750,Z4656,Z750,Z750⟩,⟨(R Z1762 u100 100),(R (R Z5314 u20 20) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2591 49),Z5968,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,Z6951,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7355 u108 108),Z35⟩,⟨(R Z1144 u88 88),(R Z4850 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z5452,Z2001,Z2001⟩,⟨Z2942,(R Z6232 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z285,Z4196,Z7688,Z285⟩,⟨Z1364,Z5118,Z1364,Z1364⟩,⟨(R u36 Z2253 36),(R Z5590 u103 103),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z503,(R Z4392 u103 103),(R Z7807 u64 64),Z503⟩,⟨(R u93 Z1530 93),Z5221,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2501 49),Z5732,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3417,Z6680,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4754 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u36 Z1824 36),(R (R Z5338 u20 20) u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2687 49),Z6008,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3674,Z7066,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u8 8),Z7493,(R u65 Z68 65)⟩,⟨Z1193,(R Z4903 u8 8),Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R Z5483 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),Z6366,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z318,(R (R Z4254 u20 20) u84 84),(R Z7714 u108 108),Z318⟩,⟨Z1412,(R Z5140 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z6572,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4491,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5246,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z5797,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R Z6757 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4776 u8 8) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z5366 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2764 120),Z6062,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3733,(R Z7136 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u8 8),Z7533,(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z5525,Z2182,Z2182⟩,⟨(R u124 Z3029 124),(R Z6400 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7744,(R u80 Z381 80)⟩,⟨(R u29 Z1472 29),(R Z5171 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),Z5656,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u124 Z3303 124),Z6608,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4552,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5284,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z5841,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3545,(R Z6849 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z979,(R Z4799 u8 8),Z979,Z979⟩,⟨Z1940,(R (R Z5397 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2807,Z6118,Z2807,Z2807⟩,⟨Z3771,Z7207,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,Z7311,(R u65 Z19 65)⟩,⟨(R u24 Z1098 24),(R Z4829 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1978,Z5431,Z1978,Z1978⟩,⟨(R u120 Z2887 120),Z6184,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z247,(R (R Z4128 u20 20) u84 84),(R Z7590 u108 108),Z247⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨Z2229,(R Z5561 u103 103),Z2229,Z2229⟩,⟨(R u124 Z3091 124),Z6504,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z477,Z4334,Z7784,Z477⟩,⟨(R u29 Z1501 29),(R (R Z5206 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5707,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3352,(R (R Z6650 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4672,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u36 Z1772 36),(R (R Z5320 u20 20) u84 84),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2605 113),Z5980,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7367,(R u1 Z40 1)⟩,⟨Z1148,(R Z4858 u8 8),Z1148,Z1148⟩,⟨(R u36 Z2031 36),Z5457,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2963,Z6252,Z2963,Z2963⟩⟩,⟨⟨Z290,Z4210,Z7695,Z290⟩,⟨Z1376,Z5122,Z1376,Z1376⟩,⟨(R u45 Z2307 45),Z5596,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6544 u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z524,Z4414,(R Z7819 u108 108),Z524⟩,⟨(R u93 Z1534 93),(R Z5227 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z5738,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3428,Z6696,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u36 Z1828 36),(R (R Z5343 u20 20) u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2714 113),Z6016,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,Z7087,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3988 u8 8) u20 20) u84 84),(R Z7500 u64 64),Z88⟩,⟨(R Z1198 u88 88),Z5060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z5489,Z2133,Z2133⟩,⟨Z2991,(R Z6374 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z329,(R (R Z4260 u20 20) u84 84),(R Z7726 u64 64),Z329⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5146,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2328 109),(R Z5630 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z6580,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z593 76),(R Z4521 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1581 93),Z5256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z5810,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z6778 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z928,(R (R (R Z4784 u8 8) u20 20) u84 84),Z928,Z928⟩,⟨(R u45 Z1886 45),(R (R Z5372 u20 20) u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2773 120),(R Z6074 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3739,(R Z7145 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4019 u8 8) u103 103),(R Z7538 u64 64),(R u65 Z126 65)⟩,⟨Z1304,(R (R Z5081 u20 20) u84 84),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z5531,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),Z6414,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4293 u20 20) u84 84),(R Z7750 u108 108),(R u80 Z390 80)⟩,⟨(R u93 Z1485 93),Z5177,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R Z5672 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6614,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4599,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z5852,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,(R Z6855 u64 64),Z3555,Z3555⟩⟩,⟨⟨(R Z985 u84 84),(R Z4804 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1948 u46 46),(R (R Z5403 u20 20) u84 84),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2818 120),Z6134,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3794,(R Z7220 u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3855,Z7318,(R u65 Z23 65)⟩,⟨(R u24 Z1108 24),(R Z4836 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1987,Z5436,Z1987,Z1987⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6200,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z265,Z4163,(R Z7604 u64 64),Z265⟩,⟨Z1354,(R Z5107 u103 103),Z1354,Z1354⟩,⟨(R Z2237 u108 108),Z5570,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3100 124),Z6514,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4341,(R Z7793 u64 64),(R u76 Z489 76)⟩,⟨(R u29 Z1505 29),Z5210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z5720,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4691,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5327 u20 20) u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z5992,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3619,(R Z7002 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7377 u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),(R Z4875 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u120 Z2070 120),Z5463,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2970 u60 60),Z6272,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z294,(R Z4223 u103 103),Z7702,Z294⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z5603,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z6552,Z3205,Z3205⟩⟩,⟨⟨Z531,(R Z4440 u103 103),(R (R Z7829 u64 64) u108 108),Z531⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z5746,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z6721,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4767 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1832 36),(R (R Z5350 u20 20) u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2742,(R Z6026 u64 64),Z2742,Z2742⟩,⟨Z3708,(R Z7100 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3995 u8 8),(R Z7515 u108 108),(R u1 Z92 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5065 u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2150,Z5497,Z2150,Z2150⟩,⟨Z3012,Z6380,Z3012,Z3012⟩⟩,⟨⟨Z343,(R (R Z4266 u20 20) u84 84),Z7735,Z343⟩,⟨(R u76 Z1445 76),Z5159,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2360 109),Z5637,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3292 120),Z6588,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4527,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1592 93),Z5262,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z5822 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z6817 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4788 u8 8) u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1917 109),(R (R Z5385 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z6082,Z2777,Z2777⟩,⟨Z3759,(R Z7156 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4027 u8 8),Z7543,(R u65 Z130 65)⟩,⟨Z1317,(R (R Z5087 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2192,Z5536,Z2192,Z2192⟩,⟨Z3038,(R Z6424 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4306 u20 20) u84 84),(R Z7762 u64 64),(R Z402 u88 88)⟩,⟨(R u93 Z1489 93),Z5185,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z5679,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,(R Z6626 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z4623 u103 103),Z722,Z722⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z5868,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,(R Z6863 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4812 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R (R Z5411 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2831,(R Z6142 u108 108),Z2831,Z2831⟩,⟨Z3811,Z7248,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3821,(R Z7258 u108 108),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z5422,Z1969,Z1969⟩,⟨(R u120 Z2871 120),Z6154,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4043 u8 8),(R Z7550 u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨Z1328,Z5093,Z1328,Z1328⟩,⟨Z2203,Z5552,Z2203,Z2203⟩,⟨(R u124 Z3079 124),Z6434,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4312 u20 20) u84 84),Z7771,(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5687,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,(R Z6634 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z746 u16 16),(R Z4643 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1759 u100 100),Z5306,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2588 49),Z5962,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3581,(R Z6877 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7351,(R u65 Z29 65)⟩,⟨Z1141,(R Z4842 u8 8),Z1141,Z1141⟩,⟨Z1998,(R Z5446 u103 103),Z1998,Z1998⟩,⟨(R u49 Z2907 49),Z6224,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z281,(R (R Z4190 u20 20) u84 84),(R (R Z7617 u64 64) u108 108),Z281⟩,⟨Z1359,Z5114,Z1359,Z1359⟩,⟨Z2243,Z5580,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6532 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z500 76),Z4380,(R Z7800 u108 108),(R u76 Z500 76)⟩,⟨(R u29 Z1510 29),Z5216,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2494 49),(R Z5727 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3385,(R Z6672 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4751 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u36 Z1821 36),(R (R Z5333 u20 20) u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6002 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3665,(R (R Z7021 u64 64) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3942 u103 103),(R Z7394 u64 64),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z4882 u8 8) u103 103),Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z5480,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z6360,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z314,Z4247,(R Z7711 u64 64),Z314⟩,⟨Z1409,Z5136,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z5619,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6567 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z545 76),Z4463,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),Z5240,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z5794 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,(R Z6747 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z901,(R Z4772 u8 8),Z901,Z901⟩,⟨(R u36 Z1837 36),(R (R Z5357 u20 20) u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2757 u56 56),Z6046,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3719,Z7128,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4002 u8 8),(R Z7530 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u46 46),Z5521,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3023 u60 60),Z6392,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4278 u20 20) u84 84),(R Z7741 u108 108),(R Z351 u103 103)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5166 u103 103),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u109 Z2365 109),Z5652,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3299 120),(R Z6602 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5278,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z5831 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z6842,Z3506,Z3506⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4794 u8 8) u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1934,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1934,Z1934⟩,⟨Z2801,(R Z6100 u64 64),Z2801,Z2801⟩,⟨Z3765,Z7180,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7272 u108 108),(R u1 Z15 1)⟩,⟨(R u93 Z1088 93),(R Z4825 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1974,Z5426,Z1974,Z1974⟩,⟨(R u120 Z2878 120),Z6172,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4123,(R Z7581 u108 108),(R u1 Z207 1)⟩,⟨Z1342,Z5097,Z1342,Z1342⟩,⟨Z2210,Z5558,Z2210,Z2210⟩,⟨(R u124 Z3085 124),(R Z6448 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z459,Z4318,(R Z7778 u108 108),Z459⟩,⟨(R u93 Z1498 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5693,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3337,(R Z6643 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z755 80),Z4667,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1763,(R (R Z5315 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z5974,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z6982,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7361 u64 64),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R (R Z4851 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2002,Z5453,Z2002,Z2002⟩,⟨Z2946,Z6238,Z2946,Z2946⟩⟩,⟨⟨Z286,Z4197,Z7689,Z286⟩,⟨Z1368,(R Z5119 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z5591,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6538,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z504,Z4395,(R Z7814 u64 64),Z504⟩,⟨(R u93 Z1531 93),Z5223,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z5733,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3422,(R Z6687 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4755 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u36 Z1825 36),(R (R Z5339 u20 20) u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2693 49),Z6010,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3675,(R Z7067 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3985 u8 8) u20 20) u84 84),(R Z7494 u108 108),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R (R Z5057 u20 20) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5486 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),Z6368,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z320,(R (R Z4256 u20 20) u84 84),(R Z7716 u108 108),Z320⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z5625 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R Z6574 u108 108),Z3237,Z3237⟩⟩,⟨⟨Z550,Z4507,Z550,Z550⟩,⟨(R u29 Z1568 29),Z5249,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z5800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z6758,Z3467,Z3467⟩⟩,⟨⟨(R Z907 u20 20),(R Z4777 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1879 45),(R (R Z5367 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,Z6066,Z2770,Z2770⟩,⟨Z3735,(R Z7138 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4007 u8 8),Z7535,(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),Z5526,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3030 124),Z6408,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4286 u20 20) u84 84),(R Z7747 u64 64),(R u80 Z384 80)⟩,⟨(R u29 Z1476 29),Z5172,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3304 120),Z6610,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z5842,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3546,Z6850,Z3546,Z3546⟩⟩,⟨⟨Z980,(R Z4800 u8 8),Z980,Z980⟩,⟨Z1943,(R (R Z5398 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z6120,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3773,(R Z7208 u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,Z7312,(R u65 Z20 65)⟩,⟨(R u24 Z1099 24),(R (R Z4830 u8 8) u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1981,Z5432,Z1981,Z1981⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6192,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z255,Z4135,(R Z7596 u64 64),Z255⟩,⟨Z1350,Z5103,Z1350,Z1350⟩,⟨Z2232,(R Z5565 u103 103),Z2232,Z2232⟩,⟨(R u124 Z3093 124),(R Z6506 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z478,Z4336,Z7785,Z478⟩,⟨(R u29 Z1502 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z5717 u103 103),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3353,(R (R Z6651 u64 64) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z805 80),Z4675,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1791,(R (R Z5322 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2612 113),Z5986,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z6994 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7369 u64 64),(R u1 Z41 1)⟩,⟨(R u24 Z1149 24),(R (R Z4868 u8 8) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2032,Z5458,Z2032,Z2032⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨Z291,Z4211,(R Z7696 u64 64),Z291⟩,⟨Z1380,Z5125,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u46 46),Z5599,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6546,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z525,Z4415,(R Z7821 u108 108),Z525⟩,⟨(R u93 Z1535 93),Z5228,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z5741,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,(R Z6700 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4760 u8 8) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u36 Z1829 36),(R (R (R Z5344 u20 20) u84 84) u103 103),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2719 113),Z6018,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,(R Z7088 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3991 u8 8),Z7512,(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),Z5061,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z5492,Z2136,Z2136⟩,⟨Z2997,(R Z6375 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z332,(R (R Z4261 u20 20) u84 84),(R Z7729 u64 64),Z332⟩,⟨Z1440,Z5147,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R Z5631 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z6582,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4523 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1583 93),Z5259,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z5816,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,Z6797,Z3493,Z3493⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4785 u8 8) u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1894,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1894,Z1894⟩,⟨(R u120 Z2774 120),(R Z6076 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3741,(R Z7151 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4020 u8 8) u103 103),(R Z7539 u108 108),(R u65 Z127 65)⟩,⟨Z1307,(R (R Z5082 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2187,Z5533,Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z6416,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z392,(R (R Z4294 u20 20) u84 84),(R Z7752 u108 108),Z392⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5673,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6616,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4615,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5291 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z5855,Z2574,Z2574⟩,⟨Z3559,(R Z6856 u108 108),Z3559,Z3559⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4805 u8 8) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1950 u46 46),(R (R Z5406 u20 20) u84 84),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2820 120),Z6136,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3795,Z7221,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,Z7323,(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),(R Z4837 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1989,Z5438,Z1989,Z1989⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6206 u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z267,Z4167,(R Z7605 u108 108),Z267⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5571,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6520,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4343,(R Z7795 u64 64),(R u76 Z496 76)⟩,⟨(R u29 Z1506 29),Z5211,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z5723,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,Z6658,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4703,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1815 u100 100),(R (R Z5328 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),Z5994,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R Z7008 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7381 u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),(R (R Z4876 u8 8) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 Z2072 120),(R Z5473 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2973 124),Z6280,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z295,(R Z4224 u103 103),Z7703,Z295⟩,⟨Z1395,(R Z5130 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z5606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z6554,Z3206,Z3206⟩⟩,⟨⟨(R Z536 u12 12),Z4441,(R (R Z7831 u64 64) u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),Z5234,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z5752,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z6724 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4768 u8 8) u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1833 36),(R (R Z5351 u20 20) u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2743,(R Z6027 u64 64),Z2743,Z2743⟩,⟨Z3710,(R Z7106 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3996 u8 8),Z7522,(R u1 Z99 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5066,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2151,Z5498,Z2151,Z2151⟩,⟨Z3016,Z6382,Z3016,Z3016⟩⟩,⟨⟨Z347,(R (R Z4267 u20 20) u84 84),Z7736,Z347⟩,⟨(R u124 Z1446 124),Z5160,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2361 109),Z5638,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6592,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4528,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z5823 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R Z6838 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z934,(R (R (R Z4790 u8 8) u20 20) u84 84),Z934,Z934⟩,⟨(R Z1920 u103 103),(R (R Z5388 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z6084,Z2778,Z2778⟩,⟨Z3761,(R (R Z7157 u64 64) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u8 8),Z7544,Z141⟩,⟨Z1321,Z5088,Z1321,Z1321⟩,⟨Z2193,Z5537,Z2193,Z2193⟩,⟨Z3042,Z6426,Z3042,Z3042⟩⟩,⟨⟨Z406,(R (R Z4307 u20 20) u84 84),(R Z7765 u64 64),Z406⟩,⟨(R u93 Z1490 93),Z5186,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z5680 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,(R Z6627 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z724,(R Z4624 u103 103),Z724,Z724⟩,⟨(R u36 Z1723 36),Z5297,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2578 49),Z5954,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3568,(R Z6867 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4813 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1962,(R (R Z5417 u20 20) u84 84),Z1962,Z1962⟩,⟨(R Z2839 u103 103),(R Z6144 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3813,(R Z7250 u108 108),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z7259,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4819 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R Z5423 u103 103),Z1971,Z1971⟩,⟨(R u120 Z2872 120),Z6156,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4047 u8 8),(R (R Z7551 u64 64) u108 108),(R u1 Z195 1)⟩,⟨Z1329,(R Z5094 u103 103),Z1329,Z1329⟩,⟨Z2204,Z5553,Z2204,Z2204⟩,⟨(R u124 Z3080 124),Z6436,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4314,(R Z7775 u64 64),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z5688,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3331,(R Z6636 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z747 u16 16),Z4651,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u100 100),Z5312,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2589 49),Z5964,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3582,(R Z6880 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7352 u64 64),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R Z4847 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1999,Z5447,Z1999,Z1999⟩,⟨(R u113 Z2921 113),Z6228,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z282,(R (R Z4191 u20 20) u84 84),Z7620,Z282⟩,⟨Z1360,Z5115,Z1360,Z1360⟩,⟨(R u36 Z2244 36),Z5586,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6533,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z501 76),Z4388,(R Z7801 u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z5730 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3390,Z6674,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z818 80),(R (R (R Z4752 u8 8) u20 20) u84 84),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u36 Z1822 36),(R (R Z5334 u20 20) u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6004 u108 108),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3668,Z7059,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u8 8),Z7490,(R u65 Z66 65)⟩,⟨Z1186,(R Z4887 u8 8),Z1186,Z1186⟩,⟨Z2107,(R Z5481 u103 103),Z2107,Z2107⟩,⟨(R u124 Z2984 124),Z6362,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z315,Z4250,(R Z7712 u108 108),Z315⟩,⟨Z1410,Z5137,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z5620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),(R Z6568 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4472,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z5795 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z6754,Z3463,Z3463⟩⟩,⟨⟨(R Z904 u20 20),(R Z4773 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u36 Z1838 36),(R (R Z5358 u20 20) u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u120 Z2762 120),Z6048,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3722,Z7129,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4003 u8 8),Z7531,(R u1 Z104 1)⟩,⟨Z1278,(R (R Z5074 u20 20) u84 84),Z1278,Z1278⟩,⟨(R Z2159 u46 46),Z5523,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3026 124),(R Z6398 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4280 u20 20) u84 84),Z7742,(R Z352 u103 103)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5167 u103 103),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2382,Z5654,Z2382,Z2382⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6604 u108 108),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4547,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u88 88),Z5280,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z5837 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,(R Z6847 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4797 u8 8) u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1936,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1936,Z1936⟩,⟨Z2802,Z6108,Z2802,Z2802⟩,⟨Z3767,Z7182,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3842,(R (R Z7277 u64 64) u108 108),(R u1 Z16 1)⟩,⟨Z1095,(R Z4826 u8 8),Z1095,Z1095⟩,⟨Z1975,Z5429,Z1975,Z1975⟩,⟨(R u120 Z2880 120),Z6178,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4126 u20 20) u84 84),Z7582,(R u65 Z221 65)⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨Z2211,(R Z5559 u103 103),Z2211,Z2211⟩,⟨(R u124 Z3087 124),Z6496,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z465,Z4325,(R Z7779 u108 108),Z465⟩,⟨(R u93 Z1499 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5696,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3339,(R Z6644 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z758 80),Z4669,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1765,(R (R Z5318 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z5976,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,(R Z6991 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7363 u108 108),(R u1 Z38 1)⟩,⟨Z1146,(R Z4852 u8 8),Z1146,Z1146⟩,⟨Z2003,Z5455,Z2003,Z2003⟩,⟨Z2952,Z6240,Z2952,Z2952⟩⟩,⟨⟨Z287,Z4199,(R Z7690 u108 108),Z287⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨(R u45 Z2303 45),Z5592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6540,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z510,Z4402,(R Z7816 u64 64),Z510⟩,⟨(R u93 Z1532 93),Z5224,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2504 49),Z5736,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3424,(R Z6688 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z827 80),(R Z4756 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u36 Z1826 36),(R (R Z5340 u20 20) u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,Z7082,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3986 u8 8) u20 20) u84 84),Z7495,(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),Z5058,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5487 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),Z6370,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4258 u20 20) u84 84),(R (R Z7717 u64 64) u108 108),(R Z323 u8 8)⟩,⟨Z1414,Z5142,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z5626 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z6576 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z557,Z4519,Z557,Z557⟩,⟨(R u29 Z1569 29),(R Z5250 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z5801,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z6770,Z3488,Z3488⟩⟩,⟨⟨Z926,(R Z4782 u8 8),Z926,Z926⟩,⟨(R u45 Z1880 45),(R (R Z5368 u20 20) u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2771 120),Z6070,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3737,Z7143,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4015 u8 8),Z7536,(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),Z5527,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3031 124),Z6410,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z386,(R (R Z4287 u20 20) u84 84),(R Z7748 u108 108),Z386⟩,⟨(R u29 Z1483 29),Z5173,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z5661,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3305 120),Z6611,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z671,Z4595,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z5845,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,Z6853,Z3547,Z3547⟩⟩,⟨⟨(R Z983 u84 84),(R Z4801 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1945 u46 46),(R (R Z5401 u20 20) u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2815 120),Z6128,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3774,Z7217,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,(R Z7313 u108 108),(R u65 Z21 65)⟩,⟨Z1105,(R Z4831 u8 8),Z1105,Z1105⟩,⟨Z1983,Z5434,Z1983,Z1983⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6196,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z256,Z4146,(R Z7598 u108 108),Z256⟩,⟨Z1352,Z5104,Z1352,Z1352⟩,⟨Z2235,Z5566,Z2235,Z2235⟩,⟨(R u124 Z3096 124),(R Z6508 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4338 u103 103),(R Z7786 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z5718,Z2469,Z2469⟩,⟨Z3357,(R (R Z6652 u64 64) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z806 80),Z4676,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5325 u20 20) u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z5988,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z6995,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7370 u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1151 24),(R Z4869 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u36 Z2035 36),Z5459,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2967 u60 60),(R Z6266 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z292,Z4219,Z7697,Z292⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R Z5600 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3183 u46 46),Z6548,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z529,Z4427,(R (R Z7822 u64 64) u108 108),Z529⟩,⟨(R u93 Z1536 93),Z5229,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z5742,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R Z6711 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4761 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1830 36),(R (R Z5345 u20 20) u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2731,Z6020,Z2731,Z2731⟩,⟨Z3699,Z7089,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3992 u8 8),Z7513,(R u1 Z90 1)⟩,⟨Z1200,Z5062,Z1200,Z1200⟩,⟨Z2139,Z5493,Z2139,Z2139⟩,⟨Z2999,(R Z6376 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z334,(R (R Z4262 u20 20) u84 84),Z7733,Z334⟩,⟨(R u76 Z1442 76),(R Z5157 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2357 109),Z5633,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z6584,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4524 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5260 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z5818 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z6798,Z3495,Z3495⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4786 u8 8) u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z5383 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2775 120),Z6078,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3756,(R Z7152 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u8 8),Z7540,(R u65 Z128 65)⟩,⟨Z1310,(R (R Z5083 u20 20) u84 84),Z1310,Z1310⟩,⟨(R Z2188 u108 108),(R Z5534 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),Z6418,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4295 u20 20) u84 84),(R (R Z7753 u64 64) u108 108),(R u80 Z394 80)⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2396 45),Z5675,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3317,Z6620,Z3317,Z3317⟩⟩,⟨⟨(R Z696 u46 46),Z4619,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5292,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z5856,Z2575,Z2575⟩,⟨Z3563,Z6857,Z3563,Z3563⟩⟩,⟨⟨Z988,(R Z4806 u8 8),Z988,Z988⟩,⟨Z1951,(R (R Z5407 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u120 Z2822 120),Z6138,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3800,Z7238,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7343,(R u65 Z25 65)⟩,⟨Z1114,(R Z4838 u8 8),Z1114,Z1114⟩,⟨Z1990,Z5441,Z1990,Z1990⟩,⟨Z2893,(R Z6208 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R Z270 u8 8),Z4171,(R Z7611 u64 64),(R Z270 u8 8)⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨(R Z2239 u108 108),Z5572,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6524,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4347,(R Z7797 u108 108),(R u76 Z497 76)⟩,⟨(R u29 Z1507 29),Z5213,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2481 80),Z5724,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z812 80),Z4707,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1817 u103 103),(R (R Z5329 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R Z7009 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3910 u20 20) u84 84),(R (R Z7382 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),(R (R Z4877 u8 8) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 Z2076 120),Z5474,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2975 124),Z6288,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z297,Z4227,(R Z7704 u64 64),Z297⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z5607,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,Z6556,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z541 76),Z4443,(R Z7847 u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1555 29),Z5236,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R Z5789 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,Z6725,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4769 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1834 36),(R (R Z5352 u20 20) u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2751,(R Z6028 u64 64),Z2751,Z2751⟩,⟨Z3712,Z7118,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3997 u8 8),Z7523,(R u1 Z100 1)⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨Z2152,Z5502,Z2152,Z2152⟩,⟨Z3018,Z6383,Z3018,Z3018⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4269 u20 20) u84 84),Z7737,(R Z348 u103 103)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5163,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u109 Z2362 109),Z5641,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3296 124),Z6596,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4531,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1594 93),Z5266,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z5826 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z6839,Z3501,Z3501⟩⟩,⟨⟨Z936,(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),Z936,Z936⟩,⟨Z1924,(R (R Z5389 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2780,Z6086,Z2780,Z2780⟩,⟨Z3762,Z7163,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4031 u8 8),(R Z7545 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1322,Z5089,Z1322,Z1322⟩,⟨Z2197,Z5540,Z2197,Z2197⟩,⟨Z3043,Z6428,Z3043,Z3043⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4308 u20 20) u84 84),(R Z7767 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5192,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z5681 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3321,(R Z6628 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z741,(R Z4627 u103 103),Z741,Z741⟩,⟨Z1737,Z5298,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z5956,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3569,(R (R Z6868 u64 64) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4814 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1963,Z5418,Z1963,Z1963⟩,⟨(R u120 Z2867 120),Z6146,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3814,Z7251,Z3814,Z3814⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31810 ok31810)
