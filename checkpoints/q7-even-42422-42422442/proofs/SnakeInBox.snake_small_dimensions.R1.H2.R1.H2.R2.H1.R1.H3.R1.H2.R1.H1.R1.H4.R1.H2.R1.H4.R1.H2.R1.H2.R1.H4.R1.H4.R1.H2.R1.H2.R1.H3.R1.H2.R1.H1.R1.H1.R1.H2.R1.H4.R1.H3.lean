import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 792723704303091732) (lf 57349)) (node (lf 810742502000967812) (lf 963886881576763476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028280) (lf 1008906378532012072) (lf 175926223028280) (lf 175926223028280)) (node (lf 843811) (lf 828752501791981604) (lf 843811) (lf 843811))) (node (node (lf 1122313) (lf 3260741) (lf 9002758795676143108132) (lf 1122313)) (node (lf 130304812884133) (lf 9371810759746200797200) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899512329) (lf 1144009971320078382) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 1130512371275055172) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 3383707) (lf 1044936280431722552) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 116559910174766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 9298113886230101524552) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 7231871349203642138632) (lf 1941713) (lf 1941713))) (node (node (lf 12282224791) (lf 89620801191966) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897460) (lf 1008893184392364062) (lf 105565532897460) (lf 105565532897460)) (node (lf 712789) (lf 1130512367516958732) (lf 712789) (lf 712789)) (node (lf 974965) (lf 9002839847275296391180) (lf 974965) (lf 974965)))) (node (node (node (lf 1335435) (lf 3326231) (lf 8707691946493453205524) (lf 1335435)) (node (lf 127005338427527) (lf 117657408552976) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 1008918473160097832) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 828753601303609382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3211601) (lf 8781478931584518651940) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 9371909838938003128336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 9298077846437966217268) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 59930162339885) (lf 1071965573368102982) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 114908697059469) (lf 89619861979152) (lf 1108013063494090856) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 1135024762163740750) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 9002839845076273135624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376969) (lf 116561319460904) (lf 12416376969) (lf 12416376969)) (node (lf 1564843) (lf 9297969747952281223198) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 792716007318929422) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 7674584207470803320854) (lf 10000343173)) (node (lf 57728185999369) (lf 900799095143464976) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377182341) (lf 7379508371979579588652) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 138001058758712) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3539297) (lf 8781695104366632828964) (lf 112709673787531)) (node (lf 8781505959783715651726) (lf 139648580960286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 963870381587415094) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027202705) (lf 12214362166) (lf 9002947957855609290808) (lf 14027202705)) (node (lf 135802102669491) (lf 13422411848) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1130484879457419272) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8559928838321111941132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 9298077834343338311710) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1130494775867523092) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 7305658328797149446158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 9002839852772854530070) (lf 2617368583)) (node (lf 24741897609229) (lf 9297942718657935556624) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 138005219508342) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863553039) (lf 3285391) (lf 8781478932684030279718) (lf 43433863553039)) (node (lf 7717953587) (lf 100067101294636) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132620) (lf 9371900858127027437632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 9002641686692668473352) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283283) (lf 14227767363) (lf 9076843027138708570180) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 17046683726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 1130531058946473992) (lf 7986667543) (lf 7986667543)) (node (lf 65428660084791) (lf 9002749775282748817420) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 900815587817930792) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 738675561106538518) (lf 8523604047) (lf 8523604047)) (node (lf 3285391) (lf 8560117990604973473806) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3375377) (lf 7674584206371291693076) (lf 548871)) (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 954868679756480552) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885))) (node (node (lf 9740061023700435124228) (lf 3211591) (lf 891809494249029668) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 8265042144118633463824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 7822239241346715402292) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1130531062973005892) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3506559) (lf 1107986675215024184) (lf 1187857)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 954875276826361932) (lf 53331750395921) (lf 53331750395921)) (node (lf 1908913) (lf 828759097586679816) (lf 1908913) (lf 1908913))) (node (node (lf 14429905047) (lf 1008895937332641822) (lf 14429905047) (lf 14429905047)) (node (lf 499739) (lf 8264916051025648255006) (lf 499739) (lf 499739)) (node (lf 6510256201) (lf 1062934733606715404) (lf 6510256201) (lf 6510256201)) (node (lf 958569) (lf 9003056020057410568204) (lf 958569) (lf 958569)))) (node (node (node (lf 1089541) (lf 3490079) (lf 8560172037099036901396) (lf 1089541)) (node (lf 1035923583015338118) (lf 711647908646338576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 117653516173352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3211609) (lf 7674728330355460833316) (lf 11476770955)) (node (lf 105015240155303) (lf 94568603549726) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249747592) (lf 1144013269854961716) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 1044949473161969744) (lf 16980484331) (lf 16980484331))) (node (node (lf 11879456911) (lf 10603749406) (lf 7305793459875714990136) (lf 11879456911)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1144052852273938510) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 7674737322161552801800) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515657) (lf 139646432993320) (lf 1515657) (lf 1515657)) (node (lf 1466523) (lf 9371765731446508404766) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1130517865209397262) (lf 1827019) (lf 1827019)) (node (lf 16980549869) (lf 9076473702282449567758) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 792724803948953622) (lf 11074117765)) (node (lf 1400875) (lf 963849490866176016) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 8264961094718503436332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 138001998282822) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3309923) (lf 9003083054849314373668) (lf 112711552868493)) (node (lf 97318524526737) (lf 12214255656) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871749) (lf 900825483825446976) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1108015258624950299) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 13423108168) (lf 9076843020541638803512) (lf 5570224147)) (node (lf 135802102669479) (lf 138551887888456) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 747682759421771784) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513849524) (lf 8559955859918876213260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1144001175227056158) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 2089185) (lf 9076545759876487626766) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 8560181045397803286550) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 7822230214356251344912) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1130512370469748792) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3424633) (lf 8560181054193896308774) (lf 43432789794823)) (node (lf 12282388627) (lf 11543363628) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 918844280381472840) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960233) (lf 6789041405042750504968) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283269) (lf 14362001475) (lf 8707800060372300988486) (lf 117110136283269)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 9002758782482003574796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 109956397858851) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 1135002771930857512) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 138000521674774) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 9002893891570336563214) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 8560036929110215540756) (lf 1204357)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581233) (lf 109956397858856) (lf 1581233) (lf 1581233)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152083120300038) (lf 3342663) (lf 1071953479344177188) (lf 9740205152083120300038)) (node (lf 1433647) (lf 9298077826646756917264) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 864790089736650804) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1130537660042870852) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 9664225296) (lf 936857585956028486) (lf 44531361882121)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632502292496) (lf 8265096220299510841420) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986913395) (lf 1044931879700856840) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 95668450738216) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 7527055295275178770462) (lf 417835) (lf 417835)) (node (lf 1549291054145634376) (lf 1130537656284774412) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1693418338862825528) (lf 9076897039547911536652) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 9003056024455457079316) (lf 4630585349)) (node (lf 22542605918217) (lf 711647911196475408) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 963886874261880872) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 8781541981979301953572) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1130534362313244752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316510998665) (lf 11544059948) (lf 8781532985775163473976) (lf 97316510998665)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 9372081013107238862932) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 9076734907762302648328) (lf 7852433461) (lf 7852433461))) (node (node (lf 221203) (lf 864785697394393132) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 9371810767442782191646) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 7231862345302922264590) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 8560036930209727168534) (lf 13221798021)) (node (lf 11745468587) (lf 7822194185559232315408) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 7822338316140471222316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 138004279984232) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 936845490657034278) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 639016) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 1130537662861443182) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 13691543628) (lf 8560181070686570725444) (lf 1220629)) (node (lf 135801968418967) (lf 117661435084876) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 828747552714588168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8559964867118130970636) (lf 2023543) (lf 2023543))) (node (node (lf 1581201) (lf 100066497511478) (lf 1581201) (lf 1581201)) (node (lf 4362592311) (lf 9371954882630858309662) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1130517865612050452) (lf 16980353229) (lf 16980353229)) (node (lf 2072769) (lf 936845489046421518) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 9076861016248450646038) (lf 13355786375)) (node (lf 97318390292645) (lf 819734302253563920) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 7896107279136445759534) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1130531062167699512) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 8781587019075087368230) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 9298077857433082495048) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040927441) (lf 6789140484234552836104) (lf 16040927441) (lf 16040927441))) (node (node (lf 47830836371475) (lf 15033172035) (lf 8781695128555888640080) (lf 47830836371475)) (node (lf 35737953542185) (lf 138553498501216) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1071953477733564428) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 55528894341157) (lf 112163272900684) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 900818886352863272) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 1130531059885998102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 9002947934765865107470) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1044931880506163220) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 109960827043856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 1144024264971190312) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130537657895387172) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3359055) (lf 7305739405685070168100) (lf 9731907717)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 7822320306140008218676) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1044943975603830854) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225023080250834952) (lf 900827137522073616) (lf 1062963873080770640) (lf 1225023080250834952)) (node (lf 134702859460757) (lf 123157382692916) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 9371954907919625748556) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 7305739390291907379208) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659209) (lf 112161125400616) (lf 10134659209) (lf 10134659209)) (node (lf 1548459) (lf 9371729702649489375262) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 747682759824424974) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 7305577264003856629774) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 792723704437309462) (lf 2483200005)) (node (lf 57727112241161) (lf 9371657637358869921808) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1144037459110920232) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217674757) (lf 3408225) (lf 8781587017975575740452) (lf 42334217674757)) (node (lf 131403384938639) (lf 116558836432926) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 900819986267308086) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 1130533264412213352) (lf 16980484301) (lf 16980484301))) (node (node (lf 114910844559501) (lf 12080021539) (lf 8560181064089500958776) (lf 114910844559501)) (node (lf 93694038668630720082395158) (lf 123158187999296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933445) (lf 11812429947) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576181) (lf 9076861008551869251592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 9298059819944828796958) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1130485979774369812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783983) (lf 8781388847497343172622) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 936845489583292438) (lf 1543577607)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 9298113870836938735660) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 138004682637422) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3309933) (lf 7305739406784581795878) (lf 1171471)) (node (lf 864788446912544912) (lf 16912449576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 1008911876090347584) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 792710509358055432) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981059645083369476) (lf 1335374) (lf 8560226106682844512324) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 14227767374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 6789140486433576091660) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 918839888039215168) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 94563234840616) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130533258775068692) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 1098975075632054286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 7305658340891777351716) (lf 11208417415)) (node (lf 97318390243469) (lf 9371765723749927010320) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 954858784151945262) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1130534360702631992) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3473789) (lf 9076861025044543668262) (lf 96217938911371)) (node (lf 64325255864357) (lf 105564793733166) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1135017065582280776) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 8707601867903835865096) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671546515) (lf 16913031292) (lf 9076861061328427384936) (lf 10671546515)) (node (lf 106115288719541) (lf 819741997224230942) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 1130504670935449612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 7674674273965792755724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 123156241842254) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 864791188308672552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 792716007721582612) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 6789140490831622602772) (lf 90117)) (node (lf 1026919682631049378) (lf 1144030864524427348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223011896) (lf 1144014369366392872) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 1130504672546062372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133315338247) (lf 3293509) (lf 9076545771971115532324) (lf 40133315338247)) (node (lf 130303739076749) (lf 900799095546380304) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9298113871936450363438) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 936856485035114564) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206245908618) (lf 3408255) (lf 1062950678941237304) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 117659421818926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523123217) (lf 8265105225299742343240) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941681) (lf 8560036922513145774088) (lf 1941681) (lf 1941681))) (node (node (lf 14429708439) (lf 864780749256523806) (lf 14429708439) (lf 14429708439)) (node (lf 516157) (lf 1144001175226744862) (lf 516157) (lf 516157)) (node (lf 6510272585) (lf 1130517865075179532) (lf 6510272585) (lf 6510272585)) (node (lf 974953) (lf 7305793435686459179020) (lf 974953) (lf 974953)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8781478922788425629716) (lf 1597579)) (node (lf 127005875298439) (lf 123154966773776) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1135019264605519912) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3244369) (lf 9002839860469435924516) (lf 1138699)) (node (lf 11142328850567594819598) (lf 9371954874934276915216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 936859236700815496) (lf 954862082686828596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956873) (lf 107212048023568) (lf 1099008063262589036) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 12214452278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027399313) (lf 1144031961552699470) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 1220745) (lf 117660831105064) (lf 1220745) (lf 1220745)) (node (lf 1564827) (lf 9371756724247253647390) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 6789077437138304417806) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 918813493921382416) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670172896167502018) (lf 7822230229749414133804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 107763951951940) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3162467) (lf 9003056033251550101540) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 11543085096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 1008906378532208694) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 9076734934150581715000) (lf 7674638247921714299016)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 1130485978969063432) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 792714907673067532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399830) (lf 1144009973803499566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 954849988058923038) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 96767426330644) (lf 8389369941) (lf 8389369941)) (node (lf 2089213) (lf 7674593210272011567118) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 9076626829067826954262) (lf 4764852231)) (node (lf 59926403964965) (lf 9371729694952907980816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 882806692436803640) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 3342703) (lf 9002839861568947552294) (lf 25840603750411)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 6051171642093026263048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925125) (lf 14228676692) (lf 9076861041537218084932) (lf 12147925125)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 792724803277864972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 95662746484776) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 747682760361295894) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 9002839848374808018958) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 86871082516496) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 1008911876090232872) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 1130517866685792292) (lf 1876163) (lf 1876163))) (node (node (lf 9740205138888510980100) (lf 3227975) (lf 936845490522816548) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 9371846788543219826704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028745) (lf 7896026217641687826484) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1062957274601717828) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3539327) (lf 891820490170613828) (lf 9346855575561)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 963882476215320652) (lf 53331750363153) (lf 53331750363153)) (node (lf 15638077617) (lf 882802293115224072) (lf 15638077617) (lf 15638077617))) (node (node (lf 100615985488019) (lf 1008913529518686238) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 6641611579735509680158) (lf 1007677) (lf 1007677)) (node (lf 794709) (lf 1130533258238197772) (lf 794709) (lf 794709)) (node (lf 7852597305) (lf 9076842996352382992396) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8560181044298291658772) (lf 872488965)) (node (lf 1035927981061849222) (lf 6641539514444890226704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 123151745400872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3277145) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 97318524477583) (lf 95668115193886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 8265096207105371308084) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 1130531063778312272) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940559) (lf 13087522846) (lf 7674728341350577111096) (lf 14026940559)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 102158438002440724053245970) (lf 9298122900026426048596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 8560181037701221892104) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165137297544) (lf 783720904101576748) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056371) (lf 864777995108745246) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 16980549821) (lf 6125057700878335901710) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 6789149499130388987926) (lf 13221601413)) (node (lf 3154485291) (lf 1008885487810969616) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 114361021718608) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3342691) (lf 9076870031144286797860) (lf 112711552835717)) (node (lf 11879702701) (lf 12885426216) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 1108015261108060268) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 13422362691) (lf 9076861034940148318264) (lf 14161191059)) (node (lf 135802102669463) (lf 139651399532616) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 6051207673089068548108) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302673) (lf 1008905283517022260) (lf 1302673) (lf 1302673)) (node (lf 16980091053) (lf 9298113863140357341214) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1130511268542185492) (lf 16980386013) (lf 16980386013)) (node (lf 2089153) (lf 828759097989333006) (lf 2089153) (lf 2089153)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9002902903167637831702) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 9297969740255699828752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 936849887965347896) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3449251) (lf 9002902911963730853926) (lf 43433863667727)) (node (lf 16308953267) (lf 116559775957036) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958125) (lf 8559928836122088685576) (lf 1958125) (lf 1958125))) (node (node (lf 954862087049461892) (lf 14362894422) (lf 9002947965552190685254) (lf 954862087049461892)) (node (lf 35737953558569) (lf 123159664394326) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 828759097855115276) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 109964249645128) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1144009971319816232) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 828747553654112278) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 7674737325460087685134) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 9002758786880050085908) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 98965710602256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 954873077803057192) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152083120300036) (lf 3391821) (lf 1098975077108449316) (lf 9740205152083120300036)) (node (lf 25841409253391) (lf 9371864802941729341456) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 13087408144) (lf 1044943977013116998) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 12080234548) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502259728) (lf 9298113888429124780108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986896979) (lf 1071953477465128968) (lf 7986896979) (lf 7986896979))) (node (node (lf 118209782210711) (lf 98966985670696) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 783713201815928862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130538755796418572) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 6051198666989325418510) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 9076843000750429503508) (lf 1409392645)) (node (lf 57727112241189) (lf 7822131135164449013776) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 1135023662652096552) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3490139) (lf 9076689887159191650340) (lf 1155085)) (node (lf 131403384971431) (lf 109961766567966) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 864791189248278582) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1130537660848177232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 11678277678) (lf 9002893914660080746552) (lf 114908697043081)) (node (lf 65424633258007) (lf 12885540928) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 9371954913417183887446) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 8707908112678497615880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 918828892922937388) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 900806792127774750) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130534357884059662) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 7305649321597894688782) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 828759098526203926) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 9371720687753653223440) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 8265060173910305767468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 129754184507500) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891648401546) (lf 3342697) (lf 1044931881714122790) (lf 918828891648401546)) (node (lf 12953460909) (lf 14227767336) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538450182190) (lf 1130538762373087342) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1243022085866012676) (lf 13690830915) (lf 8707755023276515573828) (lf 1243022085866012676)) (node (lf 135802505322663) (lf 123158993305676) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 1130504670667014152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800691) (lf 9002686724887965515788) (lf 8523800691) (lf 8523800691))) (node (node (lf 1843345) (lf 963870386754863158) (lf 1843345) (lf 1843345)) (node (lf 4362592303) (lf 9372080983420424912926) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 1843393) (lf 1044931880103510030) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 792724804888477732) (lf 10134610055)) (node (lf 95119232770189) (lf 7822239221555506102288) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028807) (lf 9371846805035894243374) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 1062950677531951160) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3391869) (lf 8707908129171172032550) (lf 96216999387275)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 9371864833728054919240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927409) (lf 7231862342004387381256) (lf 16040927409) (lf 16040927409))) (node (node (lf 47832447049751) (lf 15033983072) (lf 9003056057440805912656) (lf 47832447049751)) (node (lf 4362543157) (lf 139653010145376) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 96767426265100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050111280365782) (lf 1098975075497836556) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274378863047984037892) (lf 954875276826345507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 954862082686615592) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1062934734277804054) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 9003056021156922195982) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 7231952420594004721684) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 112159850332176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 112155421147176) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130538757407031332) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3457359) (lf 7674674287159932289060) (lf 110510650499205)) (node (lf 11142112669538808283150) (lf 1143993478645661712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455598217) (lf 7896107282434980642868) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 1130531063107223622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 918813493921341456) (lf 1071971072335528016) (lf 79724190736521)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 963886874261880910) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376981) (lf 112163272884264) (lf 12416376981) (lf 12416376981)) (node (lf 1548443) (lf 810734799580200990) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 96767426281486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 8559955861018387841038) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 6789140491931134230550) (lf 4630683653)) (node (lf 31338833158153) (lf 783705503087001616) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907571875973) (lf 1144052852273938472) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1130537658029604902) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 9002947946860493013028) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 117658348077086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 7896107283534492270646) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1130534363923857512) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456905) (lf 12080930868) (lf 9002902921859335503928) (lf 11879456905)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 129752774959212) (lf 7852433477) (lf 7852433477)) (node (lf 134706483601589) (lf 6051171644292049518604) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 34636696838159) (lf 864786796906020910) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 9371846796239801221150) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 738675560972320788) (lf 6510321749) (lf 6510321749)) (node (lf 17114783967) (lf 9076536752677232869390) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 1044931880640380950) (lf 2617319431)) (node (lf 15771984011) (lf 7379481334988652527632) (lf 15771984011) (lf 15771984011)) (node (lf 963880284776317062) (lf 9371900847131911159852) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 134152231018612) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 3162479) (lf 7674674288259443916838) (lf 17043571204107)) (node (lf 1466419) (lf 17046683688) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1144019866924728384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 6789032397843495747592) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243039680132456452) (lf 639043) (lf 8707800059272789360708) (lf 1243039680132456452)) (node (lf 9076653869361651925142) (lf 14362001486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054807) (lf 936833943771676680) (lf 6376054807) (lf 6376054807)) (node (lf 8523800631) (lf 7305649320498383061004) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 105564055650368) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1008900880973791272) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1130534358286712852) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 1107982274886811662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 7674593222366639472676) (lf 13355901063)) (node (lf 130304007577765) (lf 7527136352371890192400) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 963865983540903982) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 1130537659237564472) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911367) (lf 3506557) (lf 882806693846089784) (lf 96217938911367)) (node (lf 64325255864341) (lf 109962840309806) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 1144024264971239496) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941737) (lf 9002749773083725561864) (lf 1941737) (lf 1941737))) (node (node (lf 12282159251) (lf 17046986878) (lf 9076897090125446414440) (lf 12282159251)) (node (lf 12416639157) (lf 864777994169024542) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 882790748511567884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144050110474928310) (lf 8560117989505461846028) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229502117) (lf 139648916504654) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 900819985864507432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1130494776941264932) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 7231862348601457147924) (lf 155653)) (node (lf 1026915284114751620) (lf 1008923975214694486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 900825483422728232) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581))) (node (node (lf 40133315338245) (lf 3342661) (lf 828759099465728036) (lf 40133315338245)) (node (lf 6936768500368374268044) (lf 7822320286348798918672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 9298167915131978907694) (lf 7047094345) (lf 7047094345)) (node (lf 1925227) (lf 1130517868833275972) (lf 1925227) (lf 1925227))) (node (node (lf 783713206245908614) (lf 3441023) (lf 1071957878195994680) (lf 783713206245908614)) (node (lf 101716973740197) (lf 123156980039726) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412305) (lf 9298122893429356281928) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906513073) (lf 8707610875103090622472) (lf 15906513073) (lf 15906513073))) (node (node (lf 12282159239) (lf 89620801503262) (lf 12282159239) (lf 12282159239)) (node (lf 499763) (lf 7527046288075924013086) (lf 499763) (lf 499763)) (node (lf 794711) (lf 1044920335097200652) (lf 794711) (lf 794711)) (node (lf 7986815033) (lf 8560172032700990390284) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335443) (lf 3408159) (lf 9002839851673342902292) (lf 1335443)) (node (lf 819750800901554310) (lf 138548129792016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 1144026463994478632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3195219) (lf 9076626836764408348708) (lf 1006739467)) (node (lf 97318524510375) (lf 9372080975723843518480) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 963869282075787316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 1130537660177088582) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 97316511015049) (lf 963877532305375248) (lf 1108015262517346412) (lf 97316511015049)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229187940496) (lf 1135030259721961550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566579) (lf 7674728314962298044424) (lf 8389566579) (lf 8389566579))) (node (node (lf 1515669) (lf 123156241842216) (lf 1515669) (lf 1515669)) (node (lf 2056383) (lf 7896026205547059920926) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1130512367651176462) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 7674521152677973508110) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3440941) (lf 8781388851895389683734) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 79170072018960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7822338331541218279556) (lf 8264952087519248678956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 138001864065092) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3195235) (lf 9076843009546522525732) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 11677319208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 8265096208204882935862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1099008061853302892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 12885450816) (lf 8707908139066776682552) (lf 1204243)) (node (lf 135802505339063) (lf 117661166649416) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 738675560167014408) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 6789068428839538032652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551960982613777399822) (lf 819754099167117364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 1008893184392675358) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 138000521658388) (lf 8389369933) (lf 8389369933)) (node (lf 17114833121) (lf 8560036925811680657422) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 8560172038198548529174) (lf 2617434119)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 819750794927980590) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 1130511270958104632) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3482023) (lf 8560172046994641551398) (lf 43432789794827)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 6124958618387998687240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408773) (lf 14362001443) (lf 9003083072441500418116) (lf 14295408773)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 6789149493632830849036) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 918844280247222307) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 954858784151683112) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1130494776001740822) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 7305793436785970806798) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 6789149498030877360148) (lf 1106053)) (node (lf 30239724216359) (lf 9664004112) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953526449) (lf 1144019866924613672) (lf 12953526449) (lf 12953526449)) (node (lf 1876131) (lf 1044925283906158628) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 1044931881579905060) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 918813494055895056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 8264961099116549947444) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 105564055560256) (lf 936856486444400708) (lf 44531361898509)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 1008918473160114252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1712305) (lf 891809492369981448) (lf 1712305) (lf 1712305))) (node (node (lf 118208171532435) (lf 1144003926154002462) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 696393) (lf 1071941932861472780) (lf 696393) (lf 696393)) (node (lf 958521) (lf 9003074034455920082956) (lf 958521) (lf 958521)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8560226080294565445652) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 7379409277394614468624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 138546787237928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130517866820010022) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3342681) (lf 7674737337554715590692) (lf 11476787339)) (node (lf 131403519221927) (lf 98966650126366) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 9298167918430513791028) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1062963871671484496) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844559503) (lf 1335336) (lf 8560172056890246201400) (lf 114910844559503)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 9298167936022699835476) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8560226073697495678984) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 878297596391964716) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1062934733740933134) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 792723703900438542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 3020251147) (lf 1143993478645350416) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 900814488709169196) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 138002669371472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 3178857) (lf 828759099599945766) (lf 774698310208405636)) (node (lf 12953460911) (lf 13422362664) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076637231) (lf 1108015258960576620) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 13423370312) (lf 9076897063737167347768) (lf 12013723795)) (node (lf 100617327796375) (lf 13690847308) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 96767426232328) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 792716007184711692) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1581215) (lf 1144013272338382900) (lf 1581215) (lf 1581215)) (node (lf 1135012671898681516) (lf 9371900839435329765406) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14832804045) (lf 891797948303196180) (lf 14832804045) (lf 14832804045)) (node (lf 17114603713) (lf 882802293517877262) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 7084369458605781860368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436416071) (lf 8265006131814288850990) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1130517868027969592) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 8560226090190170095654) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 117659287601196) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 7896125307828606435400) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960209) (lf 6125057697579801018376) (lf 16040960209) (lf 16040960209))) (node (node (lf 1237015) (lf 15033172003) (lf 9003056051943247773766) (lf 1237015)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 1130484879725854732) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 891809492638416908) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 954873077803057187) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 819754091852234792) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 882790749182656534) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 8560181040999756775438) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 828759098391986196) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 100065222246416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 963880277192015912) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3457357) (lf 1107982276363206692) (lf 9731907719)) (node (lf 61026049810471) (lf 954842291477528592) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 8265006135112823734324) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 936857584546742342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851340) (lf 89619861667856) (lf 1062958375522631750) (lf 1225023080250851340)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 9371900864724097204300) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986896947) (lf 1098975075229401096) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551422750854) (lf 105564055535656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 738675560569667598) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 792714907807285262) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 9076861015148939018260) (lf 2483134469)) (node (lf 31338833174537) (lf 8264852992934283558928) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 1008923970718318632) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130533259983028262) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217674763) (lf 3318163) (lf 8560226089090658467876) (lf 42334217674763)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 7822284278442500816950) (lf 15772246155) (lf 15772246155)) (node (lf 15906676941) (lf 1130538760359821392) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 11677491246) (lf 9076680890955053170744) (lf 11879456909)) (node (lf 65425170161703) (lf 116561118134336) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 918841537910636588) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 7896107270340352737310) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1098963530759962638) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 7674584203072756809742) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3375413) (lf 882802294054748182) (lf 1105927)) (node (lf 15772000427) (lf 6641611572038928285712) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 9298077842039919706156) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 138004548419692) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3178861) (lf 1098975077242667046) (lf 918828891447050372)) (node (lf 11879686289) (lf 14362001448) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 9298077853035035983936) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503516619794991923246) (lf 1130538762775740532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1243039678052057092) (lf 13691805772) (lf 8781541999571487998020) (lf 1243039678052057092)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 882790748243132424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 6125057699778824273932) (lf 7986896951) (lf 7986896951))) (node (node (lf 1843393) (lf 963877534855512118) (lf 1843393) (lf 1843393)) (node (lf 4362592287) (lf 810742494416699432) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1130531059751780372) (lf 6510338127) (lf 6510338127)) (node (lf 139654889996480) (lf 1062946278613024782) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 130303739125925) (lf 7896026197850478526480) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528713) (lf 918829986730311726) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 1130533261190987832) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3416479) (lf 8781695105466144456742) (lf 96216999387271)) (node (lf 64324987412517) (lf 98967723868206) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 963880277192065096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958097) (lf 7674584199774221926408) (lf 1958097) (lf 1958097))) (node (node (lf 10256777031044682629126) (lf 16912769148) (lf 9076843033735778336848) (lf 10256777031044682629126)) (node (lf 3825639465) (lf 139654889193596) (lf 3825639465) (lf 3825639465)) (node (lf 999917328870719638) (lf 138000521592844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144050111280365750) (lf 7231952416195958210572) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414891845003001860) (lf 117653516173347) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588483047582) (lf 1008905279020367912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843421) (lf 1071941933532561430) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 9076861011850404134926) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 7674674278363839266836) (lf 1597575)) (node (lf 100617059360903) (lf 9664315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 954875276826345512) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 96768164585510) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3539279) (lf 8560118002699601379364) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 9298113855443775946768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595131529) (lf 918833285265195060) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 1062958374113345606) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9731956877) (lf 918823943845543952) (lf 1098992670099800144) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1135023662652096590) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237129) (lf 10939383848) (lf 1237129) (lf 1237129)) (node (lf 2056381) (lf 7822230222052832739358) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 138000521609230) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 9002677718788222386190) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7231862349700968775702) (lf 4630814725)) (node (lf 57728185999397) (lf 810727101253877776) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 9076734923155465437220) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 123155906297886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 9371846809433940754486) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1130537662458789992) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 13087703092) (lf 8560226100085774745656) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 139650862661696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 139104664461525) (lf 792711609138135052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52228882882575) (lf 95668451000366) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 7822338308443889827870) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130493676355878932) (lf 6510321741) (lf 6510321741)) (node (lf 17114718431) (lf 792724803412082702) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 7231952421693516349462) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 783705505234534416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 9298122878036193493036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 138005085290612) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3211631) (lf 8560118003799113007142) (lf 25840603766799)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7896161332227578953792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 7674476113383164837896) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 1597518) (lf 9002947964452679057476) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 15033172046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 1130517864806744072) (lf 7986667591) (lf 7986667591)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 954868685058244672) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 810743593928343592) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 7231952417295469838350) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8560036937906308562980) (lf 13356032135)) (node (lf 130304007577741) (lf 864770298527350800) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 1008901980485697582) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1130538758749208632) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 891813893100847160) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 7896161336625625464904) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709713) (lf 792724803009429512) (lf 15906709713) (lf 15906709713))) (node (node (lf 14429642899) (lf 17046683715) (lf 9076870070726705397868) (lf 14429642899)) (node (lf 12953526455) (lf 900806791724859422) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1130511268005314572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 8707691942095406694412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125905692565637) (lf 963886874261880867) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702584) (lf 100060793061416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 96768030367780) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 8559964871516177481748) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 7305649324896429572116) (lf 155655)) (node (lf 1026919682161262724) (lf 1144037461594194016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581247) (lf 105558351282216) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349))) (node (node (lf 40134926016521) (lf 3162439) (lf 882802294994272292) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 7896107262643771342864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416009) (lf 9371954891426951331886) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 3473791) (lf 1098979475960266808) (lf 783713206178758790)) (node (lf 134702591025331) (lf 138550143057966) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 9298167929425630068808) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 9002758780282980319240) (lf 1908945) (lf 1908945))) (node (node (lf 14429642887) (lf 963877533244899358) (lf 14429642887) (lf 14429642887)) (node (lf 499755) (lf 7822194193255813709854) (lf 499755) (lf 499755)) (node (lf 712777) (lf 1130531059214909452) (lf 712777) (lf 712777)) (node (lf 974905) (lf 8560226075896518934540) (lf 974905) (lf 974905)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 9076626827968315326484) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 139647641436176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 116553870327848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3178841) (lf 7305793448880598712356) (lf 9597722763)) (node (lf 97318524510351) (lf 10603528222) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 1008905279020580916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429720636300764741676) (lf 1130538759688732742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697059465) (lf 10940039198) (lf 1099009162774216814) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1144037459110920270) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 8560172030501967134728) (lf 7852679221) (lf 7852679221))) (node (node (lf 12416360585) (lf 139648916504616) (lf 12416360585) (lf 12416360585)) (node (lf 1466539) (lf 8264961087021922041886) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 8559964868217642598414) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 9076536757075279380502) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 954842291477217296) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 108863463579718) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3228003) (lf 9076861023945032040484) (lf 112709673787525)) (node (lf 106114751783085) (lf 12080021544) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1130537662727225452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 13087801408) (lf 9003056044246666379320) (lf 1543675923)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1130493675550572552) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 7674512144379207122956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546511) (lf 864790095440904244) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 1134993975838097438) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 828747553519894548) (lf 15101305045) (lf 15101305045)) (node (lf 17114833089) (lf 8781397854696597929998) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 7674737329858134196246) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 810727102998806544) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528773) (lf 7896026214343152943150) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 891813891691561016) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3252619) (lf 7674737338654227218470) (lf 25840603750407)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 9371954901322555981888) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 792711608869699592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295670933) (lf 14362632278) (lf 8560226107782356140102) (lf 14295670933)) (node (lf 31339772813353) (lf 138552693194836) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1130534357481406472) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 7674593209172499939340) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1008901980485435432) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 96767426347030) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8560172033800502018062) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 7305658332095684329492) (lf 1138821)) (node (lf 56628003282983) (lf 94567664025616) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581241) (lf 918844280247222312) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 1130531060825522212) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152082650513412) (lf 3293511) (lf 1062946280089419812) (lf 9740205152082650513412)) (node (lf 8707709976289488437388) (lf 7822338300747308433424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 7527136372163099492404) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1130534361507938372) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 10939924496) (lf 1044942877501489220) (lf 44531361898505)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396576851988690042896) (lf 1135019264605536332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1071986469257216176) (lf 936845488643768328) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 118209782145171) (lf 94568939094056) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 7379481342685233922078) (lf 516139) (lf 516139)) (node (lf 794697) (lf 1130534357749841932) (lf 794697) (lf 794697)) (node (lf 860217) (lf 9076861010750892507148) (lf 860217) (lf 860217)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 8707908119275567382548) (lf 2483101701)) (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 139646433083432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3359067) (lf 8560181053094384680996) (lf 13624270987)) (node (lf 131403519221903) (lf 100066161770526) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 9371954894725486215220) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 1130533262801600592) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731940489) (lf 1597480) (lf 8707746009480191049784) (lf 9731940489)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 8781587002582412951560) (lf 7852564533) (lf 7852564533))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 6789140487533087719438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 7674593214670058078230) (lf 13221666949)) (node (lf 7181017131) (lf 774698305979777040) (lf 7181017131) (lf 7181017131)) (node (lf 98530627489893313900199942) (lf 9298059827641410191404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 127555161251944) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3211625) (lf 891809494383247398) (lf 918813498284261508)) (node (lf 11879702673) (lf 13690830888) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323589) (lf 918839882334961728) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291503) (lf 1130538762238869612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 13690830883) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 116561923440716) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 138000521560072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041811574325428) (lf 7674521151578461880332) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1843359) (lf 864791194952532022) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1130512368053829652) (lf 16980353237) (lf 16980353237)) (node (lf 2072801) (lf 891809492772634638) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 9003056025554968707094) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 7527091316375616405520) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 900815588220796974) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1044936279022436408) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 8707800042780114944038) (lf 81605370651179753903570950)) (node (lf 8929043885775664726162) (lf 123156845821996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 8265060189303468556360) (lf 61029271330887) (lf 61029271330887)) (node (lf 1958121) (lf 792723703497785352) (lf 1958121) (lf 1958121))) (node (node (lf 30238650327059) (lf 15033720928) (lf 9076861042636729712710) (lf 30238650327059)) (node (lf 3825655849) (lf 139652339056726) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 738675560435449868) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 936845488912203788) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078338053) (lf 963880284506996808) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 864790088797028392) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8560226076996030562318) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 936845489449074708) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 105562780467216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 1135017065582231592) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3490125) (lf 7231952429390097743908) (lf 13490004103)) (node (lf 34637770711055) (lf 963849490866487312) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 900809545336029200) (lf 1044949474571255888) (lf 1225023080250851336)) (node (lf 134702859460773) (lf 117659824472116) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237141) (lf 109964249595944) (lf 1237141) (lf 1237141)) (node (lf 1548467) (lf 9297942726354516951070) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1130493675953225742) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 6789068429939049660430) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 6125057705276382412822) (lf 4630618117)) (node (lf 57728185999399) (lf 9297870661063897497616) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1135030259721961512) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3375457) (lf 8707800041680603316260) (lf 42334217707533)) (node (lf 105015105872015) (lf 10603839518) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 8265006136212335362102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676909) (lf 1062977065811017832) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 13087653934) (lf 7674737348549831868472) (lf 14026940557)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 137997836312584) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 9076842994153359736840) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 8265042151815214858270) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 698140415546802196) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 8560027918612425900046) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 891809493309505558) (lf 1006706695)) (node (lf 11745452171) (lf 6715398548333900709904) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1008900880974069804) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 130853696135278) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891648401540) (lf 3244397) (lf 7231952430489609371686) (lf 918828891648401540)) (node (lf 12953460881) (lf 15033172008) (lf 12953460881) (lf 12953460881)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538181550126) (lf 6051162634893771505672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1243039680132456466) (lf 639011) (lf 9002902928456405270596) (lf 1243039680132456466)) (node (lf 7010591510958326464662) (lf 139651667968076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 1130511267736879112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800679) (lf 792723703766220812) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188507280) (lf 1008906383028650038) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523358271) (lf 900814488306286632) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1062934734143586324) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 1071953477867782158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 7231871364596804927524) (lf 13355835527)) (node (lf 103915728511141) (lf 8264961079325340647440) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 8265060175009817395246) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1071957876786708536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 3441021) (lf 9003056034351061729318) (lf 96217938927759)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 1008916274136858696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958065) (lf 8560027915313891016712) (lf 1958065) (lf 1958065))) (node (node (lf 10256777044238822162438) (lf 16912449603) (lf 9076861048134287851600) (lf 10256777044238822162438)) (node (lf 4362543145) (lf 783713199668396062) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951382) (lf 828747552983023628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280234678) (lf 7305739392490930634764) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414894044026257412) (lf 117660831105102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 1135006070465789992) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 1130537656955863062) (lf 1843409) (lf 1843409)) (node (lf 3227913) (lf 6051207677487115059220) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3293463) (lf 8560117993903508357140) (lf 1204363)) (node (lf 127005875364007) (lf 116557896908816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 963882476215304232) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 138000521805862) (lf 1597603) (lf 1597603))) (node (node (lf 13490069641) (lf 3178833) (lf 8707691955289546227748) (lf 13490069641)) (node (lf 11142328842320922066958) (lf 9371900831738748370960) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 1130533262130511942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316511015053) (lf 918841536031588368) (lf 1099005864239333480) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 1144030862041055310) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515671) (lf 13086867496) (lf 1515671) (lf 1515671)) (node (lf 1564851) (lf 8264952079822667284510) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 828747553117241358) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 6051207674188580175886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 7305649325995941199894) (lf 9463472261)) (node (lf 57727112224777) (lf 819734300642836496) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 7084360466799689891884) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 101166882185272) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3514795) (lf 8707908128071660404772) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 138549069316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559497) (lf 12215148598) (lf 8707800052675719594040) (lf 114910844559497)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 1130481580922486792) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461493) (lf 6789041407241773760524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551816850382935736334) (lf 1008901980485435427) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 8265060166213724373022) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 747682760227078164) (lf 8389402717) (lf 8389402717)) (node (lf 17114718399) (lf 6789149494732342476814) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 8560117995003019984918) (lf 1543626759)) (node (lf 1417261) (lf 7822203192758487072784) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 135251742646390) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789811215) (lf 3244399) (lf 8707691956389057855526) (lf 43432789811215)) (node (lf 3557187603) (lf 98967589650476) (lf 3557187603) (lf 3557187603)) (node (lf 8707800064226900869260) (lf 9298113881832055013440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 14228414548) (lf 9003056050843736145988) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 16912449614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1044920334828765192) (lf 5839052823) (lf 5839052823)) (node (lf 69826975260727) (lf 8560027917512914272268) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 864786790262095912) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 7674674275065304383502) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 8707610890496253411364) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 7822284257551779889168) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 1135002771931119662) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 891820488761327684) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 3359103) (lf 936849889374634040) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 11677581358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523155985) (lf 8265096218100487585864) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709681) (lf 6789149491433807593480) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671546503) (lf 17047249022) (lf 9076897092324469669996) (lf 10671546503)) (node (lf 12953526453) (lf 86866653413406) (lf 12953526453) (lf 12953526453)) (node (lf 6510272597) (lf 891797947766325260) (lf 6510272597) (lf 6510272597)) (node (lf 7986913385) (lf 8781478918390379118604) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229436549) (lf 963886879429279828) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 954863182198259752) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 138000521789476) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p36555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c01a826503e54a2e3c7878922814a2638b927ca50f029c07e5285814e03423bdc79b0f321f523bbc7770c221dea116c6730459415e1f39056a23b44743c49116a507040412980a705194a0620d85c70b92112a434c90b072621e4434527f920a217e475885ea4fb19ac3dc8774a4f70a1c1478253019d49e63ba877306aa15d293bc34b0ae949d605380cea4e706dc06752718a5e1c827e0c0a701fd3e9e7d38fc0a4df079c1298026a4af017492b526d865e0862935c01b0c4149a63308451882a1142933c7890f1e4532932c41500d2114a931c2e3076549860f2866f0c41497e8ce87f294d7497c535872b14d1497e3968731153920b6046882d24bb23bc3fa525ba33a233292cd23f113d495e20a8451011a495644388ed0fe5487600c921ca4a739743bf8e60a4a312242378d58a49f094415d524d9cf60bdc6ee524b808a1122924c6210f3a1c742dc5247872621b44808860a48b076c8eb81f691d30f4c1fd47e98fd223a2921c3b90f454906209842aa47f23b4443523d865e2fea91dc1db03e51e8e3ca87a28e331e7438c5239882618a423d842a8e331c642dc523785ee18ac01c81f4a45f094405680fc81af060c2f581c881a7034c00780d6a457173421884dca3fb06bc1ef80eb038947761e9922a8e7b1cf439b8620a2430efc35187a6a19f17c41ff9067917a22fc43a505784a20b1c160505583c6010c3248311040d413e02784448fbb002c3ee87daa0931a4425b446180f611827fcc5f10f6a3f268c488b688c310742b8867108c10d362b8834c9f8344043c391209f4f1e3c3c191089f4b0fc43e04fa38c7a110a40bc62b03e504160f283470455001e0828059000e017482b81110e1a419a003c1050222016402d805700aa001c82c904f1f4a151a3f2c7e5102d001e02d8007020a016438690488a8f19d415bc1e50451001e33a81e500aa08a4003810500b2015c02a82ab23ba1c2c7d3878f1f460d243c18fa8800f041402c805b00ba01548fe8833091a416c003905481070c6c0b54007820a0164041878f20a6001c0d28ff8820b0444084805b00ba015c02a8fc9056e3fac88890e7038e041215bcfc900b6017402b82b71f8248bc86745438a86151c2dc52118bde075a15bcfc900ba015c15b870d1f9d0ade0848055038e041415b520183ca19a4114434d86aa483a15bc05d1f9248047248e4700aa04240e3922d242203fc15b801f032a0d341d9810908124832900c0550212071c08281e51f92017402a819f031243f43c79201222504161558104a45b02b415880fca43b007c07f4fc9a43a044402d819f245a3f2486d878f0e1243b291ac2eb076548ce2e684e09f93067c90e805b00ae01549198fbf0f0e1e3c7e48fc50ae21074249866708bd48ce916922f882248ba918c2e306b148be08481c7241948b60cf921d0222016c02a90d1219a20cc3c790d2a4570ee41ff5143a45644f43c19142a4571e3c3c39174a43b015490e8675083a062423052298a7a1f7443e842c8f831e6c3e0522785564852912c41b03c6014401352238a5a16e2910c30b062e0eca90fc64309aa110a90ec05523b9486e477881291b723b446d52198782075a6d8cdb31b6216e290bc64b00a2111a441c8b5110548560f28224a42723bc4165211838e040a907c7170ef120ce24981558cce4822003c6290012001c000853d02aa10b23f3c7e7106502c60db80b085530aa415283b2a41b17dc0eb48ab91c222aa905c0af01fd116e20e845a9f4b3e94155904ea413107422e51fda0ae10748fe52078cda19d415e52058212075a8fdc41d23f547d61cc82c0904747d441152038d920b023f8c7f110454806334822aa32f0794115489ba32e226a8ffc79b045a19bc33987c0a3fb415c82491fb8cea11728fcc673045547de0f2822ca3eb240445b51f382be059401351f184a20b028f7c5cd0a9d47b620e8460a3d71f842f851e9883a19d423051e783ca19d411651e58a5a155244cc90111312056470881491af239c46b51e38e2e1d128f0d1d30b21477e477887ca3bb07948edc6750455476646b88e710fd1fae3f5889a908723d442147f18fe222dc2f847e191e622e20aac8810fc220540aa51d7910622d441851d5878646fa8e9c87d11de22a28e8c87d11de233a8e7c1b3036e03fa47fc72d077a1e9247bc85911d623da42ac8ff120221528e6c2510579472e3028774a39319ac3ba51c7a31223c28e2c36123870e9c16251c183ce07a41d951bf84a20a2a8dec4b30b7146ee3cc83cb0d8a1eb28dcc06b0142003c07f51b78fd6202c08a51b5a34a0fea406c875022a1fb63f6880ca3670ee41db8c4e90af23d442b4919883e10842dc49179232245c01351b1819607e414651af860a46a28d6c2e3235146ae06f85e3232146a612883c70765469e3ca83730e5a0fec3d191a591e621ba8d1ca8301d628b28d0c6470891467e415919d91da20d2081c103002e04128cdc86d07f5230e485887787f61fbe3f7887690a71fbc42947d98fb2230c3015199a32a1ed28cbc8e5120d4656483884f91ca213a425c9011095464e296855091e723d44795191835e0f541ff81c5231f21b48c6c9011045462e4848829917e20a28c4c90111fd461e1e38286a30b0ffc201c8ff120221b2200c5d50be10e0e20183830801460e0d785d907aa070a8c0c4b109b5) (ReplayFast.packedGroup 6 0x204e2ac90b50f061e2485e90bb0ae241044099009268642a4314803125b1234e9af935126b5204e38b90b5005a4d3499c81470fea1ff419488ef10d649f443e881311a642e432892c121524b8485b86250cf94b8632392e10f5214dc94882f102b14b06209862925814d7e9ad87fb0ab23bd485a90ad082a194c02e8453110e23b43f9878921764d3480490b50f0642f49a190a926bb00c404747fba6b6422c77a90b50f061e2485e90bb0a9241ec32a805b0ff641040cd9009269a1ff443588d30cfa189438190b68ff742d43c190bd0f1242ec2a4907b00b61fec9a6808f201200c49a190a88ff742d42a4907b0caa1ff43fd886b116a224441d92a90652483c33890ad261b105498645498ce60d24907414b829616e22a2c5490a894d6e84d878f216947e603c81e506aa47e29acd0b909e233d29abc541085b104c216421983ba086298cc1dd0caa4c629aac3c907654b2e3dc8772854b042c046422d80f207941aa822c84fb04248458ef5216a005c965827d05494d4e32092e0a67301649a6933926154d1e0f29346a6a342d48edc1e523b60d249a7c78321794d36016808ea693016c9a481e520f54d2e0f2834923b54d2602d805920f641049a3c34723b54d1603b91eca6871c5c976c64725d94ba633992e8a5ff01f48f448dd8ada4bfa22ec41d08b9231620e807b0ae2117a36ac6d50c06237447788c4a547019495153418b9a154222ec46308b93fe62eb8ff8a67f0f941ad533d82760282401c8ed1005237e47388dea677007c08348e3907a21ac4714861920221841c95339903a23843fc5337828e4cd629e803b02b14cce38b8772a64f13c4993881881cb00b40a380e501154ca62af9328904321ac410533181b6002a40cc65909e21142072c7f311da20643fe886b11221fd447787db082a114c0ba844f0c0203940055329882a4ca2997c3c906394ca611a866126524cb619692dea6571074333849708b9155e0f291da8aa7154c2cf8556a62701a4989444988361122994d2cd08a54c9e07892a711154c962d785a90ae54c8e1d382baa64319a4977c49d25dd4c7e01d853d028e10b40bb887b263b23b440c531b808e05aa2fec5fd0bf24c661968218a603106c0259300a62f13c436a5315865205da989d229259a024e0ee8092a6233ed40858f5ca61f1a1c353530d8abe114a985c14702ed4c261559200a60f184c30a8026a59b4b344475305838e3f02981c87d11de1fd4047530189b2111a26bc4d7099616e297fc5670b714bf60538100a5f70a4408052f9808e033a97bc05d24514bd61a7835307654bce47788c50c054bc6333848f25df18f434152ed8a960c4c3a552eb814e047c080526d83ba016c049c65f24d90246048800101254ba61a4822aa5cf104c018842ca5c31c5c3d48744a16b4b8485a52e584b20eca92ed25d10f94b8e018924aa5c31c2484552df83ba198410c52d38cd20412967c41503ba198410c8453065215643bc5229882a19742ae8452a1cf0ab49004e0b809e06aa152c055054a3bd4038806d00de42b4820907b21ce11cc96784150abe114c215c88f116a234433e42a58856020491482410472426c845907b00fa19e400d800d003a382c25487830f1242f485d87170ce60d24323927d044e4b0c22382a509621a52914c48b00aa4b4c03e907b0caa48a4804802d25ad4b760d2909aa5a74b4c8568653082a015404787fd0ff621ac45a88911076114422992dd0abe410296ec05500f201cc83d8fb503ba038410b52db910e23b43f9808ea5a700b48049229834a1e3c84d442b88561e3c84d90a91dea120c02a92d300fa41ec11c9228a5b308e432a92d7811e4b563fe886b11a619f2914c03108260694047900924521fd2969c78f2136067c856865308561e3c84d90a91dea120c01880552082104c0d290090abe14f4229842d25a3477c444442ba15201c4856806b1f6a01bc83d90e700aa10ac967c2370352426a966c8b5107520d62d484da88570774234883508d219f213ec27d01a212e426c90a9006210aa965c00d002e189485b862904fa42a426c80d0a59313c485c524b882618cc29d842c8b4f1074248924a8af70bc43a545798af2169c2bd52c780fa47ea962c52d0aed4b0e38b86470c414b0629e842ca57f4adc0bb51a18836468295ec04724e94aee19b92a8a57310542298175256f4a7c44652b58cba159422952b391a2023c958c8b50ff50d7e338807108bd0d761ae839f06bd4abe01f811b25094ab631d8682a46f076c91b52ab8e8a0b9c3a452a983ba4a9241bc837254f239c40352a58caa019410c4459883a1162951c1dd028e0cb410c8177254320e494fc8e110390c9e03b845c86470c9c1cb8322a3b701f48ed529d830617ac2bb4c3f988e325c1df8c3e988f0ee41da83b7188d4a6e0f1804904011d3e06f80e116ed1d263a786090e914a6628b85c909c94a5e3ca85c5016e4484351826d11f2211e472884699bf1cb43988cde906b23344768835110e085c07092688413192c10445458a8a16e294ac0a701994a4e38b8746a5231c5c3238746868b0d141a083b2a51f0fa41ab528b8c3a009a7f1d28f1fc545ce945917325213e069468f7b0f123e027f1cfe10f123f8a948d28b22794a3e3c7878d1fe545ce3c69172a3330a843cb9198a51b1e3c3c68f88a1cf194c32a90e683e7)) (q (ReplayFast.packedGroup 6 0xcc49acc561263d4c86196823717f54b7e821903b0f0a411a890d12100e223fc96f52ef833a4c847cf92ef00064d647db93191f66157c67a92b50de63eb29acc1a90f1e3eba9a8c35f0f063eea990d2ef033a000c99084e919ea4d6c086932d9506074c2c28cf6a6434d6431e9319008a112422381a303524bbc0ce8003207e3d6c84c810d26a24cf49909079265a0cb41ae90b31977158465d535983524c04977819d00064d64274935fa15e1e3c84c535999ea4d649ad810d150604ec2af9038a6b7157c7a553599eb604349a8ca83027642229a7c237065a157c85a534980de028299ec4eb09d242c2994c54b23414c06038845aa5734ae4852878321394bbe001930125de4c642368fb2a63301c447f52efa65201c404a9301033a4c6433192eea633000c99e810d2631292e522850114954c6698c866525dd4cf62368f5aa6334c6423690b1216613ac2b08a96a6534ca498088ff00064ce62369088a66317b40e4532d8b9a4cb42a885af0dd21382996c6630e2e1de43b986d907da22fc0f48356a653011499e531988da40fa980c003260201c483d5317896602c2988ce071c1216e2984d29f001547161f491c4a603000c22d907aa5ef12fc92052e9a48217e422852e1a3a24b4a96fc48508f242aa96ed2d30c5200ec46791df08594b663298450a5a718a433e52cfa4b2144a966d25b25974b3493852c9897e48e2961c4bf08514a96952925aa583190c22352b98f0e1e3c86252b589d2139c7dc483781e220dc10b52a591224a5e41e8216a4f3423411b9072a3ff0ab48d6c66f056d448623c846d214d42e640a800aa0f7121423690ae920319d422f48ff8cce117a47ac069259d23be339927891db019c95c48eb8cb24c5a473c069265123961df9296919707948ff48c9883646b2463c075217117f603285fc917f106c96148bd882a4ad245ac0692659205e0ed881691671e5489041bf835e06fa0e2c1af038907de0ed81f683eb076c0fa44278826109a214c413085110be209842e838706bc0e141c1835e070210dc1dd0435084e0ee821288a71054229421783ba085a10ac1dd04291ede3cb87b68f671e5c3d948b18f2a23fa3d2c7950f49113e20a844e8f4f1e543d347b58f2e1ed243cc47f20f5203e43c880e90cb22fc4324897917e22f2435c8bf112d200643588008ffb21ac3fe47e3916a1f8a447c8b5111d207e45a881e912b239444a483f91ca20fa405c8e51015216647588588fbf23d43ef489391ea224a433c90110cd216e480885a9147239c451452b91de14aa3ffc8ef0ffd1f5e47687d68c07232c30148af9192180a452c8c70c05166e458859a90cf22bc2cd48659166166a295c8a50a550e4e433839290c721941c947df90c60e4a005c7df00151f5e3eb800a8fc71f8c00552a18cc201a427484509033018c40c527180d24b7a1afc41d06bd49a623a92f6864f1074193420983c60822318c79d24e107ce31881f2a4b701a493440d78366035a824c41f209147f62f191fca46f08f491b504f8836413a90fc41b243d3e8e20d8fa2820b01e4082522d80ea48b20a7c1b5029d1c863ce872084bb079c12e422783ca089a25bc41f096d081e0f182068407078c101420583c60812222c41b0889112e20d844a8d2b1e7c34a445f883a117a177c1e905dd08060f18200839306cc0e447ad8f321eb2223c41b088d110e20d8442918b19c4462521780f24b4a8fdc0752611479e03e91e6a3b7106c90b51bb8ba246ea8d6c4d1088d42f62968572a17705e401350b9824a0282147c5710ce20d2c907422980de0794155822885130a241cc828ea16f1244904400380064d6a4fac59b072627d445950b580ca077498592a1254942b623f92c0a13719c4904508b80e2482283dc03b258141063369208a01301c48fd4fb5a5a211427aec64326013bd61f491ac93eb22fc43348e180de234a41ec86b1079221e11b931890fb12cc270481d867e0eca403c12501fd1fee00781008fb719ac965427da4b619f2001c1a90005066e3ee8888800742d477a87fb0482426c001805d269242b2072c4ab2411000e3fd8ef5216a090484d823920f6476c3ed9009216a42b432984151dea11dc072855908a6222c4738807110e23b43f9888911de21f43fd823920f6090484d908b033601e403a827d0af23ed4045822b00060a4415692c901e1066e85a8ef50ff608e483d82412136234c0cd85788fb742d48568653082a3bd423b80e50ab2114c44388ed0fe62224477887d0ff608e483d8241213600b4045827d11a64d3a13ed0b51dea1fec11c907b001a01d413e931081cb42d477a87fb0482426c0cf80e4845707941a48673044d039682080e5201242d477a87fb04824b72112c1e5045608a419f82a881cb42d477a90ad08ee1fec11c907b03ca090484d908b0cf2089403a8fb501ca42f41a48673044e12a4156855f26b1039685a8ef50ff608e483d80751f6a003423b8415256a159444480e511de042c43e827d1eb9089677a8147005a42d485684770ca610543fd823920f60794120909b2116234c85e92b50aca2224443888d257223bc47688e10fb61fcc40e808b02ee0ca411582250cde0aac85c8fb509e227d499848d383ca4ba23fdcef5216a122c3fd481380fa48223fdcef511a641ec02d8ef50ff64d6c9af88d3102641ea854c12901f9) (q (ReplayFast.packedGroup 6 0x118c87390c70c56221c8b1841b092245bc329867d119a48fc7fb88a121f241c40f282ab03164852443d0e7218e01ac01f81250142118c8418887208e43e43278228a1cf01ac01f81250142118c84180a704f203441028605086608a48b1888721f1420e053803f024a420c86382790199420e11e9004a08f00f4315867d119e477c9099241247612e412f92aea07740ec822d23f114240f60ce9070a07721ec43c90350f1e069c8a548878caa4b4c46788cd23be467443c9035034e06648a5888720e140de36b8f8ea00b06a48a5485d8caa08e410b42f38fea1fcc909919d03ea48ec10b821907760bcc12583d90fbe0cf642e833c89cb016c11c934c89bf137c2d084e4885300ec2144ff78cc201a48ce92fb042d3eee35e870e9f73194c2378451111648fc45188cd206d3ec615c866f23ed3e7e15c91ac9f27157c823418b804e062c07e46d7a5c2429a2fdc653119e23348ef923f247213fc228435f8dae01bc2fd835f23d23eca471c41103ad0d7e2fd86d706be118c4718fb90cb206747cf80670abe2284446929f00de068c0d48f931f5e4c2c1948331232e19cc7dd48e3882a01bc231866f232e0ca40d1819d1f263e7c033855f26164a7c44688a10bf2194c98f8fb7093a3ec2450c067261917ee36b88a100de19a48cb8329056e0a441af849d08c6000c0d1819d11c613a403185fb21ce40e49a790008bf7118c00184e900c64014031846321062224445888d23be237c94f85fb0abe4c2c38490008bf741147fb88eb007614f42fd842ca00b40f480293150abe40f2471c4970e124222450c1a911c5227e01b84bf0a1e228444f91df247e4ba2471d03b0dae238c846534f8abe4c56890844ea587157c0ce9038a5730b8c18e503b8dae01bc0d192c323fe000c1af8463033a40ea862c673056d40ee03184e92106223494f903b213a410c805855f26160ca419891970ce6431281dc4e92106223494f806325721e3c33990032076465c0a3855f26294cf62a5831ea667096431052c383521b5c03791e926bd420e0318819089e157c8224f5b8a96112a054c0a904b933de841903e91c71e3c3c1908511c2425236bc8e30dae3eb2471c6d720e60d7c231819d1eb606a436b800309d240e40d188e3093a027c95090871112222c451855f2002036c67b4f5b86be000c36b81a9033a068c47184972111238e23188ff11c613a481c8f5b20e5238e839935f11c64d3c84646d78dae06a47d7878f0e123eda36bc7090dad33de0018cf70a25432e01b92c281b7198420a806103ba051c01d87dd01b623b267bc585152d1b5e1af86d70005238e03890ca8daf118c0d4819d0346238c36b92a11116223446f929f00c24ae4999904319ee4272999c66109d201843c787892076400c851855f028e4b7c0bb90a106520a6499e48e3a66641f236bc1a9012e1b5c865935e8daf06a495c8061034606749a790af20864274338878d065a430c38b92df0ee643043d7865b05321b5c471821aa69f4ae43c787890caa426480190a3092219c438b92df212e1dcc85088790f5e0a649a75351897a48e295bccbb0a1d432e27592b723da1e0c33890caa69f21ec46d86d6a19719b4865533d8eee1ebc36b53398abe051c47653338f1e41d2214c53d08514cb62af930a99ef402c2af8cf6a643190c22553198cda47b2443c065110d4bbe2e3854e82e305c43ee52df8e2e1f6a964c5c909b54ade27591ed0cda4302858c161029d429e01b92c89eb73d6c84250378a1e19f425c90a69f6b158484a4ced808a18f42234c7b8cca1a0a1afd30118f60d7c01f819d19da3e7c7d9855f00ce068c09781a91f264d247d78fab065a198498592b708a533b67da930118f60d7c01f819d0006068c09781a9269242c4676903900c613a42af844f111a4a7c8429073200233de196930a99db067463d93011f6a0d7c09781a9007e4d248588003214a3ed4001819d18f64c041af812f035200fc9a490b109d240ec81b86f3208a33d460882990b0a33b467b836b03aa332293cc03b249542c6001903f213241e419690890de642c414c933d19db32e463783e919d93ed67da806f06be00fc09780a0a14f188c22350478aba411a7dac1a9260231ec0ce81a31f6a3e7c7c98faf1f6e3eac9a78fb2a00f157c9514fb580063ed481d90a521313ed67da90a709d2401a853ccf5214e157c83c50a780be0cb48538237215e402c950855f2243223494f930aa14f0cb496690078f1e42ba7dac78f20853d6e19692cc9e9714f496e4c7b80064c0483d87092671319663d817318c933b667682c49e7719949994ced874e0d5a4f6ca6706e629f247fd27921090d7e977819d000644841af8f3b1f623e7c25f88ff1f66157c67681a31f2614f47da8cfc91ff01c447f93511f6d0d7e00192ef224206741af931903463d2c02f8003214a429c7ad9007082600dc05284bf028e14f4214887b0fae27944f68fb58b9a153c2d784dc9e973d2c81f810d09d24cb467a435f80064bbc890819d06be3ed40d490a526bd42ce03791fe9f6b3d2c821903f207a194c2748063006e3ed496450a589d2157c67a50838abe15848594cbb914621fa1afc00325de44840ce807106be24040d181a906ba4b7c02f9083218a41f419b8cbaa107420c84b9003214a41d42098629066e4d62841d32120ee3ffc84184130c52) (ReplayFast.packedGroup 6 0x411c7c7804b0092011c8b190c7206a08c431b90f9224a47ec7fa80570e1645dc087808b246f1fd48ef92a6a08f449411291790052003400788871e7248dc87c8231046a431c8a58051009a458c81a932722de411c9ab936322ed4d5e91b90f90c7e4c9c8b7865b110e3ce402d936501163fd43fa87f3025a477c8ce924b22fe0c44080820305220b1c10d83290701411e4438f390222411a993c8871e72199c9938111021645dc7fa8493064d4c9e4438f3900b6022c3fa91df106645dc25f8428a46f221c79c91fb24023fd41488057014a042c993916f01161fcc4019366844b00a4006800f110e3ce411c823f21f244948638051009a01248b190351f1e120c112916f110e3ce49b1936522ee3fd4155812d0201089631488871e72120c11f90c7224a09048a5823921f23b3c765936d0cea3fd41128057021609dc186808b04061fd432491df26ae45fa05ed17d110e3ce47678ecb246e3e3c05e936b218e4dbc8bc8239048211dc87c914b224a4dd48b7536fa24a221c79c8487208d4dae4438f3908c608fc118917921f24dac8b7807d02a94dae44384751e7102f64438f3900563b3c765936b22de4dbc7fa80570216022c3fa87f30ffe200c05e91790472090411f90f922964494863937580fa19d4112937384ee0c3410040bd910e3ce408580a500ae02f4863823121f201f4900829126cf03c4275883322ed02f64438f39005618fc102825f017a12e49b89163097e4d9c8bb5371891e111a9b7c8871e7200ac9b6917926ce44948bb91fb022243e4118805b046a431c045914b0c7e1fd410391df062245fc978924b22c54db603b88871e7208e487c91250556151a9b5c8871e723b3c765936322ee4d947fa936722f208e4120823f21f2452c89290c700ea0aac90a82b7067e0d0c3028207040a0c349b4c27107654d9e3859124a6cb00ac085935ea6c7196402e802b09ce04449b0d35b08a14d7e02b935ea46f221c79c9237218e449411f870922f148de4438f3926c6452c91b90f904724d829b1c8871e7209049b0d12522f209e495752379d9e3b2c89282a9a46e09e4102929b0c0a181c18282250552005c113825d06860eca9afc81926b749540455237861a48da215c42b08a14d6601d82f703e94d3e3248206a6570b8c1f4835aa63f153498ac59d0aed4c363029208a6130f1c8df52fb8192137a974c16723254b860be814ea55f18fc10252a78a7a10b2443c887224948de13f8200a07b157c2368452a01319a431f9005a32e0adc1038ef504093fde3258206910f401487c806f110e3fdc09f923722c611fc9574ff7a2ee221c80290f900de121423c917922c648041679006910f401487c90b322fa01bc4438ff51fee45bc031881909e2222c95390091f1e02949709177021a03c41489215065240f2970d00521f201bc09f923722c6068c81a90091f1e00cc4438ff5216645f47fb916f103222248ef90ad255f1c2c8bc5237808a126c0505009910e3fd480290f9216645f47fb916f103222248ef806f034640d401f81310142402424f849b22f221e48b150098262401487c806f007e221c7fa90b322fa3fdc8b788191112484c0d19035255e401c8bc819d035241c48a59009246e0ca4863921505964ade3258204a55f4abc81ed03d2013221c7fa900521f242cc8be8ff722de2064446929f034640d40a39008a55f04c480290f900de00fc0508ff70652465c33484a0a013018c2af81769fef401487c806f20123e3c01f81310142125c7fb9178a013401487c8557065201bc0d19035110e3fd40528033201204fc24a89010142156402280430312458c86390710826076c02f9227828e4c240bb5009a00a43e4859917d034640d44438ff522ee13ac08690090922125c8b1917910f212fc95b5005827640128d6c279040940160ce91ad22f241c4802916f208b01c49955005834640d482288871fea018433088a10abe223494f930b065a40128d6d1ad046e08cc913914a8337051c0528033082a066c45051ada35a1e3c8a551ad910e3fd40d19035208a46b4913d0c720aa47de3c4917ea35b195403080390c5646b491b88172296097c33e88cd233a085c148840b05b146b632a921321cf233c33e508380860802822d04522ee04fc231908322f211cc23f916f22c601c402280a0a1074114823c70b22ed4116231848508da45e48b7903b80e2055281bc071092e0282443d08300d60494443903b22c6401c8bc8045014212448b7903708c6067483880670abe2284446929f26160ca40d4914b046e489c87c503ba00a221c092806b1d9e3b2c81d90c7008641148bc823721f208a41558605242a081410382e304ee09c41d983eb02054116021904708c647ec24b849f0c7e43e48b79177040a198413c8f8f097e4114841c1a320694116214904510f5411e443812500d6028402190c70352452c81dc23d045e45e48fd90f8905f20544174887824a01ac0d190351fee45e480391630076221c02190c70c6e06a48a582f703ea20bc40a93372079221e092806b0142118c4435007808a12740504887824a01ac443917923f643e4050849722de19840d4819d0346452c83890072069221e44390378c9e195411490f8910f221c81d903722ed40ee81d916f024a01ac24a80a0a077194c81d4ff78f1e4012443d083014e00fc092806b0142)))) (q (q (ReplayFast.packedGroup 6 0x1ed29f2c85906014f8e322820490a70a8442984f490d31e5c3ad82dd10d21eca901c0d924054f7e9ef82a0a7c3191410153df905221429eec39106014f6e42582a0a5d7175c97553d9849609b2459c5c51165131e25784c6a7af1d441b053d5843a4a3a9e9c7670eda4f4635b86ad0c414f3e1eb93a58bba4e929e6c3d70f654f2e1b888e8a7930ef439a87a4a78703149e153c784a20b241f882c0a78b0dc41fd53c3817e009a9e0c5a909c14efe3218448a77b46d43d253bb8ea205b41ae53b98bca4c0a9dbc3fb234a1e9a9dac5af09c14ece0b38550a763082c19d48f7877a23dc3d253af8c8e111a9d6c66f044d4eae37083f1057a01d416053a98a62053a9d3c23121a54e963ac87b2a7470a149d0c645040d4e7e2968574a4ff1d6c16e820d0f6649fc19d539d91622c3a9cdc20d06754e6603a8026a72f1af49cac0c905154e4e1898748a7230f8c3d9938fa31607129c6c6d10f6923de47b8302a717240c9c4c8f311614e1e3da889b09e94e061d38286a6e714b42a6535d87420a1a9aac5c30e561e9299dd1c70f4921ae435890890cb2194484532787ce0b02982c7630f654c0e1ee92eb8eb61eca429c85311394b6e338908aa5af1d443d952d590d623ea968c6490405497625b85b8a4ab0134100524b82da1d441ad52218c7e080a8fbc07b08b545fe1f4881d058945f602d84750cc2023c92a8452a2f318fc8bbc043040945be3308216a2c71d2c3a282e326a93ec603a8fb090bb01cc99d8194909b18ac01787f50fe6484c8ce881703ea21741dd824b1099452e41892b1000f001c047484d8caa016c42e821905ba0f643ef884d0541449603b9040a18f00c4981924aa0e300b49a6925d21594126379828a9feb189c33e4f9f801e02b4910820691db157c476429780ea3e7a149c62b005e195402b87f50fe6484c8ce881703ea217410c82dd07760a4c14b884190c221041364fb9805a12049534f8f80920812090c12122493ce643683fe9d9f122433e4ec9a5a2496a443c64b20e120be02693809027003410346938c96014480240bd817a4492300c64b00a2112a19fc0ab209109c63298477005e05c63158ec8817b02f433788871e723b3c76582ad10260adc1138017001a1bcc8bc8241047e452c8638343067e4dcc1d982710d260972077c451089e03bc3008170902702f440986f322f1204e05e866f1fea221c79c882f1f1e118c23b881322dd3e3e4438f3900ae0a947c78fb9218e40d6017808e9f73221c79c827900920814325935d22c520be05e82ad0cde221c79c8ff500ae1fcc91f82b700fa45bc23b865308a213a437c917682431bdc05ed17d017a4e1c8bc882f206a431c8bf882f02423e3c05e88871e7223449588007110e3ce405e81211f1e20bc7dc517f8c56194433e42a58056015c1525035a2fe4ac4468882f22fa4e1c8bc8651017a40d48b1864b00a219f4313878f23ed45fe41781211f1e02f44438f3922fe001e0038090a2ff20bc4438f3902423e3c01580bd011d40d63fa91df105e221c79c81211f1e00ac9c391790c524a9c925903522fe4a56026831b269d47de8a5917f21f30c44103507180a211227dcc02b25653b36015865102223b2696a808c905f4e1c8bc888709163ce2090d38722f2221c79c848b024113b641781f4824344944438f390242015c7fa805b21f20154154c2ab25d504869c391790242431c31584ed22fa194405e888725ae3ce20bac11d2609048627680bd110e3ce40908ff500ae023c0908ff505524492090c04903c613b4090916f083a4e1c8bc80bd110e3ce40538077004e051408e8fc103723b3404787f3233a4c747648559031a05d48384ecd910e3ce402c805b20e243e40c691e89d9301dc4438f39020247b414886751d910aa64438f3900ae01249c3917922fa1fcc8ce82a921f213be14c885c89db221c79c802f0062431c8b1864b224a09e49934121a2fa4e1c8bc8651017a221c79c844d00ba13b4084812124ae00a4018916309de45dc2548fb8824313c42738ff5024245da276c8871e7201748be938722f2194405e84ed0052012c8b1862925ad3b2642e90f889db221c79c805d22fa02f42768ff5103222443fe8ec9011d0aa69c391791d9e3b2c13c8205055219248a5878b22fd3b268be8ff509e202f44438f3909de45dc0878a448b3718a42cd44efa70e45e44438f39005e00c401690c722c640d432584d10896152c8fb44ed910e3ce4276802f218e4a5413c912489db029c276916309de45dc26880ce89df221c79c805d22fa4e1c8bc8651017a139c96d845088571944273842a89db221c79c805d017a4c0c9c391790c52221c79c805d016645f432880bd1d923b3404787f3247e114422984ed09de139c2cd53878e1244929c2c63d09322252994c04f2651225602588c88b3710b492085c10a52131c44a859aa6e318f49b85383823a4a52044c7f301114e0631f937f861e081a9bcc2f926f14df603d8154a6f718dc92050478cb600ac0859046a6f318d40fa53778ffa023a9bac63725ed4dbe32c802b0222139c92b536d82ce0c829b5c4b10d294d9e171835aa6cb12fc0948a42905f20bc0ac52a585224a929abc32d17f54c9e4438f39005200bc10290c6a46f196c02d810f208f0a64046925f042d089691b808e817b45f44438f39017a00a4112917926de) (ReplayFast.packedGroup 6 0x104c9508e8a82e3121c152925f014a043402b8e33106e3b042fc8df3054a1fd48ef8e5302e24aa497bc6f31d6d05c601584f90b6e169405984e1065a39cc3798eb7214e3a2c95081711c214a862d285b300a2192c30087d7a1f2081c32fc30f0aa117e6719802b00ae517c24382a50fea1fcc8ef923f25423a742fc919d04320ca43eb45f98bf2195432f8eb71d96231424792f71d151f5e3f9923f00ae06d40d992a11d3a01ec0ca85710242024c3eb48378532196c2758836a8bf38cc11a87d7833e39ca2ffc4630115084e14c816f8de63b02076c1dd1006467410b821301da17fc0b787d682e308c4244865502e151762748a1ca8b708cc70854598bca0712a1bce3304723adaa11d2b71c2132ee65d9240a66b0134a114ea184724aa26fac625047219f22b2c7030ac935fe03591ce8acb159437583ad074606cc0038075057a4cd42b286eb000e01d403b806b1a9a01cca2c8e4b15a235fc01594371d4237d48be8e36a8b31beca2554379c96139c7234d7b8a46040a5bece4f08ee391a2b2c5650e0a001c00686eb18ce1bf40d98d7b03ae148428e81a916f935ee2b28705000e00343758c670dfa04f428f852316fb35349608d7b1c9e0eb41d182c11b36122c0d98b7d286e515ca254b7d98222f840758b7ca86f50dc72b935f1c8d15963818564a8af01f42a35455908e21caa29c4eb1439514603e8675268e513e8f68da391a615da54bc0e1156d29762db85ad0b4a16cc6d38db109ce368a2b2c6eb075a0e8c0038c6705822974037807900fa08ac0a185ad0b6615f46cd8e4b1cae379c7238e5f09d6159454b4a5d875a1bac1d182c118ce06a40a18d9b1c96395c70e84eb05322972a26c1b303ad512e70e82391c9d51268fe919ba31a466aa23c47126dd48360d9920ca66b04ac08150b9a1720562473c47511cd45f62af917ca54719849514c67800e0eb42d683a30b6635cc99a8d9b02163534036806f00e2379c15d8e470aea157c0d48ba59c3a379c1d183a9036638fc1ab832d174a03746335335801a16b42d9806b00ee01d40398d4d1c8e38746f381111c964cd42ba84750abe2d1299ac02b08c61984450855f11ce22248be8e3f243608e411881a51c9e37f46e1863f0932081c0a393351c855116a23847f2889511e73f84731d0d51162338e98a887182c3068026a857190c022849b2855510620e85ad0b4a16cc0d1819d0352153c6e385751bd6398c733853d287f157c500543d88de11ec73f543b836a06dc20d8045004d36362328e868137026c5064d7f9afe139c6c65439831206aa6bdc02b006235ea8cfd19f042d50de23a84811cfd35be017802b1add50d630b86c684e30174138543380ba114a8a5c68b24c1001e8a58e4f000e1e3c71f49ef883610742534007a86e452c72789ab000e50cc0cf8de7036a06dc0d49435004e106c20e8e47094e157c4f75435a86a393aa1bd14b1c9e001c0cf81b50b5a06dca0d8027286b078c0f28dfd1c3a08cc4964007a296393c0038e1d11a61e0c72f543388c611fc2428e431c964d6e321942a800f001c245847f1a9a01147214007a8661954a188d730cfa00a446788d123be4ac49ad80071a9950ce11982391bfa010c6a6535b808a010472188791b8522f69ad88bca86318a43158e4300a237f2a17c1f9050950b602e805b00b2391c70e93471bcd4a2e0da81b70c364a2aa15c4cf088d50a602e94278476023aa12c235011d4c1e0da81b7260d452e37d89aa865f0cbc5f649ab875a0e6c14589ab1ca635cca138e43008a35348a5846308ea122ca12514b808a35340288dfd04ca00a42d685b3229608fc11d82311c9e38fc70e88d3242e397c2bb8de70ac22bb28a5d14b03e5509e6b98e53135616dc2d285b30846130c271942704ca37f40268dc30a9e14f45a75425a84a393aa13c5a50b6e108c2718d731ca6130c1cd83ad05162b9aa12c1551c8d4cd61789334935b118c04849aba84a509c1cd83ad051616dc0da83a30b4a06dc0d98e531ae6395c6fe89ad04ca138c20d802703ca0af470e89ab0532041c6cd542787360eb414585b7036a16940db8e531ae650946fe8265135a1384271841b004e079470e898f04661bc472749ad9bfa09940da81b7135a13042618e4b1c86106c01381e50c1a3874223849b1a9a08c44c754259ae6394c2db81b50b4a06dc0f19225004e138c72184c312a9508e0da81b7040a078c305802693670f541fe49ad836a06dc4d989b5004d26ae0da81b7135a26ac01354218212473aa0fc3110405507635586b50c41506e210841d0ae950662df93b686730f4419c83fd282f217c43844358f3e1a442dc41918a3210d4255418d831a064401354158a321ae42e8852d086250242a691810e79504e296854ea823095c160540f8e721cfc3105199849603848cc540d8c2218143a5540b8956128c33391eca3330f843689198a5d70f74975480f901e2302a04c67f280f1154250426f8b5e16a42bb426b84de0e1c1354bb18bae17645d85405a2b23cb42359166a8071a3425b54019df242fc11c907e858701dc2be42bf85860e8415f53ff8d72136a9f4c76f27d14ff636882a0a7f70fec9fcc4030f65340639687311a014fde88392d121094fd6425829aa7e719cc11353f18b7e22c29f7c24b11c94fb629a814ea7d701d490a53e983120d6a9f3c3e30bca)) (q (ReplayFast.packedGroup 6 0x36b40f28e33075a0e8c76082c5053224ca402c171239d1bc60b78d8902e203bc75b80451ac6473c6d6848b0bf3042c50c417182e205be04d8ead026e03bc75b809b1d5a134474585f9005200fc02480471ac638446eb823f215a026c75684d11d1622143f3816f1ce6394c205c40b241917e60778eb701363ab43788e9d20823b04328841d09a23a2c31481b5036e4c1c0668803004e0c9c12f8e3303c636b47088061053200f411985f88de303bc75b809b1d5a13447458629036e394c37888050972201c066825f04f2384401e937b110a1f9c91d823f017a358a403c6f101363ab42688e8b0c5200a401f80492482358c708888500ba08fc9bb48058de2026c75684d11d1606dc067803f0092011c6b18e111bae017411f907089a3012c26846f181363ab423b84691ac63a2c01f84d189a249ca149c3ad073606dc06780d300920a1a109d1cf1b5905c64d580f18136050475640ef81363ab4077809b1d5a03c44198e9d026e473c6d684f10de23b020b7c637036e48ec9ac825f1bae011c06640f181363ab44198e9d01e2358c23a8b4081e302f4077c70b135502f6099803f0141026e04d8d8902e2012c07780f102620a4c050829301de03c40b78dad04263a7427483ad074601bc71980bd1d6e1bcc76082c5053211b463740bd81de01bc719829302de36b41098e9d09d202f4708846f04663042149c16f1b5a084c74e84e90b5a03bc0b880bd1c2216cc24e8eb7052650ec037806d1c6637cc2ba82330abe30a2149c46302de36b41098e9d09d2018c0778171093a3adc3298451112220f404d8d8901e204c405e8e110366079449089851c660374119821681e313e4077809b1b1202f41d6839b050e04bc078421382e2026c6c4804b01de12440389307241103be6b1848702e2106c04d8d89009603bc4018e331ac6084c729816f1b5a015c08780bd1c2200bc69d81ad011a48dc14992f71d8103be729816f1b5a358c02b810f017a38440178e9d09d211c40778e7326c2197632c86610cba3b047198ecb055a08aa077cd631d3a11c40b78dad09d2394c08780bd1c2200bc0d9823b24ae19643308ec11c660ab45bf8be301c603ba401c1b5036e079403e802682e3394c27c85a50b6e136c04d8d89036e05c401f8131019d05c674581711d3a11940b78dad09d213e404d8d891ac6043c09a84a3150505c605e8e111d1618dc01e84f90b4a16dc26d816f1b5a026c6c481b7100604244028d6308fa015c109808d02e21fd412f91df01aa011c7dc8dd6900b0eb41cd81b7007e04c414380d4842702f41098e10900713e42d285b709b63a2c0b78dad017a384404d8d8901e249cc12f803f1ac6043c23e805702e2084e118823f047638cc75b82131ce505c631b803d105a48ea0b7c16f02e117e68cf923a82e3026c6c48e53023e02f470891cf00d6358c03a8e330462394c04d8d89023e06cc0b882af020505c674e866100d2394c04d8d89023e473c0358d6308e206cc76084e7254a040a0b7c09b1b1213e4729811f01e206dc0d98077059603f2078c5b70b4a06dc06980cd0096136a05ec09b1b1201240db8e5304f204d4066409b8166026c6d685f9017a05c471940bd817a358c105809b1b5a03c4a1b8e53100601dc74e936302dd200e04d8dad036e06cc09480fe81e303c405e8d630222026c6d684f90b6e169405984e1036a06dc40189ab244a4d9474548038056016c04687f3247e46740d9807700e63a746f9866124e2114c0b98aa68fff01dc25440f1817a358c0158111013634ec0d68e1101e23adc244823f0c561ffc719805b1d9a213404647ff813636b40598171836e06cc03a89ab055642a2078c09b1b5a02cc0788e3323f601d400340f19c2203c474585f9017a358c11881708bf302f42438d6282e302f46b1805b0c7a00ac088809b1b5a13e42db85a50166138404687f3233a48fc0b884471432003409489aa82e306cc2478e9d0cc249c481e8453042e0ca46f9855905222172078c0bd1ac600ac088809b1b5a11f49ba8e53110a47ec3fe8e3300b608c404640bd813636b405981b7036601ac40389aa813713e42db85a5016613840da81b7021a02f46b180f11c6605c427584e91d823a7420e866d00e217e490489ab1d16125c25f8eb70136009c09d891c8137010ca2d809a8bf301c4022943b0922183422341719ca602f46b1810d02762872078c0bd1ac6043427c85b70b4a02cc27081e500de50ec4d58e8b216612fc76084eb02762a3205ec10d01b213e4059808102e202f4003814300fa517474e40bd82e200ac08680a509f216dc2d280b309c202f473985f91d8213ac07887ff100620141208eb7105e3a2c25f80ba905f476c231848f26be3a72402c4f90b6e169405984e1036a06dc60d84bf1d16476c912846300fa4dbc74e48039c2208ec56845f982e200ac08680a5090e03be156805723fe515c03c8e9d1be61054274808b0fea1fcc91f880301dd084e90b86690b5a16cc03e944e817b04340b8802b0b5a16cc05e8ec128a23a74238935e817b015c06c84870cde0ab40829457045637cc74e88bd017903c6444880500ae13ac078829128ae3a74238881882e300ac02b810d014a13e42db85a50166138471981dd0bf237cc0b88235286e08c47398e531c2220bc6eb8213028e20dc3ee88050de603c42758ec0906f) (q (ReplayFast.packedGroup 6 0x3a7474584630fea1fcc8ef923f25c649a44508ec51d96196479d87b91d8103b601a80810122021425380ed01063844118823b1c66485c73940ed81223a7402e80851d16020c7088637007a00d42318197044a375a048c0851d16020c708803d006a118c04d8ead09263adc11f80ed011e03b40488dd70106384404d8ead006a124c75b823f010a3a2c31b803d03b6104c2318d3b036a06b40d987f523be484c216924103ea205c29b85c10a720bc41dd816b263600346c489ab04c202dc25d80b50fba0b7c0778dad01e2282c09681971be504b60dd81bd13e903be09691ce81db02446eb841d01363ab402a805b00ae38cc6d68803239e011c09689aa8123020c708809b1d5a00d42498eb7047e02147458637007a118c9539071110a015402b87fd1b5a50840484083810a3a2c01a846301363ab4041800d00520124021804d1356358c6eb80ed1d3a124c75b887901de22143fe84e5011638cc02b8547055636b2077c0830086358c00680491b120424085821281db026c7568083001a01244d5803500861134042870b094d020e0b781e3010a3a2c01a809b1d5a06d42d685a50b6606dc0418d63092a3a740768ec50a9a14ec07780970332009c6f9941b287d03be04d8ead006a020c6b180ed010a3a2c24a8e9d0ca618a40f18463036a0e6c1d481b71bae00ec953887b247e22846f9806d004e182c10381a1064103b60418d6320aa024a041c0851d1618a433c81e3006a118c0da81b7006203b474e841d1006009ca1b805520e2375c04787f523be10b4971853701063b12076c085010219e401a844d094d036e32490f8810b026c75680851b1204dc268408581363ab401a848d1d3a126c6b1805d09323adc3298463036a16b42d285b3036e0214708922500a2192c06d8dd701da50dc120807500f239cc6d68df30aea43e42af819b1d8a154429f89fc81db026c75680350936358c0428e11036e06d4912802b091a3a7402e84991d6e194c23181b3011e1fcc8ce923f114211446f9807300f236b4719810b042e03ac4038a0a81b70214708805101363ab401a84991d6e06d43c48ec50a96020a042c09b1d5a00d424d8d63005602146eb804f01363ab401a849b1ac600ac24c8eb701b61e2476240db810a375c04d8ead006a126475b81b50a9605ac18980938f1e39ca042c09b1d5a00d424d8d6309323adc11f862b091a3a7402e865308c634ec0d6934d0fe61e243c78783247e3b147398ecb286622842ac82f30a9238ca01ac0ef081600d46d6807700d60212044c63505fa13b201ac40b01de00d46f9806d00f602166b184751d3900d60498e8b01de003404d8ead011200d46b1802f005638446c4864b119100d604480931d1603bc006809b1d5a0eb41cd8085026604fc6c4828b006a508a042c08901b6102c0498e8b01363ab4084808509a2358c6c4803302e1022604d8ead0112358c076813d01b703bc03880db1d3a05b471985ad07460ea42d981a90aea39cc1ab855f065a29d2076c0ef0112358c0388e9d082a036c71981dd01263a2c02a809b1d5a04242688d89014a06a40d18e731bae157c19692268113024c745809b1d5a0224084810b09a23622044c0db01363ab472980890e1650da044c0db01de38cc0498e8b00aa026c756880709a2362405285f901da02222fcc1b3145203ac52240db881603bc04d8ead00fa01bc74e8d6308ee036c75b440b81363ab440280ef0de201d46d685f91ac6102c0498e8b01363ab42688d8902162902378c5f91ac6102c0498e8b01de026c7568e330de236b4095807700e6134474e8df31b1200ac8be46f19c6617e46b1840b0366024c74580ef00aa026c75686f11be601ec74e8661100e13446c4802b02160a9492b8a2d0fe603ac8ce8216900f026c4028eac8de338cc04d8ead0de220160a08e528de317e46b1840b01263a2c077805501363ab40d984d11b1200ac08582a5014a1fcc8d180ec8bf3102c0d980ef00aa026c75685ad0b6601ac037807100da04f46d68e331d3a37cc2ba86610abe22845da8a871122037494b440b81263a2c077805501363ab42058d6300d601bc038806d027a36b47198e9d1be613440d181dd0cc236240cd8dd68817102c0b7c16f1d6d102e0498e8b01de00342d285b3047e09047088e730c96081c87c865f089105be04d8ead01b71c2c72940939ca605bc077809b1d5a16b42d981410126358c035806f00e201b46d68e331d3a37cc2ba86610abe2284543888901b605c60d18dd6812705bc21180ef0b5a16942d980931c6601f403c8e9d1be605c473981a50aea375c2a7855f0a7a33f20b8c09b1d5a05c4120870b1d6d05c60498e3302de03bc03c8df300fa3a742d685b30abe15d460a4093806205bc0778055081639cc0b88235284a37cc3fa87f300f6477c8ce923f1d3a4b8c049878f1d8a3b2c75b86650e2e23d2205c09b1d5a0504205417182da05bc10583a3075239cc1ab823526ad05be0b784811ac505be077807108ce3a72077c0ef1d6e1bc4745847f02de36240b891cf1b5a20142fc8d62900b20143788e8b0b4a16cc020854f1bae14f45a1480582e2473c3788e8b01de3adc0da81b71b5a20142348e9d083a41044038026900b05c40b78d89036a06dc48b810b0142358a378c0ef1d6e06d40db841b0de2009c402880720823a742398948900f) (ReplayFast.packedGroup 6 0x11a47414539801a00fc00344ed836e0a0c06642a59bfa390c01e82a489a7391c72b806b1b3613c414c8be289a306dc06684cf8d7a033a25dc07501f9122600e926a854b03bc01a81b7019e033425c825f050637f431b924123ae48ea02bc0350df6015a0d6c11d1f81015e01a82a500ae118c7ae84ce80af015c72740ed83c601240134057854a03b4006804b008e03bc7218dc3035a366c02b9070835b04740d98fc081db0a940d684d1091203b420e880301de13b4046805709a5122601a81b70212033424491d70975134e269808c89db00d43fa91df0975134e0da81b700aa016c0138d99023a2452268c0ed083a200c0d682a501de06dc06a927304be0424268881710624ac4046805b00ae04746cc44d1806a06dc06a82831bf906b615281ad006903b615280ef006a06dc723805d0ca603b40d6808d0fea4ac48ef921311a2122425d80d5286219f225dc4b909a6136472592391c851226077803504be0a0c40b8dfc835b06dc24440ed80ba00d40db810901da00a401880cf09b2390a076c10901de00d40db81ad019e03b406684b909b2392c12f82831c8648e46fe88850fce205a0d6c1090ca634e405980ef035a012c02494311c8637f425d80d304be205c4158831247e220c2288453248212bc2ed84ff0b3512ee0258e430ca603bc01a84d31c9617ec9694489805200c40178e431bfa136414180d4854b001c24480751c3a122415284bb000e01cc0778e4722fa379a244c2a51c8e393c24484bb805635ca244cd9b08ee194c003805518ce03bc04687f3247e495c01a88190975102e3149240854b0a94003807d081601dc00680ef006a1bb426884891c391346246935a8913395c6b7800700aa319c244883b25620234267ce4f0906390a244c65b042e0a646cd440b800e01dc03e805501de00d415286ed05e6395c7218e1d1b36393c6b98483208d0bce24681bc854b001c03b807d00f6006c07780351c3a366c7278d731bce392c32a802b091248dc1528e570fea1fcc958868b0cda477c8ce88d1214e4aec7218e5f117e3fd472d41bd899e476a077c035037a1bec077944b081604b4003807d0df603bca25840b025a001c03a8e471b360bcc27884bb89d2395c3768e4a8817393c11f8dfc81df03bc6a642f38df609845be8e471c9e50b411f86531bfa1144096889118ce35cc3fe802b0115098672782411c7d04b6024812c844b38746fe82311a99084e0288082837b1c0c01a416f82de357c6a482371aa105c60de81711abd066e3b7836082df05bc0cd41bd837a38bc1188e0c837b08e411f8df8833739bc11c8e2082e335241198d4482df090411a8e2e8127024c754412d8c8a0a0c10240ef833a068c077812d035206d42d685b3036e05bc0de849f093a125c2ba817103ca01bc01382610336084c112419b8b6616942a781a91b6e37b429e8de707360ea40cd42618b6616942a781a907360ea46e68e7f0a7a391c0cdc09103360c7417b89c8844b16cc2d2854f036e06d403781e5004e06cc2af8a01124a261c11290b323f627dc06f8a5c844b370c29e8e42833702448fd835e82e316b42d9857503520e8c1d48357033605c4196822f04c2157c04b822484c316dc2d685a50b66391c0489310844b06d40db89d313aa009a0b8c5b30b4a153c0da81b71b7e38a40b88e24837b06a4096816f073616b41d485b3037a4d24050806b00e215d40cd82251b7e3664714855f1c3a0244379831d1bf238dc17b84f1194908960cd85ad0b6615d40d483a907460d5c1d6832d045e089415d8e471b36157c5d28a74844b0eb41d181b301221bcc7038d95058a026c70a419b9bc608bc6f380911bc105be0cd816f269201bc109c13b025e001a0b7ce2102de06f609d81bb825e0254003419b9b8e37ac0da85ad0b4a16cc0db849d092e153c73185751cce05c629e855f140227fc04b802682df37ac03281dd1b8e16b42d980a100d601c46cf85751cce157c330816f28563d747358d7708da066a0b7cdc70b4a16cc2a78e630a7a119c67e412d801a00fc37f800681df06a40778043025a05bc7378e0d045e38ba0b7c16f047a08dc6fc416f9c0208cc710412d80860114096878f1bd6371c006803f000e42cc73b8651008a398c01490ad08fe21ec91f931d1142399c2a3855723d20aac19485591b3e04de02f930a825b0e6c1d4831d1ba639bc70682f71d0e374c2d285b30a9e14f458a40ef835206d41cd85a5075216cc0db80ef1ba639bc7278091063a383411782f71c5e0794037943b004e3a1c2a7853d139103be0d480ef025a387411b8e3e825b06d40db81e500de50ec0138007083a04bc07680f189420282077c1a9036a06dc04880ef047a08cc71081e500de50eca20802681df16dc0da85ad0b4a16cc0db8de11b76380411b8df903ca01bca1d80270a9e381420e941b0a7a50fc98840ed89a649ca04dc29909e231945c940939b1a3a62048c043010502160da81b72885020e13d93e2806b00d404d8ead0122358c24a8e9d093e3adc3298463010621ec91f88a11be61e3c0d08e72810700d404d8ead0122358c24f8eb7010a3a2c0418e110c6e00f423192a71bae069c049409181223a740428e8b0106384431b803d006a118c2d685b301da37cc2ba855f01de50a47398e530cba50cc44491df1f7206946eb40ef806a02040488085094e))))) (q (q (q (ReplayFast.packedGroup 6 0x182c1d3839904ae0c8418f804d1cff05740134e7785ce39ce18f8321009a0812737c7a71cd7352447e4e6784a20f1c8e682c126120a1c0f280a700ea0a4c0fc90052352184c731c2e5004d396e2f6817f0391395e1e391a923820b9c3104ced99da2ce2727c5cd086231942a64e43a3fa0f7c9ef4ced963233b472786971c85394e05780a709b9393e34b83b906c60e0c43788f30f4e391e2e28b529c870ee41b1838310de23cc3d187231c6f30a47084d8d8eda3632719d1ed095138063f688749bf30af470082c099db2dcc58c815919da37e2714c4b109660972676c3630e1a0e0c43788f31c5238442e6843102ce33b2717c3f10f361db43b38e209c530d8c6fa4e21a3824ccc1d94e0d87aa0f445d34df996e62c640ac8df906c60dec0cf81a91c1a37d40eb83931c42128c26f807725f9389602492ae9c430ee46e683f910de23cc6fa8e158862384629c8b649c1b14646fa4dcd87a637326fccb73163205646fc81d69c0f01dc2534e0580ea234a700c075232d37e637083f106c617b47d2819f039203ec46982bd074e0e640f3825906f606a40d28df50a321c3c340867f1bf21de4a0d86209bf31c5c3b28325109a502a6fac38310de2d4c6f6c8f311662bba4f7cbdb11ca30820accb3902b21c0c4f74dcd87a231a24f7c69707720d8c37589ef1b9a378c6f983830df621bc7e988f30f121e8a4f7cdb70df61c041e38697006a1e6c1f991c10bda27bc3e04de789121884011810093df06a44f786710951378e1f891f09b9b1e6c08183f104a237349d58fc09b6f067c1c949ef835227bc25493d100ee1d948f64d7b85ce0eca13ec41b083a12820acc27d02b123b606e81c4837f05cc0df47bd8c1218143bc427d8e12075c6f383c70f3606cc2f683f31bc61c340cf87ff039105666f387bd1af619fc3838158848f0ecc8e082550c4105661b1838310de23cc33c8463048e040c6f985391fae3f441bd819f034a06a41138fa11f2a3b9c7de8147005a196c0ac8811102a48fc440892504fa3f3c2478fcc848f0d8c1c188710fd221cc41f880b078e1e6c23181b3037217b41f987c10ea208ac0cf81c9034a37b46db8253020201dc1d383c715ae1e44391832503d609cc123824302223d347a18f711eda051c32d88ec9b6f0f1c6db4ded81b2434488d9059022a405c32d80b3028e0a2c129810100ee23b48884d7b8e1e13e46f3836308c60e0c439880b1bda35ec6f98fd3022a02cc144878906223f626f9cdf318fa037c5ca4ded878e06e42f683f30f8208ac0cf81a50392036408a811701660a2c14482530622040403b8ad71bda08e43c490d49bdb444c869905b2032198499c47bf83f60a223dec6ef0dea1efc3de8ded03ad37ce06e80e1178937b66f383c70f3606cc0cf81a903921ffc254830500ee0ecc6f5c25302011d3e3a78c2a9bcf0f1c3cd83f10dc20b2c12891cd27560a1c18288d3235216b43e047ffa5061ffc03592829bc70f1c18293689bc3012c225471d8e3a18826ebc06b0725374e03792149b9b09441e38035235e0a126e3c3910539370e21884da9b7f037c2f181c49b7707e41444db7850e36b618283b29b3f17b41f987c09b331b943104d95860a0a326c6c7670c41131e05b84ff098d29d63518a749b1302dc08a4d7784aa4daa6b9c3d1236935be2ef81c49ac70f540e24d518dc64daa472c3b91166239447e838f1a931fbc1ff4d4587d60eca69dc2550d2934e61b1838299fb01248d64ced89b616bc2a74ca582e6177c0e14c658b5e136a614c431176b059c2a94ba585c606041ad4b93886619325bec3a705192a1e184828c94eb02dc13642a185422976425886c94030f1c16581fb13ff094414349fd8db61b7c31049f7836e3e7a44fc465113d27d63cb8ff889a711a426941bb88de06ea4eac6551be9274e1dc94188daf016ca12454788f61b5a049c547012527261f693e8935717848cc49878bca4e424c2c2d5272d139624584e4929311c49b1492580ce40f2138c23f04e113be02d84ee924300ec953452b883214aa401c5e510051bc61ee86f0855301d415440bd80e202f248ec03d26f5245e034916e922b1924a0f49018b864f2247ac48125c5232631f8206917b0ee48d3485d8f06499a214c6470851213602892b6906f1274676482f80fa2402104c051041120b61f1918d2312179440181c30ea205b42bb4807a7ba099a402c8fd0fde4772401c3e30f651bc62ee93048ddb0edc1fc469386d60e0a32ec0a5006642e231acfc90f6517ee0c083eb06ad17e615e82c1014e4e622edc3c727020c7a29cc3b926a90e4e1f9933086570f4412583f907260cac14d44d5899213542dc44ed8c82452a269c0310c52194c04787f50fe6477c91f842d0b0250ca268c11d257902f624a80bc8857191414082048853013c7ad42a58ce6465a13ed0cb1e7a09f425e8fd5025a3eb401e8637085909f621484271f2a18dc3198fad252a3f6210bc06f0ce61a4a076c1b5036e03b20ddc069085503be13e821680af01cc083403580ae35340dd8539006a03bc23184d1000e49cc27684d90549134604b80ef806a16b42d984d1000e319c038806d0aea03bc7278e471bce134c2af8a8689a75114a1584851c9503be268800701de00d437483a300de0eb403582bb00e2134c70e44d18a72134401a459b833a15da2a3d43d1d2a) (ReplayFast.packedGroup 6 0xeca8cac2b70ce642a60ce835a8f6f336436885e1215246543db520d91ca2ce2901c03f0509366e0848ef51c2a06dc01a8c67004e1a5c0658292897706dc25d8d9a9c7f38fc9018fca99db0f1c1d98ced02c649ba901c3b300e648ba8ebc2510576473406c86c923ae51628fdcdf923d319a415e51e780de43128ecc06f232d1b6e50086db0dbe27f43ce8e5691cb0fdc47251d7a3164f9a372c3f10dc946de1f791a894031adc500511b87de1b848cc8df8a1531b448545111a7e6479c90a80790af142a607082a2a0b70ee43d24fcd8ede1f02708c25107921aec16587ad06220a1a4f7c86d07052396472905b13de0d8c1bd83d7236e44424f7d05b11ca27bc6f183d707fe21b48c6918921520b8c7e68e109d171d4440149ef91ca27bc82d4de3876e2bba4f7ce8b16092396472905b06f6475a472c8e5021227bc82d88e523ae378c1eb838310da46348c482e307921e6458288ed274a476439c873f22362af28ecc2e307921e6418f81fb157a2dac2fd83eb2236035c03a8611056d475e71983d7070646de436918921532ca43ad90a90f6527bea26825107921e6435d82cb14020a1c98481e303f2075c1f791a905ce0c2c8dd89ef019e008c4fe46ab8d564daa8d7c16706452df61e38b7d06391b9637286e31cad46b635e8288a34f01cc03581aa85370834125829aa3470fa40d981810bf60ecc1588392a33f177c8c8519987e21b9415e86731b3d232e1f985ed275a232c6cf516f87420a32472c8e516e1446e0d981810bf60fac1d9835b0ce6095424482b6a2231bb457750bb8d7a0a1a82dc8e516e241663e18b72a0831b243a88d9e94bb17849c648e594ba23941b183b907ae0ff4436918906f641626e6c04b0a9d239608482f111ca29741bd8b7315ae2d1c8208dcd01b236da80bc3d51b7d056e2ab857882af061c22b8578800b056c00281569b9b38341dc8b29168e2af45ae80df1b99297652e83b9202e0f5c82d82e321760ffa87cc80321c3462c0e150bb87d221b48c6918921762af42f290cb9006492c0e150bb90da46247e650b9910e42b62cf85af09c542a62f08b5ca0e30fbc06b505ba02e0f5c1dc83ff10da462482ccb2916ba17849814dcd95ae140c6e6504782ce0b940bc501782120bc4472901716e6411c5a38ad7157a2d7406f9040a08f06041c980d915ae2d1c820c08716ba140c08b880b10e640f61bb8382a02f2dcc08481d7077238cc1c18ad710e6202c5a38b29010e2d742819017022e1c3406c8f09033a0e4a80bc08702120f441b58dcd1e3603647fcc19d0726075a7fac1e91cc53f669f3920328b13f5e06c82c09f9b0fa40c08b5d06b6178496b4fb1898644aa760c59d278123b62f288ec9d172bbc4d58b5c9b9b0dac04383f91c02045a0bfc17f217530a603580a094bb29743d087d494bb30a43648dcd240a0b8c2fd818104160e4c06c8b0507a60a8c52e91dc9b9b48147608c2899db0f1c1d9831d03f249ba614cdcd18520b8c4e48e8b1d960ee41ff8b0510da46346764e8b85c617ec0c0820b072603645828fb115dd30a66e68109240a0f1c1718c28909346dc41347ed822a1fb44244dcd8212075c7458b29160a367c6e683b907fe21b43a88eb715ad05e60bc93a89f3f0fe47cad18f03853ade42d884b041a0dac7e64ced957a33b45b54e8b96ba03845824e5b87be071270ac1b505ca46a26f6c0fb1d15131e45992d5098d35be7e593eb219933b606e83df1add30a61f6879b036617ec0c083b30726094c03a810091cb33b458c8b7311ca3e7c0eb8e151b9a0ee41ff886f11e637b46144e159d823adc38187090e1a3854719c3771f2938566cf8dcd07720ffc43788f310da216c4258e5b160a38cc3388e15094138ce6cf87511c660e4c06c8b2915ae08347e6d39b07220a6a72dc3f30bda367c4658ad71cb619c45828b29041a438486d90d91fae139c6864e5b9b3e0fcc0d9879b078e47042f68e330726396c3bc8fcd04aa1a543ff83b30b5e12d41848575020201c40d54fd789fe2d7275bc3f30bda367c4658eb69fab14647dd4ec187e617b476086f71d6d3f3e0fc92749c67060c0bf819d1c653f361e38de703f61ffa72dc3c707e606cc3cd82e70e2e0ecc190831f04a6059c3008e5b02013f2639187a49f730a3438182849f3f3e7c0eb4fb187a6477412593f510d93e7e17185fb07da06041ad876d072601d415b4e678e8a0c82353d1d90d4d27be1658a011ccd23964f78b7307722c644728e0d07fe21b48c68e11957a36fc5ae48e58dc20fc41dc8d9f1f3e2bbc4728b2907a20ffc43788f3185338445a98167185210c42e6851923de1c8c2d787a30d2e136a7cfc2cb04a247343398df89f2b0db460049ef96e633b44f78b189ee317346e149ef93de075a71bc1c51beb463479c49ef93de23f43f783831bc70ddc56b49ef8dc2367c6f182e3077214e42fd818103ca0e4c15889ef1c6e1c8c3d1869716ca25cc6a887431b1927be6fa837713dd3d6e21884de9e9b0c8c42685529bc70b8c37083f10f360b2c12891a91bc64eac8e74ecda31e0712263c5c50d46131a765c3d307aa2e52762c3c7074e0c241424e5b812e381c72d48cb845a232c03a83929d833ec4465807903913ade5948b051d322b5a756c66f1d3b01e415b4e99841a0dac8664e95874e0e641d68e209d1703e40134e838c1a)) (q (ReplayFast.packedGroup 6 0xf5c96b433985ba0d9419c5429803e00440675425a31a46247ec5423876a506aa10c1810ba206cc2f5852d258a1dc42dc84b10e7913fe25784ff09e9507e01f80cea75b4eb4436541b87ae0dcc1fe48698eb621a29f2c3d107ae331a406c80d0705218e9f28862a76306041c9486987ba0da416e81af0bca200c4c38869120a0364124885f27620aea7e6c7170ee91cbe1f68fcc8e4f1c9c3978602a833199c31053fd801a04027d0c3eb1f414fd638b940d0ee94fce2f5819325894fa61e986eca7bf087415d53dd85d20eca9eac2872793012446453c1834612aa9d6d18d26c14e9e0218206854746348c490cb074e3f6214fc2a3071e0a7a7adc5191eb54e6611d8fb6a72f215c1804fd987c63f62652c3db19494e463028746a71f46243a893cc9fef01447fb538d8c761d1a9c3c28b050e3f7e024934e9e370124023831c9a671d6c3ae8d32909f213c436410b9ef23c6c0858fde9b330edc13446e38dc63662136c3b704d948361e8875b0bc24fe41c140fd81fa48329bdcfc100ee01ac25253778642013418f40d1802e0034068537580460054066536f8bca0f8c0e1536987921d042e787aca6cb068c9a65363807e4d229b0c3e328b103f63e880fca6bf10fc0b491eea6b7173427185af0aa94d6602284dea69b1b94021831c923b118c48e40fda41a104407e533988aa12a299ac3d107f1098e13187a2a66718fc31d8322a6630f5c2f083fd08064c0a07ed20d06fe03f298dc6c901b20afa983c6170c1e1de2982c52d25fb10c48f752f783fe0c8a972c75b25c7037c4c352d791861ed296ac1e703ca0af295ec25701fd4a969f383e30bca4e3a776c2c1057a01d47e04e83847e3c22372c31d23ae081207ed20d039a03f2152c79f25c903f65b887cb01fa1b245b98abd16ba0f8c9f3918b1b7d03f695282e31dda1b941f383c101fa1f2c56b82a506420c7c7398197034618fc9ea8c01266a3a0c1d942a5877e0b8c372872312de2dcc4b98abd054a432c10f88f111664d543d18b5316ca1a5c3a1873b0c4209649b552a5839a4a9295bc52d0b9a10c42a652a58f964a9455e80df16b94aa6911807905754a9e1ed8dbe86670f742f288030666070a952d2a516e6261c55e4d7b8f3a35ea952cb290eb62dca911c2c1057619bc8cb4f138b9a488a3a7cf130e9e042c0878f6ea5431c943ec52978e2e472c3a2526b8a6a16e2933c40324730edc1ff4f8fa3ae3e3c18e50cb8bca0f8c8c691892195475e18e8649064135161718d449b1313fc6c45195863e19147394e299c520eca7e8c5d10d721eb2427d18910051b9690686e5160a0f8407e8aef0496073455e88ed104e213c7e88b5ca1f30f5c1ff4f0387c23c0a7edc24b04cd3f4e2f581c89fa30f8407093fc9f7b12f448e4fa98b9a136a7d0c5eb0326072279ec6710ee93c0e52e8c569dff19cc3ba4eed81fa2bba774c23d21a53b9e77f8eed047a3c0a355c6d90d5538762ce854e9be716c42d1854e9baf04447744d9b89fe35fe070811491cb239484693a71e2123964728239047e41ca6b7c2311ecd33b62f09386941301ac03782ba931706149ea4989874e0c2c14340fd81fa4832472ceef04663bf207ec7d101f91b6e1e381f924050a962f283e305c60d64267875102da43e20acc57900de0a9207ec8e51672101c906837f01fa0b1c0ac81e50db6087410f8a0112e6366c3ce879f0c411b6e36d86e58f962dca36dc0fd058e073456b815903ca0944372801d00ea01bc16086ef04c21b6a372c2c7232e1b7c339905701b226241f1945910522424372498997022e9c1b7875b22111b969dc8b2882b30dfc0ac416f88d23ca20acc0fd058e073412882bb239a04244c48159003a006c03587cb0dde1b6c0b78c3882b31b948e781588dcb09441e3879b01fe473c7e08023050a07ec372498984a20aec8e687b71312262c5c086ef0db635fc0b747b787c6475a267c2e306ad05665048a070db503f647280fd02b20dfc3db415991ca33b491c80fd18da35bc5b882f102121f540ac8ccd010e06a41bd84cf196d35be4728ced181535360368dd699db0dfc07e49f7894e1492267c20d1df912ee267828481fb483407e9239039a12ea3a7cee71e7a04447e844bb878e04247d4874f05c633b41ad8ad70ce60adc03a89f70e0e38746f984bb1dce3f2c7e883b3047604447d682731e7927de6f98ee713ee3f2a130c2611a9933b61718fa9078e01e40cb817b056e0c7456b86130cd207e49379307076630066a78e41048239423a7c20b044e4fcc90a93eb0cd201e46768c010e9e3e846b783311fb533b66f98cec9f53374c03782e323293c4e7738ed9021a3c3a71fc745063d38766a78d9d021e3932676cee71ade27de1208fd281fb2c147d49239039a04241718357033a0d641e38185032e06240bd831d06424b7c56b80fd1c82433488282991c7d03f60fd810924ce03f44fb8e1d1f7a33b406e898a93ef08d477382991e2503f64fb80fca4cf387c11a8d4e9f5348e45828b29039a04247d48ad7041a040c7de4fa98e9e03745d3820d06de43323dbc37b18da08ac90a93eb196e01e48888ce30eba1edc5d780dd02e63ea23dbcc6d196e0f6410588cb0f6e339a92fcee31dd208f477552578cca1dd2925c06b0142003c07e523988224832870c5df07c61bc40b990e0a45f0f849d252278612) (q (ReplayFast.packedGroup 6 0x3932aa1c7891cb954ee3ce87992a7555063ce87990f1254ec72e553f80ee0402a9ec7f3247e49942ac8776aa770c4469655398f3a1e6c3b987750ab20ca4965d2cb24c950663cf879d083a5062942c04904f2047c94255378f3e16d41d885ab0b463a4c740841d249154d6015802d1ad954ce3c28120aa63130c920552f8dee38e2a96d52d1aae11d4740552d88ce12046ac552b88e639a2a94c47f090a3a1273ec7830f1e39f2a93c47308fe3a02a91c79f0f36548aa92ce2d00d23a5aa91c66d0dcd54863cf879d03c6106c3258620a92b18b429d84bd084d32ee31486271d21145625e862f19761452418c06f29292046323919281df195407747e587aa176486745fd86da4cd2217c637085d054e0a3803902a620443f2919d106217f40fa4fdf86223f7a1d1c3a907460d5aa8fc32d1389547617c951b8a7e2fcaa8cc329233a49c2a8bc279109949963309264aa2b428c29d9096a7f30f5c2ee93f921f152062eb948127993c861ca8397118a20bc1ab4f179e2e14ec7904f0d9e16119c78645a18b5e16842a655138bce4e7a83fd07f1df23c7c1178f04a0ff544c11d823520fd544e84f823121bd54461ee86358bae18d2922c5cd0a9910be922842ea327171c8c94d95878e0e9c6ca53ada75a0e0aa87c2e306f64db2a86c58f1431538e0f68002a9bf16ec50f890f1226538ca6f858f0b0a2864a0a8a20a7f70f5c9fd536b876a0dcc46146af8d5e4daa7f0c3e327493ebe7f08fae9027089c90a86051025134e02e84d2837f0f6c0df536382624d8a0bcc15f02f1354612c8d509c8f16fc7234a5d87c22972a85c3ad006a1a5c1cd828a8657214419545f9a5aa17e2403c3bb100d49fe1b3927e831701cc0c55509887214c40134805900a22caa83c31f26520c72a82c3bf0f49540e2eb85d91705540600b800d01a953fe2c58ab8a5c3057497050d19e1e08c48684bcf8bae17642e98bcea9fb191c22554fb8bae176451c4e5b81ba396aa7cc2e31ccd53de00b800d0199378633a862089b313646f054f5a3f215ca12dc25b0d293c6678b84691e3111ae896846b227153ce2eb90cea9e316bc2d08550a903520448446358c6a17c2a77c5d7279953b61cf8395063d53ae2eb83d7219d536e0f194da9f9f0f1c1438fcf051536b64728dad1ca2353ca74c2391c3d539e1eb89f4a9cb4bac59554e38b7e28929c0c3a705c637e2858c0cf03f24e0478d45318a6242c2a70c5310329537e2de8a1a8c630b9c3184d4583663512a6ec6bb26d1536e0f38286a1f30ee487c54d98c8a1b1aa6bc88709bd535634b8034a5c314d497054d38b1e2532a68c58f15c92cfe2c78b3ea99f163c57d54cd8b1e2b32a65c189099d532628585090b1633aaa63c64706455316787823521a1530e31d863f063d530631e8448a97f463c91c54bd8b7a16ec5a754bb8eb62c9a4c4c3c7131152e61e4940f0f5952de2e884daa86b1824a1a41c18bb21fc40e04d058b1e3412a5ac0c7004d42c617290b0a96719148bb52e185ca4b82a58c585166d52be2c28abaa95b011422354ab86da274aa54c5bf0b7a2d52318c73b0c61529e2df85bd15215296426854f06361532123c3c7048d528e29987650aed52862df85bb16cd3ec67d8913e9cff011c73f549f8c86110a6f0c6431bc152761cf83950649526e0208e7ea3d717648f55499876e0ee4578549780e2525602180a0a92302dc55a4ecd87aa3b3277bc043185136b61868dac9dcf3bdca499491046608fc77354939dee090411b8ee6a9233bc411c90749def3bdca48822f04763b9aa48d0dd04623c7277bd09d20fa08d477b548f838e06aaa46c6470e89434e1d383990649176e1e381fb0c760a1c2ed83a7034a0c9277ed48d219a434c1208efca91b523478882371e11523611c82352201522e0d48322a9130b940ae814ea90f060c2ba548580e601d42674bc18b7e16f45e054838b1e296a66ac5bf0b7a3352731d1c11cc60ecaa40c8970be151fe8d28382950b162c2c78a84a8fb184430287449c7f078c0f48e3e9cd70ee4735905a9c7f18743068e3ea8f714e41dc91b4a8f323cc45954778bb20f54a3ac5f1104607128cdd19b0389332e2c7858b19954e6e1ec939a949316145244bbd8b162ef2a39c3210e2e399e8eb8e66a8e31a8c4e94fd9a312463412882c907d23f62a37c019001a05aa461c3d711864e92a36c3d707aa2f42a35c84d27c248b694d84de9a5b19243a34cab995634b46564cab8e5a32aa1a8d22d25e905361a8814ca7fb003c9fe53998352239292fc00f001a03fa48cc20700321824177471d92321c742dc4fe1a4be09049cc4faf9f5e3f8411f925ea8d3403480f823320053efe7df8faf04663f820a6c14d28cf1c7c17744ff8bc2038427f4dc7841a0dbc6e3939aa8cb06bc55e5397a72e240aa31d1a511d123b61f088eca8c317ac96242a387d20a8a9add25526b532ae3958caaa8bf0ed41db8c44a8bb0ed41ff545b87721e9aa2cc5330b7149263389248a89f0f6c1f18cc6a897092c1dd87de89ff1b4427f42f590861f7c17a8268a88b0f2c1d954438c8e1d2aa20c64722c550fe8dd86c50f721dac6bb873ca87b007c00c8100a8774a442a84d2d8e6234b238dc71b0e8d50de32084e2a8631dbc962542da66a213e3ad884e991b50b464a836d191950b61b98369196d50ae16e8300a5af) (ReplayFast.packedGroup 6 0x3abc2618c230e563072366c1a1025a3abc3668e4c924314ec60946cd83421bf422680910f3233f413c863f094a305c60786a317ad069e31984d3034e068494a8eb30f1a39b201bc0372a6118ce26986cd097a12fc4908632982b18fc4d1c9a31b152486026863f124204b44d1ccfd1ca924866c580831ae918ce25f84bd252a18cc4908d791b221e2c6c34921a52a04b473a8eb90f163b1a450c1a1089a1282319d29503421134048879924a20c3c32286331d8d1b360d086fd0d9a30723bec4e718351b360d086fd13360244607844d0f3e1e742d585b103c6128431f86210cca15cc2c08c1e89a7068437e844d012237443668c0f1be6134c60e84a30a7641546ee46cd897a12fc6ec812d1ad9134e6e481a1089a02441ce87990756078c6f984d30c9218fc8eb8ddd0c6712845f844d389a61e1c6ef44d389a611343cf879d0b5616c4319857523f23704366878f1ba91b3633295388c67268c60a86210cca1282269c79d0f3615642af8db923f2370426992cd06521df43c786651ba9134e6e8879d0f36139c6ed866b0ee5068604d86332a8e16c42d1854d0c661b34383844d0122134c4908c311826129c0d387890ca6377443c887b247e22840d08df6986314ec29e8d69034e3772490d25b0c671b34383844d012216ac2d185b11d12026c2a68ebd0a76304c2538633124206642ba8df10abe30c2490ce711d7a0e741d58dd506420bec5f946cd8e0e4dfc744844d1242129c04885a30f3216c404d854d1d7a34043c6853b0f0232647388ebf061e1b346ea537f924211343ce85ab0f3616c43c48783013635a476a823911de38ea980c649252a34c61888df30e992486490809b8c92026a490c7070b4616c42a68d311d123af4319878d1ce118ce29d8633089a02442d587990b62069c6ea8921110220540d085751be2157c99b872d1a5534c6048865319761e247488d31114237dc0d0925b8f12552a698c0911112477c4908ddd034e552a48bd23f233a1e7c3ce879b132e306431086730cd6389c747925b0da2245a366ce890c664cb471880690cc2077420a85a30f321e6c2d881510a8249e42aa887b233a48fc980926524b619ac2ac8ebb0eee0ca410d86d10d9a4a84698532d8f3a1e6c33983490ee94c063ce879b0ee61dd42ac834924ca38c25f8cc1718261cd45f8475f8ebe4bca936c359046a48f2928c04d26fd37be73a82411ac9371675c87051ca120e66e292951cb904fe11a926c81371e743cc92951be61d12048c4630122026c09f91db2a591bf62da85a309ba04b426d44e39bde35642438e96827f20e42718e2504f21bf49c2813e9bdf11d42368d5c8dfb20e4271812d0b6a168c38384da89c716d42d18def109a137437e84e29bdf0ebc2da839d0b461af4270870b051520e641c809b0122358423a8e9a9073026c048848b08e63562179d2511aba11dc74b409b8122010c04d88c91fee0bcca938e9a85e7024404d8ff70086232423395271d11026e048846301360bcc05e865f9352476a179c09b027f04fc2368e4c827f0244724409b8122026c09f8e9b028b1c2c724413f827e01b40488def00de38ac0358da5012a16ac1d283ab028a07241b18237065a0d5c51f8b7901be2ff204dc4730135051604884630b4616c4a93952b110e415432f409b827e01ac036806f00aa02440a2870b1c6237c404d82912aaa1984196821b10724a7c0d1932d1ba9026e37c8df11c6236ac1d285ab03920eac2d88ebb03520d5c2ba809a828b04fc1d2806b0b5601b40e4806f01220ebc1d585b10576051472886650cc60d842be8e591b3a387c04d8de8828b04fc00e879f0f3a078ca9086210c7e119c744413f8086118c050813d08c6010c0508091075e0e7405e884d130a476a099c48508da3a6a05ec0bd08f2119c74b40bd9d0211b4742409188c616d42d1813305e60514a4b9553017a024409f813109c2476ca9440bd88c60bcc0a2804300e2525c20e83af0b6a078caab80bd024e02c4013955925c24c02aacc3af073a080410386450515555e231813305e60514aa984851c99554ea4b95511d12476caa98e50aaab06a47385553827e26a2179c1332aa2118c2458e8923b6526c17989a8a937554472849a98b6a168c109951709c10bce245955102663a24325884d08c60ebc1ce82f311ab2254386828a8eff1e143bf8e652a763a420a2c1332aa2118c6b08d57109a476c0a286250d7a35920a2d5511ac23b3ca4d81331aae54842d5841d03c6168c3cf85b50762192c9248d6b1bc2352c231864f2aa235843cd814511aa467433d800904321d6c4d4549b83c604cc6ab864b1bc2352c0ee95210cda359c2d5841d0b461e7c2da83b1249235ac327846300a255446b084851aba0bcc0a28d6511ae1a1c45287111ad2036c3c28d528cbb35941098d4e828b54843368d6723b612e4426825f05e64c3c6b2413388fe554423184811ac201c498695510902358423180710086525c20e81e31bc2081c718813308f23aaa099c1dd05e2104c1d785b5024e04cc6d58d8701620184013949b028a375429e865caaa3078c31f9418aa9f39043c58e5caa9b00c49a84de18f3e1e7420e8de0aa971e3c73d55498f3a1e6c33987729e7b1e743cd8f3c88d311a493c4ecf890a3572313c6271d9d551e3c48e90aa8b3a943bf8ea68c4f189c72e4ecf9d9e)))) (q (q (ReplayFast.packedGroup 6 0x69eaa88dc5034e1c143c4809b1d8d11a624a813d292d109e3c18e60834f1c0472a408380c63a5caa88eab0106018c74b95511d5610743cf85b50f3a0ec42d585a30f32078c3249295249234c475a87851cd906863cf879929b1020e3c48eb280c7068437e8083034e018c2138eab0d4e3acc41c86990aaa360c94d86cd061e3744234887b247e393404892851b52206437b8eb08d9b39b41208d5d0d9a39322aac1a10dfa020c0d38063084e3aac3538eb310721a647578653082a02442aa9255061e1e2c73645558c5200dc44184c31d66168c3cc85b11ba215542a08c5113e6344c34d8725115d20e613d8e4c8d33097c0d381a100c6109c755862901223abc4508eb10d0e1a6403181a11071228603181a1114220e46c148a180c606842138eab01061e7c1d7839d0f3602cc145889f1c5a08e411b8d5d035239b2353c62901221e7c3cd86491c9a09ec67e8eaf1b06130c01b887f11ae228412f930f1d62227c7168239046e1a9a450c649040a24540218e6d04823572353cd5d20aa39b2213c6fb0c7e018c0d381a1089a02443cf879d03c63abc21386210cca19a475a95250d4e360c712883984f23932353c62f006e21ec91f9228884f018c0d08eaf0dde3ac434381a70c5e18fc0488015255e097c2138cfd0d33360c26184d18d4e00da213cc1500c7134437784d10dd6109c0d38063097a3952213c6f709a1018e26886f71ca2134437b8063034e068437e80910f3218a434c8d9d09d21d84687888923be102c213803b0e5620e234cc2971aea387c02480830342113411c8d4f00d6046c078406389a2069c041869900c5227e156866f0dcd018e03180910f3a1bdc72a8e511b3a18bc01b829710f6387c91f8239046e49946a78e410ab241543ed92528d331bac268406380c613a4086889e89a3068437e869909a23b0c13d8e5889a31a640d081a701061bf4048862f097a13446b38031248221ec91f88a10e123962450cd67089a1e6c75d84a50ca6090411c8cf3286639e471c8759265a3b4a268c1a7097a1a5c34c844d03421bf404885b50b56168c2d888d30e1e13446d884e9114113462688eba91a702443cf83af0f3a0e740f1863f22f218cc2748db311a60a2c16581251bce19fc77b48d38086046c93a44d18cf2068422684d08d9b04c4069469983421bf40d386990d9a069c09681a10dfa09ec4698917897e35d2469c4e703421bf4226809111411b360d086fd034e113434c84e701221e643cd870f0d9a181467e88d31d72362c25f90a719d221fc25288a30086143410285ef05a61f52469c4e7034e068437e844d0122234a366c4e7034e068437e844d01221b34469c4bd1143128467446cd89ce069c0d086fd1d721b343bec6490f123b1a366c79f0f3a078c67e86211b1612fc4f8469989ce18fc048879f0f3a078c31984bd097e1bec4d141a7834e3a2434c86fb1d191a660d08e850d9a3a3c27386988d9b1a5c0d38e890c7e1e7c1d7879d073a078c3318621002a081482481a71d1218fc3664699834e3a2431f81a11d0a1bf4048879f0f3a078c490863399d227c461141a783423a1404186fd0122069c3198da10ec2222c4518e4504f63a343bf8e930ec635f467e86491d221e2c7328699265a355c11c8e268ec71304086850e84f71e7c3cc864504f61b1a34cd0552a8d18ce72286790106068422686331cca090411b8d571c4e010c25088c68c6719e404181a1089a13446ab82391c4e01d4469877f1d251346021806b024a03c20d3c1a11d0a020c27384e91d1e368414b8e27046e08e473281a91aad020e0d086fd0122069c74286991b964a543198e890ca632ec0418d7d0cfa233491f876109a236823b0c06309d24b62041c1a70d32372c02681a11d0a1bf472280831d1a130437b877d1d1d1a660d081a70dfa1e7c3cc86991d1a1914363827b1c891a660a881a1034e3a1437e80910f3e1e743cc879b03c61a5c3198e890ca6189433e88cd0ec2265c60b8c0f0d4613045eb8d7d04f21c3c3b1891724c23a4c34c8e268ec702442d187990b6219240fd855517e23a423b0c63311411a6691f919d082a077493892650ec21d8c3ec8c3b0d323092319c1a7034202440f1863f0c663a143cf879d132e18843318e8f09ce3042490c4c11afa1b3667e8e448c673a143cf879d0cfe18843778e8f09ce267a0d3c1a10dfa02443cf879d03c618cc366863f034e12f4607899b1845069e366863f034e05440d0809103c624846f9879d0f321d12490c1510f3e1e742d185b10aaa3acc49085411342308a366c633034e00ec0a881a10dfa02442d185b1182619242aa8c1d0ca61b34759854125b91b369a891d10d9930767558ebd097a150460e4c1583423932609c1a70122304c319862f034e00ec0d086fd089a024475584bd181e4904252887f0086235c102825f261e3aec37b8e508c67069c0d080910c663abc37d8eab1827194c7a546338136069c0a88df30342113404886330cf2128429e8c128c67069c0a88df303421bf42268091183e18cc2a08c131342128460a879f0f3a078c09686451b0e308e33f8620983f12fc56744d38f363ae479d8120834f168c2d884d3252a15340d346cd8ca64b4a319cec7025a36420d3c4d3009a068437e844d012218cc0d386cd1b06307c2528c0f09863abc0418e4c983f4a5475987990df6) (q (ReplayFast.packedGroup 6 0x3c433186650cfe15cc0988cf519f61d6473041319cb2139c72440f1806e020427c95211fee0244254870f0cde018c56640d1a4a24d0204dc0370c9601442d185b10fad020e928855080c702041d783b1074a36b4600403780c6026caa880370102020c27c84ab258d026e0688e450106026c048803700c655440688e512a9a477c467840a81a3026c0319551006e020404184f90dfa02440688e891c6200c431784bd03ba016c920887b110a1ff4078808d046a39c43828ebd0dee3aec09f865b026104fe6d58e31075e0e9475d82c5053213ac63a41319d1218bc20984f900ee04c475d86870fb21c4475f867101c904c6157952281e3018caa88037010613e437e810f022236ac9428d8681a3026c01b808309f21bf4048879f0f3618940688e270472275436b88cd0522467407884c11afa33f494286051b4213bc3738e8e81e3018caa880370102020c27c86fd0122151a068c083013600dc048954d23be233c4ea80d10482388c38287891c75034604880370136020caa691df119e275496986512a5d026e0319551083a00dc04184f90dfa02443cf879d03c6026c0688e8d1d7200c425f8d8b009203c4761866d0c42192476381311c6a08e402d8e55250a09e46d78201021e02343fa91df24f21e2c6ec830f1ce904c6068806301e23b0c03e91ff1ca903c606880632aa23ae40f180f11c6a1df46f040f181a2020c04d8e8d097e362c03195511d7200dc01884f90dfa024411c92371b5e4a1472a40d18136020c27c86fd025a09ec48b808309f21bf40d0409b806e02040319551010613e425580632aa200dc04184f90dfa0244607809b04f63ae411c92c71c69026e0319551006e078c7288e55047219146f08e1e80c7020c27c86fd00c6026c0a28e9e8137018c740809b1d3618a404184f9006e020425284130dfa02443cf87990f3612f4aa68cf113ca303c43d8241047239247348e2b0e0a227c7528ea30d0e1944950409b806e018c74080310102020c27c86fd01221e7c3ce81e30c7e1bec74f862f097a490443f88d70136097c9878ea30cc6188425189e68137018c74080830df63a7c25e803700620244317924110f6467431f84130f3e1e740f19221255e005431086650cd215547538e2b1d4a04fc1888e68806f018c04d95511c92026c03195511ab245e412f8e810c7e020c27c86fd012209ec67e8e9f1b0218bc25e803710fe235c98786f31d45026e04184f900c6026c6ac8e9b00861b340688d81026204ec078413180c61a6474f806b034e3692068c6cd0086020c27c86fd026209e406880f0834f020c0318e810122429c43f88a3034e1bdc75146cd80c63922352c4eb1b491a66031808309f21bf40a2c27b1c91026e0a2809b0d31068613d8e448137107404184f90dfa1e740f1809b0f121e0c7638ed5034219c49e84699828a020c27c86fd1d7209ec7284145883a020c048879f0f3a078c0a286990d4a3a2475d866d0c42192475e9495110220540ce81a3035237c46ea8e7105f64cda353c5ab0b624d1c6d146a5883a1e7c3ce81e30d4a396433686210c92550a352c6f703521b3234cc145083a1e7c3ce81e31ac2359c33686990c41151e2558c0e828b020c0488687028a35846ab86250ca212f46a786a71a7a151c853887b10fe235c45186a5034e34fc3928d4b0556515a392cd570826077411b87d91aa61c943828d688d4f33f434cc6490f1235a20d3c4eb0ec505160d38649028a06a492d44d189f21c3a0d3c1450086020c364869709f208140d382790e1d069e03181e3034e1dfca9b41a78086081412f85ab083a078c2d1879f0b6a0ec49248625010612f498788d91106429c3c18d92828b010c041868701223a2431784bd1ca205141028cfd04be13446c341458c923af40418e89097a18bc209868709f21bf404885a30b62153429d949513e621ec0a287d90cb6195c3c68e311d7e238473841458a761e643928d1282731a9c75140838272020c03181a7028a3a6a2aac64f0cc619943348ea31d4e38ac343871103ba1f620a2c063028911a673483a5075619943348ea724da38aa0d3c8a12aa2394409cc0830272069c37a8e8e834f04e404181a700c6155423486f51acd069e09c8083034e018c2aac6f51d45069e09c8083034e18942aa87050d321e2476846d784721b5a34cc79f0f3619b437386f905221a64a7480911c3e1b5e02d80ee8aab04e404185550df21b363c78e788aab107409c80830f3e1e740f185550c9e1884324954e8aab19e40408c01034e1894048855523be439a2aac41d0f3e1e740f18e590cda23d431086491cb904e604181a70c4a19e404886510d9a04e440c88a11c8a353c7208c01006220e433e91df11a24ac43c488790dae39740f18649252a1552450c70d010520e632886250122078c467867d13aa09047118de10c921e2473d48198e1a5502382c79d0f324c02205c9d51c3d04e636681a70c4a018c0488e811c92356409c840b23be233c4ea8e2b265a54ecaa2440b812200dc6c082791fbe4a6c752830f24f2373a09cc0310ca218940488e6904824b4c46791df006e102c6c084b9027209e406946cd80c611a43868e488d4f010c3648091075e16ac1d28831185202847158da5058a01b414c8c6f14b6072406f8b8e8d3316ac2d894508aab37846e041a780c6069c74f87051c91) (ReplayFast.packedGroup 6 0x1bf61dc93bc8daf0ef48da89008d9b05b43a885788d330dc41c1467786d64cd232fc54712e5197628485f0828b107420d85230289151e2a381d5128d151e3e4897f07ae24bc4ae83770bc2151c48587ef07fa0ee43e789788a8f0f5c20e8421279a4e943a8854712d50916439883f0489189e20f841b27fd15f62be84f109ce3f0a2bed0f109d23f1a2aac2c723a904c6098894c8a8f179c2b944ef8bce15d21a1d115211209947b6413d87ce493a098c13108da151c09e84ef08361c24886413d826211cc2a3841b0e0e1c3488741318262118c00e8015027a151c231813109de007400a80a10836107437d91530dde45548a78123025e3f947c184df09d60d0a2a3c4630c26182c20e846708fe11e42a3868322cd151e2a3847f08ce107438391128a8f11e423f8467083a1c24386916689df107420d84ef22a212148a744ef88e611b48ac441384ca130c4da413d827a0282098c41d083604c4209870709cb11d4245848122a1104e09887070825134e2f485b88827107420d841309a3119c2398f2688cb04ac15f442f807a10ba209cf23061f11fc79541318262107420d830e88170ca43ba416f890605ba1a1c4c113e10c3e1098f2308da3c92109c47908ce3ca2098c481026107861bd94ca83bf077c0f087de837b0b2c98441a781be4d820d0c50513e1051604f84a2827317aca434131883a106c2438475229d01b6273806c825b0d0c40e411b80b2046a090c62b0cf9046e017942681e314b470e939e81a31d04a8740918c821ea4949408d8a9e4ebc2a84083a22e08f487f406d88ca3b247de40638d0e23aa01bc671117d00ae0158063006e54847fb80831cda0c4475987890f0201b2041c7870f1e01b675a86651d55018e01b864b109a0ebc1ce8083006e018c7fb8311252a5484048849b09321234036803709321e3c3868e50810706f446a406d8f3637247388d531cd239f43398e2309ca08e40984063806e018c32592510b4616c42a8806c80c700dc031806d910e14643004063806e3fdc1ce83ab26d900ae01b802b00c601b404182130f1e39d2041c78f1c8100ae046802b006e192c2d185b120aa020a046c063006e192c27c8601135202343cf841b0f3a498442688870cf23f5204dce490aba3982046c4f9006e18044d4888700c619e44268fd5006e192c01585a72a4219ac27c86011352018c048954320aa39247208e1f03423982031c02b00da00dc031849d1d72084c72840638056018c03684f9006e54847fb884d23b6221c32f808d02ce0e742d583ab0b620c8472886650ae61af426987871ce9023601b888723b600ac32585b120aa0342031c03708461244aa9402b80da00dc0158063011a5544a4d82131d710236046803680c700dc015806d00c6023674f82131c91018e08d84f9006e026c0f180370c96378470f80372a423fdc09081e30c96378433c8063028a16ac20d85a30f3e16d41d8924902360c4403684f90c9e024402d80f1011a4ac44688626824300dc036865c8237046c015812129363922090c11b0056392401b864b08361e7c2da83b10b56168c0f192491c821e14730411b805601b401b864b08361e7c2da83b10b56168c0f182131d3e39d4aa892492a663ae2015c06d09f200dca90844d0056197ca8b82131aca362c08d8e7502423b0ca238def046a3ae43348e348243198c254411b806e13e404dc9a901361802015c44d09f200dca90864b08361e7c3ce802b0cd249842548037109a13e47dd91da805701b401b95210056353c72a8e51025a198c6ba89491cb100ae08d8d4f0cf2113401b95210cee01b47fb80910f360174031812102620514046802b027105160368111027339540968d7482631fcca8c953c824301b471a8e39025a511c6b8411b806e54843358e610f0a550472040f18cf200dc325802d01e204b40908dd90f0a494473a40f1806e192c015953524a204c2036c14501e2353c01b884d0d2e0ebc1ce8145051604e47248037109a1a5c1d7839d028a0a2c08d806d09d23672036c0372a4201b4335866f109a1a5c1d7839d028a0a2c09c819d0b5616c42be83a507560d8470f8e611bd2157419b8cc080db1a5c0a2806d09a1046e01b8ff700a2106c1d585b103c6046a09cc037109a1244a4b80c923b5046e035811b014e3f04912817f1cfe053a036c037109a1a5c1d7839d028a0a2c078952100a202442d583a50f360eacaa886630cca19a46a7849d106e221c06480a11dee01b496281c906c2069c09c82af89d2139c6d941a799ea33ec65c90e11765051607884f9006e548432580910f3e1e740f1865f2a2e26a40a2849d2aa2198c6ac8d3d1ace13042738632828b00dc42682cb028a13e44d486010cbe54841d283ab013612a40d386732152374a0d3c4f9006e197c0a284a91352180404d81a70b560e943cd83ab0b6206741ab827b8aea1dda0d3c037028a548437b8676834308dc9894145806e13e44d486010cbe03c4325841b0f3e16d41d885ab0b46078c9248491013639f46b040f18d2e13e401b95210c96213420d879f0b6a0ec42d583a50b461e6c1d581e3010203c432f951713520b54169867f0c0212a404d8de124920d6409884c1022229bc5468a93148629ec09fc36f241904c66c38d930f0a35e2078c4f9006e548407895510cda1c3a078c0372a4202442d5879b0b62))) (q (ReplayFast.packedGroup 6 0xac6fd8e391c3e076c315818b0ca20484004805d119e38ac79e8e3d0eaa4bcc34387031c6903be0158239047e37ea030c00105560aa440c8063013600ac0778e171c72195402d806081df000415582a90056194407781ba83e71c0c70941bb855600041548063031601640cf8de4831700ac6fd802f0ca24acc09040ef80b608648ce88cd01de37fc38189d51c2503be3288061843246744668120800300540d482ab05522064031809b06c600ac3c98d4f1aba352c6b38d471a6e10340ee86550c5608cc09081bb119e23346ac91df2426467446d80611a7e01dc0f980b3014e047c0778009000201940fa88171a860eec4628d6b0422085414a82af05224a1c0c9870308be359430a8fbd0316012c6ab42af8f261e6c65e8cb10f621b2c1fd92f310da1c544304211877600240ee8211066a0b74157875f0da50abe3448687108103be0158d470466195409088cf242607cc08f8077119a467431580ef04320a441948f3d250e35ac95d81c71a8507ce0158d471a7a07cc3818d6480c30a6403080ee85572064155881900c600ac7078e3104622b34154c8190551026e37b8e511c9a121437b8e51005637fc70f82330f3a0abc724840b259615643ed809a88171bdc728879d0f360ca48e48426855f00ac6ff8e1f046619543ce879b224a19b46ce8061024223343c1919d1cc2102c10c42a985523aac24382ab83523582154c1a9020b122c76740639032018c37b8e510cde23dc72684850b5616c46ce86a7020a39246f48575214909c675d84e71d35018e40c847106c620bc20692c700c63aac75d8e9b0d4a139c6b088d5055223fc6d54063903220bc963840d08e20d8c015806300063a5c7588271047e35749b187fb11d62352138c79b1832304436884f117c20aac6d44063903220bc963840d08e20d8c015879b0d4a231c20a865304e20aa41578cfb13d2304438188e11226351c6b28d3f0c561a1c3b0888911164bcc46f806305221d4c1158d6a922700ac11f8d9711ff043c09a8a8291c300ac70b823f1acd09c601588d509ce385c6b38d8f022209c2463c02b0b6a16ac2d1879b0b6235649888ea3047e306460886d109d62f841558da48d4b4d8c46a87fb055e1a9475147fb80de231c09282ab0ff5235601583af0b6a0e742d187990f3633ec67c8cc90e063ee48d983d709c231341fd8ce928f221ba417c471005639447268dff1cb21a9c72484e7182208fc6a788e111a91a9e03e86a7105d11c696381a905e70bcc7558d6108e23a6a47bc79f0f3619bc476c2b90dcd206640c87070cce16d42d185b125e21bec956854d09b61c247268e551c8a397425e84790a7633aa469c02b1c3e37fc1188d4e9033206446988d98dde1c1c38488d58b6216ac2b9809b1c9a396423684e719e9234e3848e48903316ac2d8881524ee1e743cd86650ee520563ce879b24ad1b365f6836d17dd197e1d283ab0ea20d6491e44018a0a100232ed1dd231e23b2319c01507d209441718ef51c2a06dca858f1b004e52149ef461f874e0e6418e426b83da09aa30dc015018252d230cc0150c8a452a309c01501da001a2a3cd030b0233fa1c2c38507f900562a38973002a534a20eca5d231647f20a2c37b265500562a3841d002a05140eb4421876a4f1220ec65f083a10842c2813912d5182e09593c6883f21b44d9437984a20b2416041a1a31a46248c186cd2799008e1f28378803b0f9c16391cc802b00540e881d512e620640e6892b122625fc49b88ed1052242452e895c802b074400a81a1003a008c48b90568837175c32e437986f24d9a209c411081e4234788823b220100560ea8973002a16fc3e88978802b074448988d903aa25cc469801509f207544b985d90be222dc8c688ed126e0b341f3918d26c203640d08613003a509415f83a7232e0df4865413191fe20541178ee8802b07440ea8973002a4dd420f81312456235200ac015026109f61329118802b1f4400a802301aa186c30f827d22f2000c38486190c161b1c20d91191ede104c886461f883a106c251461b88c607544b9841d083612840a2861f0c32182c30d88f70c661424491491f87c21b440708cec922f073407f48f789fa141448f489f875e227a475c4f11b5121ee8688002902b4334119910086bf04941af44839ece08cc7c341a18cbe1b2424188d303422054a7389470342234c24186c910f5068624181a111d627c428389ea91d713f428089e68343051424181a1123e13f449141a1890614240d0487b839a21ea469c81912fd120e46986f50905234e40c897f11a61b244bc85bf13ea0f5c1f1894711b3073449548d3883e106c27c88d31f5223562c5896291a71ba427c841d0836257428084a1129922861ea9238913f00ac143488380560ebc1ce82c7050d04f6163813c90f720544fa83e3125511de23b8f248eff0fc43bf487787a60ffa40cc8190b0a25aa40cc877103217a420e84210aea04e40b69183125521de40c841b104a23cc3e189790b7e14e4458905b12c624f43918bb4907313f42f8481da71222e240cc7cb128d20562de89548fb300ac802462787d62e92241c5d10c4d11ae241846b1e391f5e1b9872d077222c43d4c8f711fa0e3443b478b849603ac721478586e60e0a3bfc6e105811df635d89fe8ec746944d94725840a0c8a241cf1908ee120c89447058e56) (q (ReplayFast.packedGroup 6 0x5848d483090bf23bd491180f30b4607540ce80a12382385423880d906164c243228d7b0f960bcc7ea870105f20074339857922e618643e988418a0a14245a647d38fa6210444aca3109fa28ba420c8410b0a2a82420c75b130d1f4e53884fd14dd186607e8a35154629dc69989868b4705841f383c104a20a140fc8ef50612488c8d485f901e60c2c9848645008e168c2ab870109521f4c35e84470426154c30c8a85299245ca30cc0fd1511168e98486eb00390c261e0825107ce35ec0238215234e186210ad05700ea0072023c25102c20f041f380471d8a542c1d9404782c20f9c70a8251008e0cc437783e704a208548c383c102c20c241d980ed105e011c70a83310dea168a417c07700fa0aea2d1c251042a461c1e083e702c20c241d980ed0b4a168c2db84db141207ec02384a902ce11222d1c3e704a208548c383c102c20c241d981b703a242c2109c4e50426104e2688f2285fb104c17e823d1d050bf67778241210908561f3816104a2011c70a882e82c30f041d587990f3a00ac18f8215113e19043a283c1075600ac18e83e7075e08541428f1b02c220da10ac1d107820eac015831d063e1e7c1d785b50f3a168c1f388410136034c16082bb042a0bf432386f509b5222e16092d508e121061e083ab00560c7418f879d0f32068c0b3874529861904600806180c22b0a41bc02b075e227c142882f8dd60cc240cc017001a033a40bc16723252056171837b06411abe12c86ae8ff716f41ea87f58d461d323edd18f23f91ec631d91e28f27069c3b0c82308011d7e3b5876503e91d562ec8e5a8e9b0ee4737461984a218621bcc25106f20b2430cc2bb237e1864142428184ea0a041d9473d8cca1c7c0fa450d813a025c013446f88de143492c92d88e2b2134a5984de8dc701dc22d46a78d1619b40fa46a58e32150c3a6468989be0824001465f8bce42f2327c17b030a186a315c68d015612da00ac0152a11091e00a82468c430054a5c45f9802a3fd22b0c0151cc5143e00a8e7e89e30054a1f44ed802a50820bfc01502fd138e00a86e288e300546f64469802a395a228c0151c41109e00a8e94881b00546c6440b802a4f4a19ac0151c5d0cc600a85f881db0054076432f802a452a17ec01509d90be600a93d085e700544fe418d802a0632157c01523e50aae00a941485530054a0e4295802a503a13dc015278509c600a926e842b00549304211802a1cf20fac0150c41009e00a802683e7482430784b683771304088850e82670b3c15f412188de4b3c3b0410580e242da04dc0472705018e0228444801343141ad92148003018c004800101361e742d5879b0b6223bc73e409ba58e018e004800100560ebc1ce83ab00c604840998105037607cc04d848b1a8e35a423f8d570c8e4ca43808895063a35046b28d3d051a0bdc1328bd483e7122c6a941bb8916352a04dc02b07560e74391831f00c60e942458d4705f211cc04d8d59118a0d5c6a1832d17d9054e8e38802826700240008acd00c700ac09980631c0504ce015823d046e37ea090c001001206741d283ab06ae39f408dc5ab0f3616c479e827a81df1e742d187990b621d1c3a486470a9d02f63a492910a9d018e11e82331c450026004870900c5026e6b5802b1a8e354c1d283ab1a960d64117832e80c7002403180010b621e643ce80ef271a168c05e863d0a9a1c1c72e8e4d013639146a7853b090e326205ec0150f3e1e7405e40ef802a1e7c3ce839d0756530c05ec0bd28321884332870709c623642348d58817b1854341409b805639046ff82f91cb9018e004800100561e741ce83a50f320eac0ce81a3063a018c01f812f26920d5c40a809b271a03ba04dc5b10b5615dc01583ab073a0c7472083a507560d5c6f48e6106621584645406380560eac000839d063a0ebc2da85a30b620a1437d806100c6026c41b854f017a18ec0778c4118861094748853f1b9503be01580ee817b16c42d1854f0f3200ac1d5839d063a1e743a68707017a03be0778e031c320bec6de40bd988226bca0c80bc81df493417c82fd1b91026e2d185b5075e0e74015828500c22b9c031c70709c101860158dff1aea099472a40099ca200246b08063000200240308e31005639c47078d6104760e941d5865f1d7e026c4628df106ae4d5a04dc0011ce200240158e0f1ac208ec38686f71d5609c46084061802a00ac7078d61005e39c411d879f0f3a07940308df100b2026c08d87f50fe6477c909923f0e1a4de47558ebd01de378493086211d3609c4327845081df00ac70786470c823a247de8eb881373584031c70d090e3aaa030ce7100c223143c38ebe80c300ac7078d61005e39c411d87991d360174030808f0fea477c90993791d7a018c744863725ce07d429b82f10e91018e015879d073a1e641d593290c8e0c743a340618e1a0bca004c02b1c1e0004738839d07561c3475581a3033a0c746ea8df105ee0184963800880c337c42d585b102663a6c2ba855f19350026718822f02a50006000840f0bee1dea000c02b05560004315862503e637fa000c00100c6206404d82a9055603bc030800900b60ca4015812103762334468923f2562084481a8e1a8423016c015879b1e7a1ddc2ac9265206a38220ddc6550cf9062e92383fa8243018c15482ab000203bc030879b0eb63062004c32901de) (ReplayFast.packedGroup 6 0x26e44c8813f13790f161e289071216202c3f7866313b6267434989d0878b29741e246f38f9e275c37c8a0701fa272c4ef83b506ca0fe443691890de51bfe06e94768df31f1c03683cb12560d9a036c10900260084066806c8de727e452e89c08cc714146bf43c5a5d62742142c1a50a9d01b6331828500da1f3c0f281e90d721f0c3799369128624dc1e289b71396281c4fc85e11356506c9b58373241a27044368a0513ae0fbc8c4819327ae4f321e2c06d0d721bcc9b482850cc61f0c4a1893712f6175c1eb83ff078a21b42f58183271e4b12379c7cf12de162c4af466386ce0a16208828480db1ccc208806c86cf1f3c902406d86ce01b439987cf0212075c3e1866312a2042416c83ef03ca079c2de85090de61bfc37c82c501b2045440589591176100237fc1e503c63b746b780028de7265439483d7134d0d9e3e7896e80db1ccc0848663125a06a40d1874d033a10440f28013003607a40f182d9251e0d9c7b28f5904663dec37f870b206e1bcc8038f7d108e3ddc7bf806d1ee90d9e1b389c706d62712399c733034606a43a687730cc607940f18f571ec608bc7b5477383c6263c4cc8993016e3d5c7a182f71ed51d360f481e3265d1cce331840912591ca64d28995131e26644d383b70b7a53ca382d39902611a2e1f48360878b250c49d896726d625ea142c1e703c60f1414280068cbb16fc3a646038e661ca430144698ee60d8222ec36b07f904862748120860721b48c691891299066e1b28025877235cc3d24005833624fc1e8836d060600143ad897b004a24f2181c19b127e0db44ba83d10c2a18743ba802528f6257a012c65d12ea066c49f83b903c600940dc877d0bfa25bc43785bf11e625544588723235e24ea012c025033624fc1b689750772183430e892708ba1d1c49d88cf05ba1d8c4b7919302a20c0c42b886f0bf9117649380250cba066c49f897503c6059c191872308d225bc29685e906da25d41e883b90c2a006c38285930b8a3e7c4a8816d0d150016012865d033624fc1b6897507a2078c3fa82f110b614dc0b38323204e1c8c002921b115211742df86fc88bb14dc2ac8615003625bc2c8845d0cbd216e4ba860d0c3a257c3a2895c804b19740cd893f06da185400d80250c3a259c3bc875d10b6065447f892690b7066c49f836d0cba185430e877912ce1d7442d83f70372367c3be87d490b71bdc88447f58c1a18743a3893b119e453232ec975033624fc1dc86150c3a19744b387790eba17f4436918d2312212c42d8ca50de2249c4bd85ed07e6367c364819b127e0f444968dc702c224ca32ec19f0cb91c161b6897507a20ee42fe893d10de464c4798fc88cbb25d40cd870512de16fc32e85bf127e07a40f184690e461cac4af8167064a0f1c498852d127e0f449a087f512a111a61dc846912a91c164ba86150c1a006c30e85e70e0a170c2e2894912be25443a381670a5a1a2e345939e8e0b066c49f836d12ea0f4432e87050e461bf2382c8170e0a257a32ec19b127e25d41dc893b116211a647e87ef0bf9066e4ba860d0c3a11a44b381890336249c1ea88ef0e8e24ec1b988cf0ec625bc32e86fd1293170c4af81a5232519764ba819b124e11a44b3818911de24ec3b1896f03ca07a44e4928f12f624cc32e894891df07940f481e306f6133c1ca88ee8ec716fc2fdc3b906e61d8c458419b88d2259c4ba81e503d217ec0e7819b06c60dec4b7897b127616fc1eb88cf0df911a62348927039e16144b7446988d20dec49d858512de4dac3e4897a88d3177c2ac8975077211a40b683d51bea070a4aec72b229925562df905a925706cc495494da6c24c6c9f3419b87d607940f48193033525260e9890e928f23cc9f8493d92be51ec4ba4937876a0edc4d7492f8b7e39aa495c79b07e64702491c3ed07d224864c189e3137610744ed48df91be448a48bc0071285244e436923891ff05cc8314007880e001a47cc9cd0e62280a47bc5191b85001e00388f70c1a18743cc87471276233c72e48f7800e0e743cc81e903c60dfc477c31d02ce38fa475c1e503c639446ff82331c3d238624d855291bf3dcc1329092881307940f18f631db208c47ab400783ce07a420483b303a2001a46cc1e503c604c437d907e91ab424c86a82311e29233e3968974918f421478482312199211e0f281e300063d9c7bc8f4f1e8e0bdca8f40078026006c01080cd000d20be0f381e90786536ca6a83b289770f0c00981e703c6008416984bb29b509b647c88fd108e1fbc136838f07f51f4e1b283828efb073c493468ba5fa4822331c931016e254230ccf9319ed0d9e1b38371139d168e165877c88d318540f2861d03d20d5c1ae83ed0ee50ea62ec85e50bc6349a198cecd07050cbe1ca835682c31b843e040ed8e824ba2023c0b715e5007600e950b02c20f9c70a825107820ea478d8331008e0c8418e86ef01da282441781e30c664a2472f8261042a2b543ae8ac8842b16b42d98572803b05841f38e1504a20f048e08d7b003a08548c381fb00920bcc198421587ce0f04023801d05060c8c1288d7b0c820cbc3758215039a06b2197c2c1065e0aea184c819244500760b08ef507ce09441e08d7b23824c241428645061218642d181f90c8a0f9c804801d0d16198c23446198d4e155c00e4117822e203c2f845a387ce0f04128828503f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f9c2759360924312c400d491f8bce4b1248bc1d9002610fc2a7490f80964682486c00d088d23e63f7942291d719c419348d98c0e12da469d1b51165231e21c9412917f064c3b794608c9f073c32747ed85c60dec4e4464f8c9e24a23d5c7230f4e1a5c727475fa302009a002c2c90009193e3e789770c9e0ee40e9875f1222464406f895a8ebf178c4ad474da31a20a4436890913661e1c9e6471d8ede15e2353c09f03551a1e25981d88c9f07544a246338bd64e7a27ac3c124c504163388104870f03841e985050baa13d48678401070e4f6c45b46218e76006a30ec1f50391186e54884fd1531062e1eb879704960edc0c5461584a20e5c174828712760124009450d8a1a165448f44cfa9da133a306c5bf27164baa2d1c3d7077216fc1fe87870f1a4ceca77450f8be2175c2ec858b179914361f085050da227d2278c6bd0aa913b605b824b0fda1df2271c3b729d512ee02688c888e30e7c8e14469833e15e21bcc6410d1a006a002c00506f110360028930881700143a64409800a1432202c0050c9d0fd600286a6878b00143af42f9800a18ca179c0050c3500de0028036855f0014a0c4015800a0052155c0050c410aa6002871c852b0014287427b800a13c2112c00509d905fe002817e8423001427141f5800a11c20f4c0050819079e002840a83cb001417c41e3800a0bca0c6c0050319076600282ae837700141554107800a0aa206dc0050529022e002827a80db001445f4027800a084200dc00503e9004e0028026800f014406d4005800a243c0034005800e0fd40f2892d03c6001409886150c1a1a0c04f8377118d001e00381d10026006c0f180050c1a18740f4831d063e059c3a287d11285006e00383f503ca24b40f180050262185430681e70c3a0e541cd839d0b4601b41e383c913621bec341809f118e23641b7899b139e00848b1801b11a901b61ca83f5073a168c009c9c7000e0fd40f2892d03c6001409886150c1a1a0c04f8375118d001e00384bb1285001e1fa8916800b001c4a1890f03a625bc003800500261bec2c5895f26d225ea010c1671265006e4f0872b13b9004e1fa892d03ca078c3824005800a001e49683f5000e0f0c00d94db0df623aa002c60d0c3a004c3a38005125a0fd40f281e313c224840d488d480370fd420285a2802706a41fa81e3034a24b400287d1138e0f144d881ed20020794839838106521f0c4f1806d121a1854306801303b2187401088e51dde1bec38386ef0d06016c016908f10f64244231808b0d0e196c3f987f70ffa467445187270436424c368874b037624cc06a8408800b069400d87cf0009006e1fb897b06c60e0c43691890352067c0f181e507ea24b447283f707021bec3e1801b11aa041c4b788f90f0253ba083c61503ca18740f485cf0aa21eb4296839508d1006e1fb892d03c607941fa81a911ca0f1430a860d0d060e0438386fb044a234c009801b0c3a00843d5874b23820fac1f481d712660354083493391ee16bc97e492783da201a3c5c6d10f15041e0838142811314fc01c808892470ed4a7549218e5a271a1fac979132e072c4bc83f5133a26942ea82d7132a0b3c4c883d305aa263c1db898101d638da3b9d4010ee643cc1188f328ee708fc1198f0487eb25e44c9899f0f320b5c16781e50026079c00d81e300421c243e787c3130605c43b98ee712420f241bd83f50ac124864bc82d71242067c0f281e90702248c1ca83610ea2249a490c97905ae0b3c4904927870625bc436918d231253bc49949238f324704493897905ae248a499c979059e27ec4e191fd1319249e1c1886d231a249c4bc82cf1265267e4bc82d712f5266e4f086a313b126663ed91dc92b30d2c1c0492792b247f4493499783a625e24c9c13b12f1260e0e5897892ff037c2f1833092f700144a14979921e10444a1490f921e00124bac72d1cd525ce2df840092c746248c685e512c6070a4b5d33b1fc1259e8c6918926de258e9dd8802921f01b448748c783ca078c463495d909a01342a949518aae53d24a4c5d10f5917e60fc85f88fb301bc02186490fb124fe17493ec927b12341934089828e022249dc2cb237d24de24090c684ff09fc13992f4926306d413d950a92570a24483cff709bd020e041800286f30fa412882bb043a1e641e5837904f606d49ee437987961e641f482512a1648d41bc48ef8bd223ba13ec27d1edd23fe1ec8eb691ef173447b428180560a02268c1b3236d11ee23a84d082df11ec0b748ef831250c210bc02b042d1a4e16a86928e7b07a439e416187e20582467c5c726e503461e480d08c5718ec94944278742109a266c4cd0c55227e31f93a690b70e7444f48538d6635da423c02b1bfd0bd61dd82f4865721d419544ed8f3213b2417c79b23451fd61ec927e8c730e7c9c045db8c72176a19cc3b506711f1e1b6920c8efb0efc53a477386c6524a213c3af084d1d362f48fa50d5e1d7a399c2eb0e411ca61b983308e1716fc56c44f587a6164c2ca84f510a622741c38d488df30ba40bd928e8de70f2c3629394878b0f2c1e24693819246b2331c79928890c0e18189b28b4720bc00343c58d76536a1b3c5d5219d04fe1e585a280db1f3c084879900da0f2c09f91c1289a1044417413f880e0f3c1b383ef07d61bcc37c806d0796079c0f186bb051a02cc4bd83c51376) (ReplayFast.packedGroup 6 0x14cc193874b01ae19249ae49238b121f0c0c183cb0d7628d47d088eb27fa167c2d787ad234252dc4914a35924646ec2e893f504de52dc48784e08b13332c0c185ef0b1228d43ea45898b122df251ac2cb04a228d488d4bcf8bde1f5251ac76f14692ed6282850b16812eb685c828891d7060c2f5929d11d615d25d2c5bd167d2df62c78b0e8b130ed4a5094cf07a60ffc43788f3162e16244808b48962f22c45b34ad5809249d2491d4bd2992163c5a58923161d2b3628487f09257032c4954aa38872129a550c9431f421dd2548c1b524d52a3e97c81aa93ab27540618012951317642ea8a30950f079400d81fb16f929961ea945c947b51ec51b49b186da00921b5c36b136228f21b5c37106d6299253ac70d0e0e3bf2537c6f71b3d297e2ec947494b7037406f8c78946b15e46cf9125072528be2ec8a218b162f0a161cc7f01be2e5a0c6c28b0512094c0fd81f90036063413881c90a660b0a503ccdf192e1cac64946ad8d5a1adc1e286eb1b3d281636c86949407162c54a841d14bd27fe2c58a7293fb162c54749fb892206aa4fcca33120228aa4f9ca8f09fa2a524f8c72d033527ae2c58a9e93d3167c98a453995022a9429c8a9e93cf1a5400d49e589fa51da4f1c58b146527861d38a868d870b8c1b046b38d861acc00d49d593aa004a244c7710ed212224efc8c91fee129a4eec2e30ee2091a4edc0770af11ffe22586010c7a190c3ff44778056489a0b7d40502de11dc8a749d984e202c230ec3ef0c39203e7fb934f0a9904664078118804f1e642f5852d28c218cc39b85b90ce21dd40138fa1096a54fa0f9c1f30b71275e21a885293ab09c498b49d185d20d5a390c5330e41273e2c58d14939b4bac65949cb831205124dbc187136d272668e87ab1905271e3d58bc2938b162c66b493b8d7624ea331c2e90cc5270e2c58d0892e311342bc441b92e2106a4e0c3b929d526f62828509199d26ee2c58bac8047062401149b980e215e24c1c2cb04a217a41f886e102c21d943b58982936f05f400949b588ae128a306c60d14ad26c61b28a3e935f01dc0094995839a07c24bec7610fa207c24bdc1e3043e0afa0f8c7610f9e07c2345c21f0d151bfe06f83308c4f08748e241f183e22daa0d8c1b105be062a0f8c62703e21d8435c858b16c6163c5a286879eb623dc49994f70d0d189e3b081f11442189c36081d68c4f189c4d746c1a37604fc1e586b9127601244c9934e8c4f2c0c3d58b5a83e32cdc51089b103e21b045a8850909c62bb20f8cb3713620f5c3d7876114420f2c35d86c112fa25eca7388b70d9246340f8813f0596094449d804924ea0b041f7899483e31b0437f85d70f5e17c4a7588b7118207c48c487ef29de0e0c3a8899d06c6189a4d8c761135f1f0c5b746ff92fa1bfa0f8c3b5162d07be0f781f10fc51bfe3608b030dfe2aea4d4c3b72355002e94f800a8d8316f45a846b18d821ac400d49a79fae07124b2c5250e1d1d865b6876103aa25924d2c8191f81268e059880692cb1d8451081cf166e0ee45ad91ab1575109621284c48ec325941fb876093430dd4493496592ca2daa4c1c1e51dda24ea4b2cb3712ca28824bcc897080125964c1838306ee2b52457d4851bd51d863b08b3716d6288445789a114420a440e689790f962aec57689650daa2dba457ca21115e26862828b5a915f00740e688ae92f31f2c5e748af8b7e2aec8f589788fc71f8c457481d903a1002411c40110464a9a4cfc5bf0be21f844594761966e07345b58a21160616fc5ad876115752676a5d8b6e8ec31d843aa47f18bb21fc43aa499b8a2e393a4cbc79d2469265655d8dbf16b5180e5b78a5d16b50e261c486028e4f0e24393400b8712002a452c389114922be1c488ae8fc70e243f147dd87121f723bec24b0ef9264e1f781b30d7a0f1c12882cb140206f46bd885b0196078c70a888a909321249b049918d7a3d6a17ac8f30f2a516c921859905e925ee200897a931f1b2496b42a187a6092c15086ec931b07a46cf49838b7e21d444b840116b5260616e939a913713fc44d8a5c92fb14142848d0a92f717c42eb8d228f57141428647118f561e9236ac389077e0f8c2df85f113ea22dc45c918d231223cc0d388032a0a1e9c38886570c5a1a6c36a497991622c5a4bbd1891d1518560f2861492e3419ca11496987ae0edc8c28a5c92b716fc4ad496189fa1b44a73495590da23c41fe878d12a9256e45987e11071254e1ea94bf23f90cce1f18797035e46348c4833310c1252e10092d112b925161dc9303080617f24a0c25107d23bd43db8d7b10b6087c0f2401d858e0dfc00e49358ce247b4230892980ee0e4a488c3ed0ece1f02327c52d0bda15da20cc76f02c1105e3c087a48713193c1c48970839317ac0c681c8882b0954129925c87130e242dd89610b1e252c2df89770b7a254c2c281bb12d10e264ad838909f2141427e85011222254c4a5809f0b0a25a42c589610a5a10c497e84a302ca057c22b801305e612cc91543898baa106420b85f1116e23043f7858b0b0a25844b4841512fa23bc4a087cb128a0e242fe44158baa17c445b8899082a03648c48419082e1e5c52e8867126a06bc838892892df0e4c3198077015e07d408047a9877216fc3d4895492bf518c459494387e6035a20ac415082e24c62ea84f287130e2c1c48866925b)) (q (ReplayFast.packedGroup 6 0x22dc8c69189167a27346df8ab08bb71c04a0481e489a317ac0c1861c870f06341288027078e17a450082cb02c2260c3bf84f7048f1ab47e7418d804e0634a6e85ef0faa009c0c685ef11ee075a0c6c015031a162c53f418d831a00544e28af90f56162c670418d804e17bc0c68a8703ae1af44a1838709a213da0c6ca870bde1dec013818d048e176a543c015199503b62e780ec92472a1c4918baa950f037c0708b8c946b128402284a8942b167c6324a03943a28448fe8a0a93c3059c98249d78b1e2a2a457c9e3140627aa3ffc4a9094e1c0438686010512012c93d4387830627a413786bd0a32055c270838725c20f1c06b89d5074246c236ecee714191aae12a86aa89a314641e381fb08661a049418d4d09550e1e0618100802b17bc0eb8183004e4b842f583870a5a059c96285750ce21b741f7861d01ae003c0068327081200540d585531be60c1c26846dd8bde0e1c01386dd29ba1f5236ec5ef03ae23dc013418d804e17bc97081d71286367c9fe92750dba0632123c1d70f361ab4386944d03ae0f1c4a183f30eca1dac9fe8fcf24f60e9c0fd82468db32a4c27e8a9a8bf319c433284a88bb7075c970944d078e250c1f986ad27fa49d43ff9409031a1d942ed85f90c0e1a049e08a868bf31d943dc83c7078a091c12a89e11f721a548d380af0bf1176e0d48d950956091c38485da831b1ab41f985eb078e367c53786d903190e1e20580270bde0e1c45789d689ef1ee427b4a058a5a15cc03d92c4915f173429688af03ad275e2f781d7004e0e1c29683c7036617ac4eb825114020b2c1f78d7b03c60b0415e8fcf03ca19cc33a857293af0e1c01394dd0bde1f5447bc52d253a060c319867125c20f1c4a186ad0eca4ff403b928304e225bc0fd8a05003522be0d985eb13ae14b40b38183253a47bc9a080370c651f861eb83d117510a7e820829e87d7199c2bc43878bde075c3f08785004e17ac4c98387115e1e6447b85bb080222dc46091890fde0faa47bcb690f562c02457d4a1080222e446088f30fde28521c3c7c32942100445c88c111e61fbc4578b07070e0e0c364872f11391f862f781d70f0a52f420088b911e622dc8c48027078e06cc3f0825107de28041658d7b03c60af41608fcf0d2e1aec35681e528b62dd410f94e48fc31e14a5e840111821fbc45c88f3116e462401388af11ee28543cc83eb87060f1c1b183eb0fc21eaca77875b15ed285645788f98b162d9a47bc7c3117740f456c48afa3ba416c3958b00913b0db459543eb9a8a0fac4578fa08fc30db459645d18ba20aaa3ebc72b1cd51e162c58b588b13100c8ee450d8b1e162c5a144f790a60f1213dc58f1691009e0138a170bde09ec0eb44f38baa12bc27e84f284f709ec286858909ee009c3c28a250fae23043f787d32846285445f8a268faf1754a6f88390376286a3c2c5d529be22c43eb88fb02a2225c9828839143514360138a1c89ef009c205c58b143d09ee50980278b12009c27b840b166617542828ab101be1f8413d85bd03762cc2205c50d0baa14142f581b30b1213dc29680270fc21e642e785b9095a1e1459e81bb166216f441c88b723122264975840b163d1e1601387c30fc114360138b3284f71e4c2008a5f03822cf445b83db02da17a444c827b163d13de013841b8b162cd2205cfa1032603645f08632804f162401385050a122c4c5a6878510de162c4798b5927e206ec5af40278bde009c0eb42118422102a13dc76f09ee1cba013c1b30b12106c5eb850d04f622741e585cf03061aec51a80270f59227629685d502724a7422686710ea222ec7d080d911ee16542df84f316ea23e444e48f7880222dc45c918911e653bc4588b7491771d447e692b72952100445b88c123121fbca7787d3165909ee286852d17ae106c2ea85eb03661e6c4a188bf01b223dc2e785b9095a04e494e844d04f613cc44e87eb0fde22ec3e984010b7a2c8247bc94301b2162428688bf0a5a2f5c20d85d515421ab409c844d09e612b42ca84af11ee2d544f88b20954322743f587ef11761f4c4b98b2a8a1b2f5c20d8bef0a1a16ec20088c10fde508c55083828a1b2c5c5b4850d146a2c025f7c41b17ae1f0c58b4bed8ede0d7258bd4a1080222e4479858b162d2f5e20d8bd716362fb458e850d146a2bd25f6c5eb08362f5c58d858b162a173c0d987990a5a16e42568943117e0364585836d070621b409c889917c311344984bd7877225cc2c588c1162a1fbc29685fd0b464a74585876f1639106e2c48b1317ae2d7c2c58b59083616f40dd8b4c88372c4c5eb8b5f0b162d642c481bb169a1f0c20d8b6097af16fc458872d11fa066c3f78b232846162c5b088bf16b113de2bc86c9089a13da5d1c58f150528c6516850114612e6e50c8501143916262c4950c883317a420c47e1961a2cec3f08b3297172e6c5d1850d17152ece2c78bb28fc34fc43f08972945f100451785f097ab16fc59d4bad8b762cd22c4c5ef0b12075a491c0dd18d516262c4852d0bde248c47589430fa9248e0d986bb0b9e0f2c3d687c3030628d40134589976a332c2c48a3512452a861b98b1c946b0f2c1f786c1027e24ec56a80d6924717bc2c487c307961aec491852523761c34a068a3527ea1da4550874b01b223aca1e93fd0c922eb40b592830166469c1b1880c946b50340c1929d0af2) (q (ReplayFast.packedGroup 6 0x23c4458460d8032005424487d1039a1f2c51394df115e0b4c42d84f90eaa183435e92b708623dc44958227281212cc4db8fcd2589183654488950c36227c306841d0fea29c244fca55083a299a42dca890be222dc45c918d11e61acc42d889f0cde18d420e875b14e122be4eb8ba329061b4420e83e1146227d451c8a5f14c628e40758a9a913f29849f88a5490b728ac9f88a36906b28ec3688a448fff29d45c6466f87ba19ba3c9c06f0011122600c8015039a122445746b38d66298a020c04300811b6e4fc8a368083010430f86da8eab28ec5228a4d083a28a2397d2e108111c7620e8a1c868f515c11583470af11b16022844a8d672a6c8fe8a388cdf0f8452b442f916e463450142fb85f614fc6444407833a068c9f689d485732f942bc416f898610ba08cc3e5132d006600a811904a20b1c1f381cd080e13c47768407002a046427880c3019626dc16383c304a21af414388830fa21f2c00c801d039a0f9c15c86f50dde48747e08a0900ee081c7fb8609044e4dec140837d1dfa1c2ca818c110be205bc45c8bab182d0a06128927d05de15dc2d983b2803300741f382c704a20f0c82b813d0cde1acc27886bd0196030c14382070c12006410ac21d0502184c1d94019a446155c00c82ef24fa08541d9450f936e06aa203c01502320f9c163825107860d6c287837d0312265c27a840703ca134a203c1190a1e00541be82c706b6415c09e86ef080e0d3c7d34615840e1bac143450f802a0464287801d039a269492f8a868a1f005408c8309858e0f9c12890570dd60c242aa44f5843e2fa2269c2c704a20f0c4c1440787ce09441e183b30dd6220a1adc03518ce0a4e34b829285030bac10f861483f71cc45e5414f81c22dfa08cc14f09f207ec00a83c30bde1044203872f039a040c3e587d10a3252a41ad8081093612540d1819d050203c405981190a1d0d6e28c8707081e10441e18a7505fa515c88887ff13ee06247fb816703550c2ea2b9111052b062438e42838f36134a0a7c9cd029d09fe22a86650af1089e2ce8834829f07ec00a83c30822103c3e587d10e5e089c28288410d7a09fc0ce809d012e068c4ea853525c2053c1438207113e181430386e71f7509fe3a780c3019626dc0d5827f0506128c21887848507515c22b848f052a07643a48b6127922cb446a89c90e5a328a13fcefd28ae12a2113c015039a1cbc3e887cb080e103c20881fb044e027404b81a304fe275498292e129420d6c517427f802a07ec208840f080e1cbc113819d03460f0c140827f0df60a0c041427fa83e02ac12981fb013a49cc00a87cb0786216c93d83b304fe0c2c2bc871f09ea1bbc34086950e7913d638784a1239207847fb430b813a115424b870f0dce181c103898922e50a0604b809d18ce1b140a78fb9051600ac9d082811af60c2c2b085db016253c4300414f874e053c13842279c960f0c3a790ff171a2fbc88b86810cfe1bec74e822710b62f5c27a93d48e5f1cbc2828ad08e5f00543e887cb039a2faa362c097013a16bc29a89d908111ab636291bb252a0a22335c5e90e5d18fe29984d484c318248e541fb83f600543e887cb039a13e45f0863f0b1e098231fc7f11766163c3d58bba83f700540fd819d080e103c24486ad078618fc5da866a8c7f1bec81d85790cca1a0c304863f0eea0a1c144803f074e4d241ab466b8912005435681fb081e53340ce84070002020ca4b80430af2392c3aa8fbb0cd61b9c30b86070eea2774103475583f60054356840f299a020c0ce94970346476c078850c89131f2c00a426198de31cc3c98b8e83f71ab40008015078617bc207840717e213e429286bd0f961f4438386f510a607345f58a7505fa09840fd80cb018626dc13fd457222209fc2bc41fb85160e9c0fd435b917223cc45b918d29421d545ee41fba22206241ad80090356122494a81fb0c9651bc856924497d71c2c6078bea97e3005420786ad0f961f440e68c13176a2fc487f4c138e162fac6098c118a0a142c6084c138e16303e3f88aa697d72f8c5f5879316ed2fc65c68bef222e19a4341863f000608ec7874bef84823c3a5f4c77106b92f96299877497a719c47e64b8b84a602c23aac75517164fc45e387ab17a52f862df827a97bb2c1c4588af497af0e9c12a835b17931da400d47338a661cca116c22d0ae92eae479939c975314142848c9c80ff115c03f493fa58e4b6c1ae418f831e24fa399c7690e652b5605e85509307155456a8286870f03744c141c9839203741c341c9979203845cc401f803e0044a1e81c8971b531487f46b38f3a1acc42d4b2d965a2e345d4822f1e0214ec7834ba99df614ec7794b8d847608d4840853b20ed2cb6a8a8b2d04623c5a596d0e30a76435a58bc04529f92a860018aa1047a08bc8764aa1a27a08cc86d4a8ba6fa15ca543c2c704a20f0c9d1855494ff10cc25049cd8206073400a41c183822a9a4c9c2511412028402192029307037c63f48f797ca2fa44808bdc8d5b104400a44f7932e1aca1c3c0df1901091e1de8b3a831b122c23f8f24804f03ac52f4015804e17bc0c68015140253743ea85e902c213dc1658251078e260c123877e802b005450b818d004e17bc1c3899303ad0e1e0c682cb070e094400a8027078e17bca5e877b0faa24ec35d881905263f3c77a9223079e0fbc5d889bd0be2) (ReplayFast.packedGroup 6 0x2d47e887390e7e02e4594896d157a2c1416781e3070902e682c83d7076e1f7c05a86b926d22d9455e89cd0172092458249cd8b022daa05ac1d101691f7e3ef8aee937b0824916498faa0203540ec8dcc92ef03cca08439797ce25dc63e432f872e0cba174c2e902be4ea21afd08306bd1f7e0e887de92db27dc59447df9632072c3ef80b50d721f0c4b68b3892ef13aca71496d96e6147c55e8b05059e17941b983bb12da4b5c18188730d92082c41f8ad70e1e07b433c8242816b2ce405a8b528fbf072c3ef8b3892db508c5b9478b8f1633624b5cb810f1630aa21fc0eb18ad0bce179843e91d3146c72747e383da2e023efc97715791f6e1fd88e907ae321a3abc51b0862502a21fc4df09c210fc25980128ea70dcc4b545d18d7e1742350c24b050251546cc469da6460d822e0c3b50fb626f2294ca5d178909a64ee8b050f862dcc124c41d16b902d605a89d7059e09246248de3139a0db43e18c5f0bca263c1c24249816a27745949059076e38cca1640b593ae072ca328de30f8651b482c8abd0bca02d458c80d116ca170405c8b6b0a5212bc5ae40b993961d4456b89fd100502d682c81cb157a2bbca328de30f8651b416783730bca25b43cb83e928461854436886f231a4624a12884315ae4d84401824903da017c3ab87530fbe09a413382df0d421a7405a80b90fc5275e4eb8b0493fb100c4dc49f98026076438e49f79c661d6c9f4886d2312200c4ee49f583962e7a4ebc9d713bb072c55e49d78f862bbc4eb8b7293b3000c260909e93af1e2c5ae49cd83962e224bbcb5d06e6235646a91fc82b725dc0ad49c987da48c49b38ead0f8105760ae81630025270604a81aa937b26cc1fe83d3172925ae1bb8bf490d71cb41de896a884b21ac21248c386ee230a4dcc37707f513ee25789b8884b170425784fb084926e62e08528934b171c2a84941878e25021c2c5e507aa1d6c1b68987279a0364482890b057e217c3f7820b070a0cea4cbc8ff10da11761e9845c8dc71b8c22c486586ee51ea294c7970a5221949d2498986e226ca195d1fd01d620a4195484f909e508a4c1c5f72279258e045814292c30f2c3d69369270d251e8ac84811e591b8e37189468cc709441f4866288271394209495f80063cbc11f9170928f19b449dd2c7057d24ae25586670945246612b801291ab463c9f448c78baa419c207456182520e4a206c2c90f360fc470a8251078e1dfc9d580f3081a022ca178560804f13f401348af84ae20e244fc3a707320c822d2c7991dea0be42d28e10912b0ed40f68d9907220bfa301c4fd15fd168e9178602882f0ee41eb85a312aa21bc8c488f3082e53ba184c3090bf9222e1db8ae69107251c45c485b81161aca284c509133d056e8c4918d26de25340b6815a90730fa4931483781e603d400940938056024a3ffc3b9157d1fd64508ade8fc31b6c55b4005800a047435947bf8a0e13f42848a828d6f2a944598a528d6302dc554428b8d6e1efa0b4c74302d24bda0fec08b0d620a2c144825504e207f400d422d845a15ca3c9cb6123fa2b02023c047144d1c762e788c68db717542074041937a010223bc5bd12c1103e2de883885fb103c17e4347868e444218ac31508ed091e1da82468db30f543f046b3879624ea0bac01512f901ce039817486b704241ad46a58c8e1a92195c3b7065509b61db826c85fb104417e461587aa3e7a0d0c5d7034118361f7888a85f30f1c17c44f187961aec3d6448987a60f545c8442f87a60f5c1ea8b988613100c97542ef87722d52013c3df004d0a4e3ad863485030f4c91c425b8772257a113c43900a508562df89c0827b0b643a740cb951a1a8c527404194f613f453e401d896a096a00cd499048e30fa00ac01500820f9c163825100320f0c3e581cd052613c435e80c311060a1c77686ef003a0df4049813d1f82282477e8a4d0f6e28a2049c251042900760e684f104a20f9c1638eed0dea032c06189b707861af41438883003a024c90e82071fee1824113828081271bbc37a86df09e2032c16383c304a21af41438883003a0f9c09e91d91fee12242ab83b3094a024c50c4293802a010400e81cd0fa21f2c1f382c704a200641e1829305de0df40c4899709ea079444184d3050e0ecc09e8d2d069e3fdc217852d263d0bbe00a8041058e0a4c0e6801d07ce09441e18309243a497c41b83b305de1824308860c885f529ca7d8a27143a10bc41c89fc8c1b094430a8df88613005418480408a9f13f450d44899232488a149c0350526542a217c8b71172509447986da8083006400a8489085e1f2c0b381cd0c1a01044f0854f112a1b64337c71d1421153e00a8489085e059c3068041222200640e682d306fe1f2c3aa8a8929be14b42f887ff116e4634359866f0c6a1d440ce89e90af212442a7460d86fe0f940c481e105c61e4c0d54041803200540e687cb13ae01045188ba3083a520a020c015085e444400c81cd29be0b4c1bf87cb13ae19bc3aa87ff0c6a01040ce80a10ea226e2217c019002a0734544848929be0b4c1e187cb115e18341f2837d031210bc2f884f90fea1af498292b70862068c9c3940909561a045eb47f5803200540e68a8929be1f443e58a27085e17c4306818906fa22bc16983c3112a186c44f87f528ae15e43b48771218a0794006809713be49ea3fac3e312c6)))) (q (q (ReplayFast.packedGroup 6 0x25cc46087ef207a2b120b8c1711426083c0b88b130f561f0c58e420f82e2284c0b883f70b0a05d461f887710ea225c10785bf1635083e2008b1282e3083c0b882430f860fdc2c2858b03e203b454a8a5112d22a7a121c01507ee080a107c171041e1f0c121424d8bae17545b042438b161e143d58b68841f0fdc07682038b0a07c20b8c17103be28941dc94df07ee0f4c1ff892f0cba21b44378723113223cc20b87d70b0a07c40c1820307261fb446580d9143e059c0c1852d0c664d042a9844d25e2032c42684f305b21c1452142038a721adc0b3852d26822a4a0b8c17103bf16140ba417187a60fdca4c83ff10ea225c0ef85bf12e61f5c5ac83f707a652641ff8875112e077c2df89730b0a07c40c18417125e1c8c0b3852d0c66154c9a0884d25e205c418582d9235e1c141b18bd904b6306a0efcb5f08021614a5494a103e227845f041b996ea25cc5b04171a93221dc437884316ea2bcc3be8b56829b147c06486bd120e1a4a092c2dd07b2512c19e411f85ba0eec437811f10ae50aa090c5cd122d047e3ca886d10de2184479826281cb147ca3540bb84723eaa054c1d1015202ec0dc89f48177047c054c1cb01762ebc0548ce705aa312c167878b18d902ee05482cf05aa02ec5ed8be712d630e205dc0b505aa311c05482cf06e21f6c4369189017634d46428a5d1a4902ee0548371059e02d416a8c470fb621b48c4820306e202a4a368795059e02d416a8c470fb621cc41f886f108621b4425918901ca147c25c810903da02ec1258fdb05ea02cc34b869b0d3e1a2409081250a522f42092c1af03be512c4cc82e10a22228c4524121841e0a74328824281770dc4054946d059e02d416a8c470fb621bc436918901ca147c25c8109137e321c5ca880327ce195c05d8697137a46249f38371059e039428f8397275902ee479885710860dc417a8895029a1e8c127824d00660e2440080ba815303940548bf5087e02a408fc2cf016a1692054cad7059e039428f82d5016a10fc2128c4b18da33945d781ed0776092c3ca81af07be1c0c4de80030e121bdc1ba81250e5a0fb4335886306be0b6c09080a90f763b0466c811f080a03ac95a836128ae3eca054c3ed0f3624443e0876d069205c413487490e8e08ac30383cd01520d1221fc51f05aa158409d8a6f0e061c248fc89bd12b23b9a212c0e50a3e0b5438189bd06e21c2437b812515de19ac1f680e50a3e0b544de8371016a311c0f6835f024210fc9f4886f10e2210c3f48fdb01663b0426f87c112224a443a8876d069208ac6558791210208e477d422b89be48cc21e8920824b1c2416780e50a3e0b540848381024a3b9c9f58424824b1bdc38482cf0a3e0b540928dd3045510fe1678b0484d710fc134cefb218608e48404121859e3b9ca2b8109213a3bc4001812121321c0c37b8faf00ba428408f84e71eb2276423740e5816a0b5c07287d4840730f47818c5e802300440068194829b4f641358c6081cb04ec07287090e0629bc16782d705aa158423591f9016a09a422c814d23f20fcc0d9879b016a3b9c10182010c0e003c12e8299879a0eca134c29904d111ae072819f0ac1116661b8bdb0d46308221fc43f046608fc783443fa1ee08c479a40e583a2039214cc299087e08dc1208f04887f43cc11a8f32847710fc22c823b047a3cca22ccf1f047e451221fd09f217e090477c40e5826a0392212cee71f5e515c09081ed0849063621f818d128d10fe23c8485090e3c9a14cd1451e3e08e486f41eb9e5a11cc7944141809e111a072c709028207ac16782d5016a10fc10482030402420c302800d04d20a6405a837501ca12942358d07176e33bc66685c50bf510fe09d843e853332543a9829884573efc21281ed214208ac83a443f83d60b3c05a82d504d23b9ca2b810902523ebc21285a506ea07b4090c121000509a65ed826918410a666568c45193e318412d8c9483d71c240f5422b85320e5a0f5c6f7027605041c082cf05aa1c0c05a866b034a067c1b185a503d62bbc134822b0412245410184ab0aa618142a38459042508ae0f684f128ae08ac21f84a90c32340a134cc370d4609a2278c1ed09e250042608f551ebe08e476b45c197121f8c5cf41eb977e07ac66945a5995a329c6308c9513322e7a278c00303da2c6221fd07b00050a160d2943b050910965c4843f1879048684e8121213109a661b8c0b17ea2f9c1e988bc84ab03146dd400980120d5a0f5c1b91a1a327c2e08c76816b02d41e586bb05aa07ac8dd8693130a147c12a92fb04d2537406d88870cfe3f54336809f095109a605a81eb0d261aec28f92fb00a24d3c8dd41eb83a22ce40e58abd016a0b540f582690b4a1acc059813f29ba180482c84f125c2216c27d8b290eb6200c5a98b6516ba10945a344fb812a148c4da44f1a0b202d40f581cb28ca53742f283d716a62d945b584fb16b9088e1d0837b03124b840f08bd7044609c20f5c0b504d204fc0f58005191a072c4b085cf167202d4278872320b225b45d38bc5173e178442a496d96522c6482c85e5016a13c43918855876a1d6ca1588552799258605a826903960014646813f03d62ce455e8b1920b20ed42f28b2916ca1d6c16e8731272e4f323efc7771f9a19c431947378b9e1cdc27842498b9e258205cc43125f502d657781cb0fa22ce482c87df0792) (ReplayFast.packedGroup 6 0xfaa2d2c5190a19158635c83ef01ae03ec07c815d25c213440c18561035600fc9ac456183720f247e8873903c60fbc06b80fb01f205740c1870d0b4a3bfc2b082bc8b4323043f785a08b4b1c341e48fd10e7206e40f186af00360fbc06b80fb01f205740c181ab0af24d341d392068b432b245658ac315b60f7491c459792622b422b0c3a7269a06aa298c6e10b9a17a47d287650ed6041c6a883c50e8610f48f240c184ae03cc25980c1016105662ab815889cb19cc2bc447b87e21ee43b285308373181430385d0818f16a42ce80c703710c7e171883900560c7a209c5cd248a168426d852f020d0c3e20984e508f60c3a29cc59f276914c62138df88a230e9c1cc850fa98639ca278c59d2949137648c922288ef0f043779327057e0e9c12c86692986006a0b4d37702d2188206dc3ef03660a9406d8320868f17bc6088a4b14810d162eb8c2e85df09fc41982b9857215d2127c2c904a20f1ca1741b98286011426e407b80f6109202bc52d26bd008e0648990800f005400387d103a21d8200ac007004607440b881df049e074400a87d114162aa49f78abe8047001c0e881df00ae001c3e587d10bb20bbc72d918d105222dc48481b914ba200c1ba875100450cf62c58b4e85df19bc5134057800e077c0b881d1156a1f2c2c7858b0a6227845dd8bb30f5628b2003c05703be05c400382ef1575098e1318b6c86572db4a558b2685df16f40138b5a800f015c0038b50849f16f40138acd1439088e5608477156d02e65a6841d16ad015e02b80b903be001c111824f05de05d42de802707be0cac3f6818906f6163c19e81670d4e158420b8cfa867b162c68e84170a210cae2c787850bb22c8c5af8b4106da0ee44aa8615231a05b40e280d9068d0bbe2de802715d209d64028344849f16f401384ec8447015c05c81df000e088c127827502ea0f7c1778f39231a0f7c2ec81c5230647f406c816d068e163c674427585de077c1ef8275051746348fe8b4c84eb21b4140895518a9093e12781de83f3162c0fc424f8b16344c4cc8d0884471f0c07689cf083a270a0fcc58f19d502e6003841b01da335402b8b3103be009c59940958b1e2cba02bc17103be001c127809500ae2f0405c83b907a60cf455b40b9800e05c455a4095957e015e3e180ed177a2b0423b8a20800f025400381df02e2088c0f88057017207e2131c41716dd02e61ef80b90772098c8c6895484c747f45ad40b98a3e34844a98c5d1a0a1af405c41f983f2266427841f98b1634aa02bc1f10a3e098c1e48fd10f861ae413a898501920b5414481f904a61ab4188809f0286015c0d542758a7213c2111cb37012b143c00381df0bde025411187d484ab03ac06e8a988447077c003850f012a17a497087ed04460f1c0ba86bd130a032416a86ab04aa0a2c138851f078a061c0ab92c503f1088e1ef822304ea14b42e6816713c21544391832b1cd615862c78cf8865703ac8fe9477104a463428088f310da416c1408c4e84eb09d48fe878484eb52641ef918d10da0a044aa858b18b1088e0d785970b7e2d7c595832b15e102561e486b904c63f4439f92e10ac205d44c280c905aa0a2412a82710a3e094c13a82230d5a44444438311136e02548d3807e8ac31f0c3c28539883a47f48c6886d0502162c62d45118b16347a287c00703be143c5e782630b16335c20e8ce08a1f001c0ef87c308362f544f0850f0b1e3322287c3df01d6101452f435f87420e544c28174800f077c0b8800683f30d7c0ba4007957653fc2968ab103f2059c4f093410e46143c00381748a1f0c6c1e994991766175449790cf0a022ee218dc5bf157d07e628883c91fa21ae49b487c30a72147c5608561130a1a4c1af8253063607e4188809f0a1d15862c58b8712d22f0a29ccac113c61eac51045319466271c5e645298b762ae2288c6b926d226ea283cb33083a2cf2278c58b1a3513b6076878489cf03b44e2424f82e22ac20efc1df15e9090e0b181aa83bf139c0e881df02e2093c56e8243155617643d08a110a122bf42c2876113c2533a003c52d25c2059c1e3851f130a1a4c35e85cd23de4d0412981f905e6001c4db89c089cf05c41278aab0bb216fc57c83d5082e0ee44aa858b231a460c0e2816d01b216142c78b0109ce141c27694cf16060d1e16a853102ce1a9c04f8523068e13c2283c16706f61a9c63887ed18e513b62df858b07aa2c042768af715ba0db4a3844f180fe258a276cafd160614b40b389e12682318c39189b0849f2c1c12785851605139e0b8921088d7419c45043979246296213ac27504e6137a0b8c39702e2073457c44598c224e421cbc39702e20734586443f8e1a1c24550439783960e5a212c9352632367a1cbc1cd02e20e5c10181cd128603640c192e1002a17b43cd81b30f864ff420d896f1e26010450b8b3b15c613b4598439783960e5a202cb330a022cba1cbc171039a0e5c00a94b0872f2cf450b8ae313562cca1c4c71116690dd69818b2286cf16d4714436191e61c420b8c1cb02e10d7e06486bd29ae1a4a131c3c904c50d16a54949907a62d545af833d89fa0d9a185c5850b162d8a14ec3f31f4219ac3b78193052e1b0a134c3b71fb5083e2838b4082e305c41078af484c71d047e8420f841e05c4508420f82e2083c1fb8203049f03b4121c58b1601083e0b88b0715fe)) (q (ReplayFast.packedGroup 6 0x5b41bd81f902c5078e03087d10835058e0b181aa828b103c57340618302010ca7f814500c217bc20581d10fa905162ec80610a1a102c04f8785061623e44ad833d0a460b3c3f685e902c21d942fc81070bd20584370814483834b1c0d041458e1e1a0423d406182120046008814500c2059c9b487412966522a030c40b028a1f440f18011028a1e641e481630b162c941ed81c1175a018466b41c1802205143cc83c902c6078c2c58b25040617641b6833101be13b20c0c58b15d5058e171837b030105160b18a250382059c0a281630b0a1d8450b837f1e9a1c8c02181ff14161764a6f950511f6225c2f8858f02ce286450e93050a9d07fe0b18a0e8383102c0b1c20502ce070411385d903fe0dfc0b18f4d0e4616143b0829d04f60a9c4f094a8854f2d7c4118b2a853b16fc284950511f6225c20085f10a162d044f08b4c844f07041028167008648441bf8f4d0e460c6c55f950511f625e455b41c1838207fc0b18227048716fc578422795d201841ed8ae0840b078c0ff81632942162c3c2806107b62c920b1c37f0782058c00841e3808653fa0e0c043155106060fc934c82c70b8c9b2414587ee07fa078c7231e99036e3589491170901d6a4c8614802300441bf81fe80c3141406f8a5e80af155c8cb86690951004600880430bde1f440eb401183fe0f9c03085ef0086486411382cd00ea00440b381970486070477e8a750dde0a7415f929713b60b341f3815d239e095c18a82fd0dde47ea008c2cd24320f9c0d58011030e4b8406d8f4d0e861cec0f180f12552137415f847704b2015c2ab8aa309cd03c61f3925f01fe1b9410282570c7247a417e40db828a3bf437780db257a0afa03ac1ff0bde010c90c82cd07ce0184113870b04864b840c0816702c6065c03a84dd29ee0704078807f0e9e2a120e0c5570af24a5c77f86091ced01d60cb81670e1617bc02192190136070403a80770af24a5c078829d0dbe472415a82b90b5a35ea14ec2bd074e14448ca870e81e3540c27c85f1116e46348c480f1129a2a9a0e0c04302ba473c90582571af6065415e86f50dde472437589e909c20ac48a141958aae13948cb4181808601840ff83e7059a090c38581ab030214b47a687430e76078c0ca92a9057e187c2788950832b061c06c80ff032a095c15e4195830e05b42ab91970cd2070427c84a9068d060650680430bde486403081ff07ce0b3412181ab030e05140c092a9057e0e9c37a8f8f0e9d06062f78043243201840ff83e7059a090c0d5818724be03fc372825705ce036c37a86ef03c6060442694c6830312ac286401180221b941cf82e5032905160c09197074e1b7c06d406183fe0b8c2f7804324320b3414e8167032e07e40a2928f0b6216ac1d8879d075e1e7c000821f2a9215d418f801b006e19043d884ab180214640698060853b0b8c4c583e90086205495c81ab23ae1b9442686130312497c152829d0e7625ec0b4429d8ec251f48f6829d094e0f7214ec70709461a0a0fcc2e3131607e40ae42438b0a1d820cac011032a1b948d380792645089e3e581ff8bde010c0eb41818dca060419041f9836e22ba0c0d47d001a465a078cb83180629349538c2e81b737e4160860528fa497c39240438396036c0c081cd0bde3fe43e181cd01b613440c08d4d035203e40ae852503060a741a281b90ed600fc022804325b623ac8ec83070c3e03c439194a123c61904856911b03fe10fc3df81f883ff163c1c9418181b61f0c06d82431b6e090c0e680f901f605740c0904703ea07fc10182a70a5a034c11388ea83ff0c444ae418181f603e40ae824301b613440c0879b0a4a0d143b2876b03fe0bbc3d8870921a6446a177c0db0f36090c1788525068a073426887650ed607fc07d80f902ba381406c81810a1a00a4268876b0eca1b841b187af05220644069805308760f1423d91e3084e1a14381870d0d2a12a4256844d060a1dcc135862d05de000c4af848304ca07dc41588db0da6194432d90ec860b0ac4182838308350c1643688990b2d07fe1f781b3061a0c140ff84508a4b073410144e78d8e2592121c1cd0486080a1c9cbfb182e26c4602418185c606041bd898b0726523c07c815c89a317b40b043eb95920db456543dd8b0615fc5a142438306090c1a2d2e109a10c1e0b181ab03723bdc19140db81b607345e742a7a08e015c26841b9813a06aa06dc799079206e4171818106f6262c6a2928f04ae087c0ae80da8373073410180ed03720fac0d482a705df21042c589f28563210450642a786c60bbc07694bd07de035c0e68345054e0ac44ff89eb07ba0a4a158c0d90792139c3d687030df64472153c3c90f320fbc0d9830706220ecc15382b110f50fae1f780d701f603e40ae92e101da060c0d584090a190bbe07694bd25c20fbc06b80fb01f2057406c81830bd60f240e685ef09f21494177840903560fac2b089e90ea216844ff951113d516861e4856106c613e427345618e021eb2273c0ed297a060c2cf89e902721d4422684e72902203402389ce89cf03b4a5e84e7080222dc44c84f30b1633421a2c34514190fae27c83c90f3207341f781b3060e0c441d982a705621c14a5e83450b16291a1a2c5a10be210041a241b981da0fbc06b818307921e640d98fd103721ae439c81e30d5e006c2b0830707660a9c2d2870f0cca) (q (ReplayFast.packedGroup 6 0x2ab2029cae30a3e0394a718aca80831a64553401f82d606d40a54019839a006404d83f30bda1e6c0e58139036600440b88943030623bc2968575003e4ff4327807712de519c0808283015a173c14c401981ae026c2f681cb0272004409e8019295207fc07c80fb03b2014c0208171030623bc296857511d607e4a4784910aa61c8c420861b06d651fc3d24053813617b40ff80fb027203e40ec80d901ae04f40088053030623bc296857511d611340b081a9208a124424a819521062a842a9872307d6045a0b0c05303fe04e404d88ef01f603e40ec80110702523a08bd4a90022006408b85f10baa2ccc1c1886f11e61e945af4117a952004400c88b71172226447987a516be13cc5aa4053813617b40b081ff01f604e407c81d9027a0044029811703520274204817f02f20ba417693070f7a1d1c39e88e122e5045e07d842501f20764a478117281610e40bf801305d20e0208bc5ed02c21c343838aa302fe004c0bc82e905da0e9c8cc877880a7072c04d89950ba61b842f6816103fe03ec09c80f903b2036406b813d295200441e683f300a602040d481c70f7a20bc84183a7069e0af421f81171491071e94994ad0aa5014e0e580d7013617b40b081ff01f604e407c81d9027a00441e680d307e61e6c0d9948f038e07e4174876d0ece0d040fa84510882154c696805283ff026c0e589430a4907e6008838081af04e40e5809b02e2035c4a141718396149209ec7c30135032e2e685b90966048204dc1cd027216140e581f10bd6060c962809b03fe04f4065884129521d442eb80110be2520445c88f315c608449f882048197026c09c8585039607c409e94a9002200642f58183258a1d440ff81710c360104a77890311e61e9c2a780ca82e3026c09c8585039607c409e85eb03064b143a881ff2952520450b413d827216140e581f1013604f409c8585039607c42f58183258a1d4404d81ff29be080c7e9817107de07e402042038bd6060c96281b30a5a15d42e7879911ba19c44758077015e12dc0ec86170e3a1dd4174801281af035c29685eb030615d42e688eb00ee040421885191ca505c60c18fd3079e18d206bc52d0bd6060c2ba83ef01ae23ac03b80f902e107fe0e681cb013616140f88139040607fc09ec5eb03064b14296857503661e642e788dd027a3e8417488eb00ee02bc4fc413d8bd6060c96281b30a5a15d42e7879911ba19c406987df0eea15442a686090c2e05940af8447020a12dc30e848d015e04f204dc1cd0272072c2c285cd002207c42f581830a5a15d496282151f420ba4475807708624bf495b81210136089494984b3286d085609c8585039607c42f58183258a14b42f787df256e23ac7e983951fa21f52108cba90422323c64884c7192d084627182150b7a3282102cb3b09c62dd2101c1cb144d07fe5798b6116ae131c5ba417183b24bf209cc58b040a04e42c581ff15d605c4580828110de23cc9f887c316cd04e62c58205039607fc2c5830b0022250c10180d9162a2bac1b98b590baa14141c1880d10da21bc43a80b3016e22644798897169e4fc412185f116ce1d942ca850d042224c435f8433089a42b409c42038022537c53487c308322a74535819b14e507fe2c581cb15d62da450f8203039a2cd41eb923910da21d48c48899112e53bc3a881ff0487060c50f83ef01ae2d6406c850508021654113c9711261080e2c58203040b073459a42038b162d8c5b4801126d62c520ffcb0113562d620fcca27141e28744b48a1083c7289c2828b6082c71bc420187d2828b2cdc5818b6f15da25a45ad412f944a2c1c4d58b5e8247180c57e40f1a2ee0c8a068c3b71371004617880110b0a001a04cc8c10fde0a045584075a3fa2d62030c28128aa09a2021c5b706cd004603a806102ce010c0088aa901320c6c55f841715822adc2ea895b156a14c4a57409981da52ba008c075008600440e88ab080eb0184008816702460f5403a837b013203442df80f11cd50346068815a80eb0184008814500ea056c091812f076e0f5416785d902ce25548c6858f0b0a07145938b450656036434b893302c501d60088061024604bc0a2852d00ea16fc0b384170b1e078c29893051695078e2ec812307aa04bc1db801100c20514296807512aa46340e280d9059e058c3fd8b2082c716fc20b806102ce0db401289d30e461a8c2a98b57109a434c3bf4075876e1764595889d061201d45ba833102da1b842f480d90aea155c099415b8b0a2db20a2c123025e0edc00882cf00c217640b383c90e824da437583d51e9a154c1b1884d1366434c192886d073e46344d3412f82460f5400882cf00c217640b3812f2932090c5788955082e463457981c507e21b8406c813305820e9c1cc8259028a2b841bd821f02d21b920a2c06100220b3c091812f04862bc420b8af315d252642ec83d512aa46348c181670bfa05cc43a8aed112e14c40a2412fa6d203443e186eb15c20e14579412380c200440e88123013252c2091c011059e01840e885d902ce2b8ca5880ed1676048c04a93051666103c5984123916e22e40ad88f3167a22cc2988b3081334b840b382e306f60fa44c58189139613d47a681ab0ed21d0c09780990276048c213801b00260b0434880b080c3060402194ff03c60edc2ec806107921e643e1858b16d21d341849183164a) (ReplayFast.packedGroup 6 0x1f2c08080190a3201841df85bf0e2223ec44b88f101d2009c34386b50f42014c2ec80110be216143b092b70e3646242ec81e301c6200c1ba81890ea20df499f406181d2014c01380110fa201843e58b7480c31f4458d83bb144a2d7c09781a70b0a0f9c1668869231a1d8459588b70312018200cc0e9002204cc00c8a19161e4fc447d889712e62d0200cc1330b7e03a402985d9028a22e447988b1026616fc008802701d21e8400c87cb01e505162f8850b173504ce08b827a80ef09f4001405381d200640808117157e01dc0a280111296282c5538ab7026607b428280528267282c55b84c71569048e104891527c24a6c9ad41018b16009c00881010fa2528458a8b67103a2d6208bc7d1004d0406074840a81e72c6c5098b0f12722ab458e850b015903a60e8802681cf2c5458e815326a9035e3208746815b17643f886d480c30f8c06f85051b7e10044c388270b2a1d443f5822680a7146400140419a3e1cd46544027804e006490840278032010455885d915c6014c59880270f862cec4ad8b32804f010459e801900822ac41f18053166216f401380d9166613f452f4053808200440298b3d0f862cec5ea80191562176458680e700822ccc008802715c6014c59e87c316762f5428f8b0d07760064558806115f247f441288f301ad018607980f508360764982806080a700640208ab1004e03640088b0d15c60eec0299361104a23cc28f80ad17aa2cec06bc901071102b6056841a80eb05ec174404181ae006403a8ab5003200445568ab700821b6a03ac019242201d406bc5d9004e03641ea81c5231a21b4008945d0fe901d603a801900221f0c04dc13d29fd01d600c8aa9158201d40c18aaa80eb045c04d4061813e1d5a013c0190bde075c03085d901ae009c03a8011161a2b8c59983bb01d22cc44ad87c3167503a659985d90a3e1f0c59d8bd501d22be408091fd165e0d8441240e98a3e1f0c5ea8b3b0dc204cc0d980e7880a220c2f840d780c2035c00c8027176201d45988b3d16660f8c3cb85bd035e14dc36d84fd095e22dc52f863510ce46348c480e90e264dbc2b181490a56206c975817681af006401380d71562141c57c40e3a31a462449640d780ea03040138053029652c2056c51f013e10c449585cd0d721d7c47440538022014c5864099a5d62c7a029c40500a5018600c8ab1004f026403080ad01ae038c2de85d901ce009c57487c304e9039e0918add133e1f0c58340e395ce2bf4140828b10d9026605680d700322aa455a8aab01321f82030c0ad01ae00640c085d9035e00440e080b902a216f41da81bb15fe2ba44ab83730fca4eb496b818b0362018407380e30d9e1b2c17081ee83032ad41118aaa817302e457e415183be107458940d58b7a009a056c0d700ea02b43708133059e0fc4a088151013e148c0a1950101aa012ca0588ef00ad05463e180190022066c09e40ad82a201d406b8019002206040e381f5295202b40fc86db16be105c5b041f9a9522d5420b8b5683030b3c291809f0286173c0fa83b5002200640e385d9059e02b40fc86db03022d845ad884f06e614b459192d7131e0fa4364897683f30ed45ab830926d60dcc5908b5125ae0fa429686c92822263a0fac0110032071c0088b1315be2c4423586da838f2ab455a8ac1156e06ee463942282b74b1c099415181ae05145d294d10bb22cfc23585f10db6083a0a2c01902f1035e03a80110a3e035c3e181450376071c04f843102e212ac49584130d021c8c3a3852f25fa05440fa815b06e61ea20fac01103be2c4c4cc8b1a838f06ec3e1858f15f62d044cc8b4883771f0c00c80110279051600880750a3e035c3e18019059e1b8415f8145033606ce04f843102e24bfc251419b802209ec3b18b7c82ff05b430a41458f8604f618d8aad157e1cb42c2819b0279035e0d9817f00ea176428f8011038e070406b81df0ec64dac58381bb0289071ea6780d7802217640e081af003210bc20e8ae91626255c1db824b05021d8c9b5837310da21bc1988b5f028a18540d892d70316210c42b80e701c61ae429680d70d9e1b2c170882d10421c9c0f789a31d8107065848b1d16c203ac39441b382fe00645548aab1582060e4b48ab682ff01d4060851f02fe027c218814b0956128c97f86ef026505fe03a8011022e0b3c2c2858f15ca2d2c5878b45076e508c1b9817e815b0f540564181a6d62d820bfc86d03820c0a08bc0191582004455680c102f2052c08b41798b1e2aca0b8c09f0a3610c4251879b0a5a17a4982814b08ae057c065c1b7019505862c78b4a8297027c218851b260a128c22b81d8827b2aec4778aae827316f455a4117a6d62aea080c3df01d6140452f40758836026c008807502022b7c57383b515d21b6c4608ac30fde2622080c0750b162d3c23586db16b1018603084c10d4103e65ab86db16c101d603a8180815b23043f7945c80eb0f5405680f90b76528403a886d28b901d68c68075231a460c0b691890d72147c1ea85d9059e1f0c5b4936b0f6a1ecc4a68b630d921d440d0826f0e1e4b1c24794b681f311ac05685d90be2162c07c886d0d322b4a07cc3d50bb246348c480f9038901d603a8b0081f32d6427593e716d21f0c3b18b6681af06bc3cb833310c20b7c0bb40ad8022162c58a409b803253fa020c8c10fde010203bc0190022))))) (q (q (q (ReplayFast.packedGroup 6 0x9560028bbe849f00145d7424d800a3392121c00519a5089e0028c44844b001464f4223800a3252110c005195d08560028b888423001462b420f800a314a102c0051895080e0028c3483ff00145ed41fd800a2e020fdc005181507e60028aee83eb001459c41ef800a2dca0f1c00516a5077e0028b64838f001451141c1800a30e20dec005184106ee0028b5c8367001466c41b1800a30aa0d7c00518ed06860028b0483370014636418b800a329a0c1c00519cd06060028d1882f7001469a4179800a321a0bac23d046e42020b0d0f7218608bc8a3406b80d6381a0abc5f70955054e3a48720829b15d484d8576824b1e743cf801a82472b0c05b8ace81eb001459440bf800a02fc63440e9800a2b5a072c00500862ce204dc005168d010e00281570136074c0a681cb000a02d40a88043000a38341b98b7116521cb40744043800a02d40a88043000a0dcc5b88abd16ca0f5436b404382a2010c002807506e602a405a825f16e22af439683d50dc22b5c0f686fd117a4fdc72386970246147c072870f2126061407a862b0c4d010e0028373016a054c021800528ca2dc455e8b29160a1e543ae81730249054e0028ecb000a0dcc5b886d716c9010e00283ed1d96519412f80b5079a00141b980b5076e097c5b88b050f2a1cb412d824b27d22d4c45e886d10de147c34b88611086215c16d8043246602cc4938ad6829b074c04d81cb000a05349b58b72829b0014a368caf24ce4e9204dc00502ae00140a6816102a6074c0e5800501522bbc55e809b000a161c5a383d50a3603267238974813700142ef8587168e027c2fd8a651c8e21b4064918d0136050a0b0c1d316e1055e0e98b6a82a700140e98b1882a3001458c414d800a074c05a414b8752358a0a2c145173a1cac5d041458e5a07ea09ec13d10ba451c3c3917a827b1c8c3c0885d0f1a452209ccf0921fe04447b54133821e3f2a08ed10121f611fc08e412f800a14f425e8d10823f00142e0411d800a440487d901510f214f48f04117864e24ea080c00528bd03f607e8c330e5a2fca07ec72b0e622fda07cc5c30df903ce1f4821d2646262a076c3d101d30ef41fd86fd0b32047a071c6a3016e09b445940d5800a03f205fc005198e330c44d8cbe811f118c0474011859600441d8814880230b2c4a04005800a004205cca0b152e2aaa030ca3700c22e5a013c387004d026e06c8d6280231614008409984a20b1c1e185552a1613da04ac0eb01ba2872008c1750021022e161806181c203745e3402784aa2982011c6810a3229fa00ac2cb2399001e2f492c4800b00440e581d1000a001c5588b33002a0b5445b88b9231a23cc8fe8af904a210343bf8b0d023a4fc43598b3a800f00140e881cb00220b543e1800704a210343bf80d901360f542ec81c5231a02b40138116800f001c00880050f8607440e5802301d20534030876316220354589406196be03ac08b402383be1d8c5834007800a072c3e1858b157203a409e400583a2072c008800516662cf4558841d15f2001c45b80158b161b6c59a8b3100460252003d1891fb20262002c1cb0022052c05c80050b7a16fc003801502f60944080400781f204e2002c0b90296148c04f824d0396004416a8007035e0054128800516c22c741e3898515b62d5c1bb84fd0db612bca3b88b71172230406c918d11261fbc0a19183136602cc0b6838b098a219c21185850a4e2dbca4484fb0115001600881cb029602e4003801504a20f54291809f05aa161407183c7140201844c28145000a4b8441b8143017e022c4db807f044201f427d8157043a1dd415c844b1f9a14bc2ce93b2800b2d6c13184fd000a267431a40e3882e0f545898b1b02f6001427e8293161500561ea80b9039604cc097801501e5001e5608aad0b0a105c0038abb157e02b409f80ed25c2180427d885a8173052c291809f049a072c00882d505e20ed41b980e30b7a05441ea919b01b2050c0648b5701724dac0a94151838e03e6011852881c70dcc1da82f10296148c04f824d0396004416a815107aa1d8c8cd89b30b16161406c886d10ea050c8c48897019217c407c80e3109e1ecc5ad8b5f16b22c8c3a881a107961cdc03a815708aa07f20a8c1c7004653fa0a5c1cb002205e40a88251029605842de85bf020205ee12882d50de605120b0c16102f600440e5817902a2052c20b850d16fa03b413d417b8b0a163c5a2414b84a20b543b18585029616f40a98b570de62dd20a9c3d528ba21b412882d5109e50947ec835f1641052e1ea945d10ea225c0a5886c82a300440e5817907aa04cc0978559000e03cca2e8875112e052c2de814d0171052e126858f0be205840718b4082670f54436945d026504be8c69189025e168c3c9414584a20b540fc8145067905261bd82f8828b1aec124413381d203ca097cb09274a2c0a090c3b52795045ea548b3b16aa2afc4f28b5e815b1af434980ad019206f2080cb1b16aa0f1c4c240f383962ab40a88b1c81d3161400340cb81960482072c5cd05e503161ec829a815b05340724061818a093a00ac5590029014e0da8662800f0bc400340278772255200cc5c30fad004600c802700222b7c08b8af127e223ec44b81d1141e25cc574401980a6009c074806100321f2c2df85d901e614245ab894f108202b2079c5d91436256c50e4019804e) (ReplayFast.packedGroup 6 0x26a139c4c11f6109c605a830884c70d042e5830884a716bc29a8b8b0025093697f93450575092635a8107024a5162118c63f020d089e087810d1db505a62548168818f07d496b81ee818303040638012844705440fa936b03dd087e1688f75097a3de2109c4a50426026a057c0af135d036e06d8a0a84070c3c04d41eb88fe026a0b4c1eb013504ae101809b813605a40958b2f03aa026a0e0c8872a0d04ae0958b4b0f92026a095c12b043e2aca095c1c1025643e210fc1cf013508762c48a5c8383074c04d41698f9e2d22095c86d231a286480b8b40824f0f5c18f4119888e204422240e5a342191c03685430962111a04cc1d101ca0fa416786f512ee046404c821d043e0574171837b02560b3c37a81270e0e148c371851f05820e6412c861f0dca05a48ed830f05a9049e09391f52699060e0e880e482330b3c05a852303a200040e5851f0292010c126824f04c6088c723886b03061b8430540998dea1192049c0930f96074401240938f9607bc1138251039a074447183e5038e0f0c12d87b7043e024c1ad811903ca134c82b86c9254a037c0dd4093843e09441f283c3038202640618092844f06840f781cd05fa096a0c5c1d1038d009607a81c701aa089c1858101017e0094396822104464cc40c54025844e02fc18581ef03ea25142c98024844f07340e380d504b603d40f7815104f60b0c42782dd06d2200c4c381f5120a037442f81a108220cec1f3886904160eec3db81f88363047c06f81b1031607b4108420da02e06ea0a9c1890ed20bac9628152838703d410681a081f70ee41df8204817f0a6c3e880fb01aa02fc080c151076a07d205fc0fb01aa054407d829b0202089406a80e903860b1c16581a103ea03d433b823310da1d448c681f5059606ec80b825b14de02fa0e1c0fb0536040406a82c70212089435d81c305121acc1138ff710260e0488190fb09860c6a0e1c6bb07962064a1481c3027e0a1c90a825304e2507c02588e5058e1c1c1c090ff220643ec25e831a83870b1c35d8ff7009209cc9a782070492182430287c302d61dd41c09015221243ec88385410385089e1c08f6a844b1f4406a81f9016e078a107c225016e089a080c0fb053604043e8920482031f0c06a87d104620b1c08086c1070621b48c481bb050607ba080c2bd058e04041fc886d231203d40f7875b041d09ee07a875b03dd070e0e1827a84631f440fa4101820207d2107c7b30bc206ea07bc10901ed02fe08481bb017e1f1c0f740fb853602d40e340f786420cf410740e3839a07d42688361053603dc06a80fb083210943b081510ece1db437080f7061617b41f780e305960054118834921fa157c82940e383f2038c1c1886f11e624040f181df020e1a1c2c3809a86c303dc0e3435f859647c2141ca5d0f8e0a0a1a3c73116cd0d062e580b485ff0fa434e4267a31a107a05bc15106be099c1a081f501d207b41dd8845108602dc42c886f03be14fc1a382fe86bf0d040fa80e903da0eec133884510862164437835e816f210c437884510b20d040fa80e903da0eec05b835f86020d1e1c686ec816f042425c825f01a602dc07481ed04be0d1a133c109068207d407481ed077612e412f80d3016e099c1c78391084221bc42b82ff100e14fc0ef834792963d5c3c487091ebd0d060fa8341068b0dc4074434181aa054219ec1c7016e078a19acb1f0eb62cf2199c32116610caea3d8a24864b233c027919282f305e40cd83e1030505e61eb83d302f10c8605b81f8863f0edc46942e98a7a0ba218dc243035e3a641404315a83e2a3a11fc0451c1508ce1da845d282e2602118d1f9052e1f0205dc0bb1dd63f141188fb6817702ec77282331dc502ee11f80ba83d707ac243848508da3caa0f5c1eb091611d48b3431196f62f7c603841d18190c36871823302c10c1e1ca916e83d307a44e442e58c020c94321830685a344bc89f84bf1ef90b260e981cb0592068412d81bb05a207d405a899905350ad615a819b07be093a169c37b28710a9e1d6841484eb4efc22291a11291080e786848108ea442a0fcc2031552073c0fc420383f20a9c507827515e61f341698ae307aa080c1ff427583f2075457185e5054e283c561837704e90b4e0fc87cd0f8a526457142a783a607e213ac6ff15d1080e436918d202e2ba2023c04716ad07f61d5802b0639070e3ad8274817f02fc15341c187860b4c85d401186ee0c2c0e583e9059e0d8c00884190dc2010c101897703fa0b8c20685df131607fc0ae8913231a07140e180d902da1dfc9b38399075a475c19a401186ee072c1f4836305ca0b8c0e081fd2196004448981fe861707d4172830981aa071a183c04f08950c161b7827c800b00141dc93b686070ddc0ff42fd883a06ea17cc1a105e726640dd42ef833647f40d942ed893a011422442298cea08a20b7c26502dd0b3623e82cc85d311fc43c91d3052500160028eca85cb00143a940a9800a02a205ac00501690b860028caa85bf001423742d5800a151a166c0050a290b1e0028c8c85870014a2742bd800a4f9215ac0051c190ac60028e32854f001453b429d800a30f214dc00516e10a660028d0c852700142c8428b800a144a141c00518d10a060028cbe84fb001465b427b800a331213ac0051a5d09b60028b6a84d3001468b4263800a338a12dc0051579)) (q (ReplayFast.packedGroup 6 0x1f3c189862a82ef02c484686650e2e18ec00d80911dde123c843803100aa034429b8293115222b48ef87fd06c217fc3178109211e0c24354862a8163024433c878f0f06421484a818101621e3c842818100aa05dc246908705d206120bbc78921261e0c84a878f210a060414790390ce21c5c33c805501223bbc0c692ed0c8e40040168147011e1fcc3fc931d115605dc14983290a6e3f343a287c501a1060604881291ddd04ee16e908d063e04ea0b9c4bd0df6423a09ac48f025301b484440fb88c24252062c09100da3bba048c091018a127409440c58122031424b8128818b42240488173094204d404881732112421c07d8003033a40e4492888d115603140bcc53d052503ee07d80912586422424b819a82e7024424f812982524232048c09121120bf484682ed02771c1c0014091a116199c338908d0f06425202ac055012104a63c780fb8352421202ac31b00aa125c961908880ab015484a8fb50f0e06bc81c405586360244777806d2112123c02a908681230c6c846878301224252058d34b11c9024605890390abe4224338908d0ab21e243c7909325be4214907854921220ca41bd90730ca206a4048806511ca423c10c8625233a23341b340c583464002058c19d018a3bba02ac09b0926000c01886650ab24d148f68fad00aa043c2ff82ab0fee423c45186e901620a2a062c06d21120314462406d80da0c3a062c06d08c24222036c12900da03142af80fb207103162268081027603140a7c5f702d103160368129018a03ee8fc9073046a06ba062c13b02521134062909303aa074c0f885e70f9e4e7c3d840c5818a1e3484240c580ba0694800853f052605e4453406d80da03140d29084818b03143c69092818b03ec843806d018a40e42af813b025201742268081108e37f43238717029e4d0c2a584990cca42140e987b10e96073c00188e702e61f141e49073135a3f341a8810f1f5901b606290390abe04ec2fb806c818b06040cb806d80ba4004016808f018a01b4849878d035d031602e9001005a023c3f9923f000604a404090390356157c8be834120e613a47028fac80db04a404085f901f6421c036844d02d21fcc8ce805d018a4c1c2ac8173027506be0cf9084818b0ca41aa80c482e71fcc91f81730ab21f2479d418181f6421c24c85f7211a06043c79084830304ec2af819f207104ee09480fb210e0174040813b210a060424c819b8f1e42320c0c44d02d218f40b9888d11560a4c3c6853701a2424a09dc05d01f6421c094813b2126060429f8185834a40020c0c2930f12229c8468179a47e05ce1ad81358cb204d209dc64701a214dc14988a7247e0d6c3298659211a04d6377909081a31c5c06891e28253017422690950aba49a444688910f0e1e0445587fd210a424c1498537025204d4234897c826b042405a85ff0e9200b41899000825342542ae8787210a113423481d312f903ee22680810846129c38384a281a309c43a540c5a4e241ca058c4eb212102a63e581ee80f307bc4d581ba804345a4175915a800b02d414d82cf03420b2416b8005039603ec9aa88fd0fde23c48c6829123ba0b02002c1df03960b2416b80a9016a008407482cf000a01e406280b1040a0a7418182152932512410840c582f21fb415a40798486222c0d7825509120ddca248298800b0b2416b802101d20b3c002807902f207e40588243030209a444588c2816302d414d88b311fa1fbc06881f4800b02fc0d980fb1c8e05cc0fc86a3000a07d203cc13b0152059c16480e906f63d34054837b00ea059c16782c90e8601e429186a702520614a05884d0872187c00980c5026a02c2062c5a9096a07a203cc74307da0b8c03c819b0dca003c00681fb13921db4341845f018907ee3cd85ad0766116c12e860f0d060316386821280f31d0c1f682e3062e03143dd835926ce515c03c92010e1a05a2062c9c91e421db43418ee70e1a43144868212804304ec16480a905ae0b3c3818709016a1f543bd802102ce147c0628169035647dc46285e9019503161b1837b017e068407d82b5049e03140fd424f84b651240dd41b385620c140fd419b85c6213499e92b882e70ad40de8243050206bc12a82690bbe05cc7ca845c818b081413e824f033606cc07580c510a220a4177430585620c121bfc1b7036a10221bac3d512fe2d64a3d8b5e86d70dac59992e316790dae4f7918d105a405c5b043698b8e504a1a1c34305da0bac8ae4343a2ae0b1c8b5408d8b8e023203bc07705da0d0a106c20d04b50d9e231867c8527118c149428b88c60a2a1b0c46308590d6e23184528683118c227409b8902026a043c08701350cf6281809a8677163404d431f890e026a18dc58701350c3e23a809a85fb11cc04d42ed88da026a175c46701350b76245809a85ab121404d42cd8cf6026a126d20704990a9e1d782a6855700c4166404387ee010a131c263055507f61ce81fc855318f41764141824a0aa2030c63d0281009e01380608247048c50642c788f2026a161c5c303bd0b06177824e857b0a6c0d082f304b50aee962852d1515032e2968a05258a05f4065414f894e05a428b842881bb03740a78b7681bb037406f8be2850f500c2dc42838a723b04270857709622f22113c5690ade1352099d0ff02663c22085c10b044e375c79f427b84fe501a0c6c18d0956) (q (ReplayFast.packedGroup 6 0x1aac011898d0dde1bdc14b93fd040e1c12011c03101ea071c06a8151004a07d403c81a107a603a41b887c305361b5c0ef88bf04da22f434b80c9070621cc40593b101b21824302807b016e08ac05981130046021a018c0430062068400881f9059601b2021c02503ea071c06a81510fa621b48c6820c806306ec01281f5038e03540a887d310da212c8c680e1041a03a401281f5038e0a4419480d50202265c0e1829e8023010c0a883090086054401880f50396096c1bd8005004a09c400881ef053607d487c886d05460be2008c02503ea010c0a8803101ea0c2403a81a106f6072c12d83d5083209b400283b70dc2004404c919f220a43fc27581ba80eb072c12d802503ea010c0a8827105e60a6a021c075006203d401281f50086068420c807904b602bc06081c680f34ec43e180e2808700940fa83d300ea00c407a8043038e01e412d80c1935206ea03cc03101ea01d401281f507a6010c12583b704be4ec418580d907fa0a8443786c90cd61f0c136829b0b020bd406481df0d2e1a1c18d404385e200940fa80b500860a6c47782c312e901d601281f5068a00c407a802503ea0bc403c8043031202d414d800503de0f5c1db83fd024e21b443781e3231a4624479851f1202077c0e5852d00ea096c41681bb02964f9c401896901b21b243a881a10c4e030203cc02503ea071c0f783d7006203d41db830b26d60fec136886f10e6210c42b880b01da064c7d085eb01b206ec03c85e11b1206849fd81e30ea203a496281ed03be51ec398829b13420c0435c80b305b61a2c2bb85790a7224f485640ed804a075a057c2f1030500c619480bf004a07d41b680af04b600c40e383d1076e17f4a3d886d10de077c8c6918911e632949dc88b304da07bc0f185e902e206ec2f189990c2a07140d0816d01b21b840ad939e815f00c40e581c6806303540a8802503ea0d9401281f50e5a03b2012c18b021200943e8829b0822024c0fc80e903a20df4184815103da02bc018820924aa4b4439a855303bd01ee03d8929084902de054831a806300c4910908325a24fdc78a8241223d02be0f68030815302dc29080930a46071c28c8225016e14840498523038e14642088309039a03dc06984f901523dcc170894b006206c408f88490f9602ba054c5190a42148c0e380f7061202dc20884f925a200c40d8811f109202a205bc5210a32078c2918521027607d40d483630612071c05b80e903f206ec0a88115016604bc0d0812110da463444c820d09fe07bc09a870d0ea208cc07a93b103ce1db43b793fd05124d144ef412f8a42148c0e383090a3204ec0fa80b703f2045405981510d660a6c7238d39271221ba08ac151037603a427c8163034204bc08a413b8a4207d4290851903c6148429181c701d20c24080815106e204ec12d8267041904ee29085190a46071c09d830902a2050c05f80f51c8e27c20a1c0e902a20dc407b80b302861c3409a81e722060a242618ff721f5050e0a88371037604040f783d707f221b444c84ff03421acc064829a827714842918309038e14640a18173027606f405b81fe82e7081405b82428277148429183090a32071c0a1820f01a60dc409d41438a42148c18481c70a3203a40a181f50376078c0a881a102c7366c70081208287148c29080e90612071c27c8143022b0454404880b231a21cc16581f502a20834210806d07ae07ba0a1c5230a4203a418481c7025f0b2c12880d90efe04040fa81bb02a207bc06f83710bc2096c09786c9018d04ee3868f6a826b1bd46cf412f87de0d7a094c5432919044604e8097080d03ee8fc819481a34d8461740c5818a3fbc1768fec818b0b5417e8fea8163464ca7089a4804b1f2c01240af84421cb40bd40918b8e14b49cf80af0b7101b612887c30efe038c88d405d82a2058c07a405b80b60c7c1638f0a80b73c3c04d910c80ab1d3c0a181c680630244777813b00620244777805900b6017481c9073211201548429217211a1e0c07d405581223bbc02d907300ba422433a805920721e343c39093069a4252018c0911dde02c48468031026a421a018c423018a0344058908d00aa0244777806d006242244be8493025209bc4f486fb09b5031606280d1212a1e1c84280b1211a0244777806d2112123c2499087000604a40b984570062071c088810f1eae3eb437d8fc1034a423ca30812f200100c6058908d01223bbc0369089091e421c01880c501a242543c090930f0e421402a8109016a17fc3fc88ab052605e429b9393200105ce02a817304d1031606890950162423402a80911dde031429b8293114e22b491f87fd24d242242479087006204a42ff891f021225f2062c0b1211a034484a8781212618ec3c39085018a422424790870252069481c90950f02424c02a8dfd200205e42fa85f303a622a44be921b04de4cdc38c857a8253034484a8787035d03460488eef025205dc058908d00aa0244777848f210e00c449b808f21261fe431d88ab052614dc3d887cf01a105de058908d0cca024477788471bfa0614842878d046a424c839863b0e2e006c0c0848f0aae515c0bb8353069e109c3e782a522c60934315831906d106160488eef025202c4846805501223bbc2479087030a424c47a853b110222ac1494185816242342478177030a066e3e787b0830b1f242e38f3b2826) (ReplayFast.packedGroup 6 0x1c054806100820b8c0f08e67074a1b9c34885f5034623740b440618bce14b42e384350dcd01060c4835d07461d24020801f8f92001c0ea80a9146a007a020c7710f92179c2b386e70bea10d200fc0070faa179c0c4807506ba0e8c3b884ef0b3e16bc29a95130b62007c0d58409016e074c02681cf0082016c08180611fc502de34086fb0dde00740a040758bce515c03a95130af2167c2d785b123ce007c0d5404d8faa179c0a98007015206246968ff7009a232405b94570941013602681b8816f3fdc0c48007015209ec9d082011192081c30386e70e1e09e426f809f839e001c0548157013e040c46785590346010403c80b522e64a340868a1b13da12fc2759164816b3fcc7f482e91f3901e6899914705d24092023c04701b6261c8b9810d28a5016e03c817502c1009688f878f220d001e00285f7000d00464679193064a179c000801080430514503802507721cb407340078312001c2bc802102d21c243b886830c7a016a049c31f05da0b1c791408181fa01563e78004804f44e41549128804300140d480810312001c14a8021039e544c27781d301820754013820b00de028411f83430f9e03f4503903d059a0ddc1224027865e009c1a180418f9e29ac0a280fd140e40f41bb886d12fe259c0208d28804f46e41548063008a03547fb80c501424efc29c94f7004e0154030c0dd141901561f482cb1325009e09882cb004e0b340b08a6b028a1cac52d40078312001c0d4893e800f00140c492c7000e0d741bd8055031a06941be8021039e179c0e98577123e3fdc963835d06c61f243e780610c0a19b4224844324be012c8e2853900921c0c35e826b0e9e07e41888a29148a235451d4061923e3fdc963835d06c60c9c904800d023211249df85390c0e53dc03082cb009209ac188842f07062a9c436886f231a23cc47b91fd185a03e461340618e1e0bfc3734055a5e202ca003d2c70ee215b42b38327241201840034011a09e111c0088544800f02fc0c680070ede000402a81d30126135c40c40938ede001c02a81d3031a024c3a780b506f628347fb8704816b3bf40798754812702fc000876f000e01542fa85b903aa074c00b87710ea21f3c37b87030126063400380210e66062416c884d07d20b1423881e1084e0d5c0088363016a29ac1b58144816b09ac5658a0d070621b405a897f154d02d65bf882d185d024e0ea81d3031a001c3b8876f0042062416580b5078e09dc1978363050a024a05ac0210e66062405a82e306f602dc0e040b59fee0c1c14683a7054e0d5c1158363012701241358311070621b48c68a0d01ba3fc419e80dd01a22dfa024ca0714d603f421780490175015604980b508220152030c567000e1dc490483270ada1dbc963870900c20154049c0b503a2024ca7b40b58faa02d40eb40618bea000401087090df6018400694c100b501860c48551119e0694030863d0746135c14140218312000400285e70bee008448f80b7273e1da43b892db2412003406387cf2719031e0c680e5017f02fc75482dd1ab502fe18f82d51abd008600287cf000a17dc06485e7039e00040c4874928fa031c0d1908b017e13bc2bc839b078e16bc29993530f6204a40108a152372031406c833b1572037c5ac40d9943607e4351833b1539031e3a4837b000a17dc0c481ab2652063406387b10af1035602282748193074c00240c7a58e066c1ae40c186f6074c0d1881506460e5441881e0817f0dec17180b703120b4c95c81d310620d743e79472816f179c1bd818902ce4e7c49f82d281671c2402d40af950217f453c403789c214e426f826f096200dc27740ad86422d3204cc7931611022e3e48004810f0754002407b8bba0f5c8c293cc80f30c348514075a8ae08b2036d2b1011d01762e4887c8043008416382ed22a5014e13281f88093022c491947b14b62ae2021c0431e4a0c3c8a7404381360bac79440318bee0632012c3471635008e2f3855712a213ba00ac2d104e6087a008c607087a12da003c8eb1f4100160218023002a00440fc8005081a00940fa80b5057900160218007004a008c12d81bb002a001400881f903de00c43bd81488087054401281f5068a054401281f5002a010c0d0802304b60f540dd80b505360ee4a2440438046096c01281f5002a02d414d801103f202b472385fa800f00940fa8015016a0a6c07a81bb0046096c2f18007128a07ba003c0e9004a07d4011825b07aa005405a829b002207e400381a1015a10340648150800f00940fa802304b60f5400a80b505360ee407a836d07f621b48c6886503be010c0dd80eb11fe06fc3a8800704d9010e00a80b5004a07d414d83b901ea0db40dd802304b6178c0bf4031883a0682011c1cb002b00940118031038e0a6c0f780d50202054400881f903ea06ec10e85e10342010c07a805d06ca1f4c13693fb018e21b443787510d924634479820d12020fbc2f581df002a082c962816d0671010e01181ef037617840128031053607d41eb81c701aa04040a8830b0446508ca3d93fb04da21b40ef8751231a4fcc1064031804607bc01281c701aa04040a8801103f207d43d081bb0bc202fc1859423018e21b436486d1231a0684106825100a61acc165813f00921832011c0ed004a07d40e380d502a203a401880f5276200440fc807903420f4c3e1829b0192)))) (q (q (ReplayFast.packedGroup 6 0xdcc1cb4035806a072419e8da680c3282c509824700c219bc05740618a5a038c436918d105a0262015c0e301ea03ac0cb81670c564b12008c01101ea068c0c64011802214b4012808b00aa0184015819d01610186071819f258a19c47e6837b252100ae00886470a9614b401280e101c606ac0c3817d0ae20184015922500a2032c0db808d0b72115425a801b0e76081a030c52d004a00442a581ab0ae2061c32380e10042038c03081fd0e76032c03a843908aa26dc00d81b7086a007203ac0e1011a02fc00781f280c314b4008854b0356038c0c4802512a23b9c0c3805508b2018421c920880c3152c0d5818901c6032407080d500aa2834323874701de061c4db928b0d4a2b2c90580ab012e042a008c52d004a038c064802101d603a407980f9034a068c0cb92c50ce2004408a8001017e4b1c19384d7013e01267738a0d0092042a008c0e9034614b4012806103b2115c05f801080c303a40cb852d004a038c962867102be068c0d280f901e603ac02a80e10192005c0db9209086e049403a88dd096a02ac00d815300c2027c0ca86dc80c314b4085809f032a018204bc3730d9901867738049958e0dcc565403599b60dcc6544031818e06dc8de4025822206740b440218e061bec06280610346035c07a80550092035404380e70942022c01a86410c8a0c8c04b80310ea20084012409784c204f201ac6eb0116033c04e8697006a068c07a812501e21d249d0809700361a3446e813c812f068c07a8749012e035404380c901c6156429981530b3616e48ec8751241604c401082bf141a037405a40f1811602740d180f501c603c4299859b0ed203ea078c0f50bb61d1407840fba6a61dd4191871f085651ca07ac52d0211039e0628061033a038c003808b21160ae2062c061033a015402480e3018a4b142bc86fb022d031606b940900c2067402a80490ce2044c062947d0f1a0d0a06bc061033a068c02a80490d2e038c022864301ce1bec38180350162136422585a70d7a13242bc871504924d4c3398323026203f401240b18226041407a40618092038c03080b10df605a405f80fb01c214b400084d501ae4b0207dd49f277e08fc000822681631bec030864300920354064869701c605a499c8457024a033c38180350462035c225852d0b72482c34684cd0e9e006c05881ab0aee059c3b480fb009a1b72058c52d01aa032407181970312118405889510c624d3c36e40d781c6003c11f8569050d018637d818c80931bec0d4819f024e0464071818d02d2190c22b812500920644083928b046101260d4819f024e04640c68643024a05a402a81a501aa021c06480e300920dec2ab806101a650d4363884d0aca0fd4346868f025203a4a4e844b24be0b1416c812080c3038c0f283c70a66047c17385771f9a03a417240498352067c0938119031a190c092816900aa06941b180d5010e032407183811fee054c04581e507ea006c06b80d3079a1a3c0748565025a112c92f870322fe1d3c0248a2700c220d48934127833e06940d480d50192001c37d80bf02d2063402a80e3024e038407a852d01d2046c56a86710e760de42a14127831a3d7405f816901c64efca4f921f0d7a132438182490cea497c090c74f00c2283208fc0e32945046613f9338818b046417680c4823344ac1759136822f19c4a3e813c8083302466e836f000e32d2002c041000900c6018800480130024002401f803e0012008c011000900de01b8004822b266c002405d80ba0012011c0230009044ea898004822313bc002408d811a0012084d2ef000902c6058800482034b2400240f9864a001207bc983000903d648f800481e7205c00240ed8cbe0012075c8cf000903a68c9800481cf4a0400240e5a5320012071c5e7000903862e3800481b31f1400240d5839e0012068c51d0009033e2fa8004818f172400240c5858e44a2060c5f7000901ee3ac807a8177199c08b409f800a171c407406b80d63f02048c4a7040501fe0a7800480eb00142f3809080c3063442688e4809b3fdc25d818c808314d427740318f9e06241ae857928ae272c3a4813c8013179c00381890d0209fc37d86ef001215e4137835d0aee515c299842713cd002637786fb000e062413f86810f9e073c3b487b10036007401884ef0b5e14d434a8d3b08120e9c1d0839904b206ac287946f001100c637d86ef003a02a40e987cf08ae123c82280ff035617d40ae918109760c54144874f03f229ac46f401f8312001c05487cf008200c45f681d5039e074c03081030e1e0b6400f8075013e06ac03f80bb009a05ac18389d081774b840f089d50c020c1a04fc0970922094c2774075803e1f3c0c48bed000e07540e980a90082018438782d90bea0d743b4832f0bce12840ab84df0ace068c153828d29f2013200fc7cf0312001c0ea81d301520104030870f05b2073c081835d0ee21da413c801f10a6006c2198b9302ae1d241718110803f1f3c0c4800703aa074c054804100c21c3c16c827900620d743b887690746033ca14801d0156006c03a94fd099e007c0b589fa80eb17d405487cf0942055c32688dd034607f43a4406183a60624003803106ba1dc43b4810703ca034c0304031813a08fc018406183120d749a987690ee2079408387c903aa4f8c2679321013d01060c4835d0ee21da419783a30f92) (q (ReplayFast.packedGroup 6 0x9c86e901f20be085c0ac814700ce4274194800ba616076c01c800a803b067406480030052001401a84090056044429985b30b6215e408981a9003a43640ac91e706a6095ca208789227500760ce80c9000600a401a849b00420014204802b022214cc2d985b10b5e167c2bc81130352068c2ac8653006e0564194801d162e1e248a09061204a24940339120803b479c12b83530ce6038c219814122c600748598789220d00de329849b0ab2412c80690db00ce24943c4888d21c64a7c58b8037261612e4053832905be4a242be40358056000c0ce80c90052044c15481a9000e056486c82fd21b900ae0ce80c9000600a408982a9035200d401d802b05da0bf407b402b807600d4330806903ba06740648003005204442cf8113055200142bc81a90346156424d840906b60084444888d11560a4c015803d20bd00ae2ac866100d20d6c44788d10936082c154878900562c5c362860100b6188c1b3402b80d212e4219805d014e00ac8b98fe309d20b7a01ec0a30552407c0a3853f0fba451c01c8b17006e01d484e403b806a1984034819d0192000c01481110b3e044c15481a30ab200ec24d835b00422234448929f107a1e343c7803d065a22d4985822f203240c48058b172a2e00da01ec02902260aa42bc803320dd00ee01a8003033a03240148113055201140d481a301aa156400382fd1852221c8d0832300763ff4821906f05ee08bca8d403b8646082c196803b045e016c17d900a80770cb49518a3f16f22ff406f8f9a806b000c0ce80c90052044c15480450352068c06a8559006a00ec0038c29110e4684191803d007e40ac857916d045e022201fc32d046e42d451f8b7917fa037c7cc403d9ff641a481f906b046e547201dc03500060674064802902260aa400281a309361024010803b0f1e41a201dc0a309360774088859f02260aa42ac8065065a1e3c81581472616206c3c687dd22da00e458b803700ea42ba01ac19d0192000c01485790226108c0d480270f1244ec019c647005701548f14029808a01c424880a0802b051c95f835a800706740d481a301aa03242ac802b002a001c2ab80030066406c82e90d700520cdc96d913480530194a4b909703b6051c03880a1007e3dd4014930b1036207c3ee883b014a3f749259125052244c432d821a8067021c0d180f5002a001c2ac833b0069000e064802b00e20054050803f000e155ca4b81a3006600ec0608002806b01041bb836d17fd000e0f582c701ea00840018035205900ee822802a806b0b1c29e82f7006a3d9c0b790ee806b08bc56940338056411400a81eb058e06a407b4015805601c40ce81a90346035404380c90ab2125c04e8495004200ec00a8035203a408425e80331f2e017c030811d04be407c31484bd04f2400c48e803d10fe221446b87e7261e48ec81191ff28d1017e0728f45021a286a019c06b0206039402f8f44802b00ec01584950042125c0d481a301aa021c064855900663f74035810301ca00547ba805f943604741658333015a25fc06d4033807606a40158497225a125401081a32036067482e8147225639941bf809d08aa0324071855900be00cc3c4878300f244d4067856711ba0254194818f026e102440d80a3006202ac3ee80151eea043448d409581163f32019d01b0ab200cc01c8f75212e018413c811c807700ac1bf809d092e11540ce81a30ab200ec04a878f1d1241940a3809721ca077419680652616206c3c6878722be4584067856711ba02643ee803300723e1485580ab0e5e4d3a04cc0cf0346028c204818f25c23f3406c80bc812f15640d1819d0056125c01d809506fe1e3c832814708aa01c40ca8329031e102405180971fce04dc02f881b0f1a457c3ec90ab03b600e43ee4097892e08a488740958f1e40a201dc02b034603d43c7803a80c3033406980ab020100ee2ac819d092e027424a8021006a0dfc0d18dd5205a40bc25e862f0f1a40c401d900b123a00f444287e70f0e40cc06788dd00c201543a4406185e24b840fb840904ca02ac7a4403b834615640ce8497013a125401080350f1a40c41bf8649269e1cbc6ea84550f1a1e1c8189033019e478c46e84b504c500d629e82e900760a4c45491df24360d8431186370c5e41b403090be805700ac01a80c10941018699b82f1040d00d60ce80050056102408885b30b5e167c2bc80e30cca02da015c19d000e00ac2bc866501c600d2015c0c100c20b54015406180c20bb4163915080c301848ac408d9572328c06f8a6880c30bac8b3402b85fa07ac8a7401b8036199c341802b0352068c999402b8c7a02ca00dc0e30056018400d86052666067c01a40758186213200dc08b00c200ac008801b18f60154030801101c615e42b9819f033a14cc38487450646221c095401b80aa4b8401080e30cfe0ae4092819f033a061c25180750ae64c942d9853302521bbc00d889f0d2901d6071856b0f620c8c30080312449018601580e3032e15e4332803581160ae2015c01106f600263848008802301540458011005600d4074806101da044c33281891f9901860718667091e001c7e682ba806b004402a802b0c7a1bbc384808b01aa14b407180c9034a068c0cb816702ca152c96281130ea219c49b8848f055e001c19380bb00c21d3c09984d7006a01d405c878d1b6901d64c3809515ea) (ReplayFast.packedGroup 5 0x26dc0928030800b02a40018169031a015407180050b5e16c42d985330ace04a409e4005800602a40c6804f032e05a422b933901aa032401080e3010e00140638433024a00c400980ff02ba06d426b8283009a015c0244005832e038c2bb800301520634043801100661d44027816908ae4ce406480210c02112c3038085004e022c00280290dce0acc15688ed0046007c0699429230e05aa00fc0030152063430080c900420a2400f4023815200840678003031a021c0088601006605a4064823b0106300446e833f0e9e286c26080228053022c00180a9031a021c008860102d2115c99c80d50192008438782b70596034c014823b0046014c02390c90f124302014c0c90152034c0438011003f048c0114005800a007a013c08b04c1008e05480871f0206a40b4818d00523b847c487831f22022c0158777004215c42b384571f1a3d4c02c855707023da4a4482390046009c91240238c4a3d84017808f256223441b3865500463da2015c1a91dc20ca41a5834906f63d4c7b48ff700b23a8411c8f61107600bc03640298f1202a47c081a902d24a340438d871b0a3b7c7c387811f16015404580c901aa033c0cf81a51ea23d2402c853f005a2ae4014855911ba115c149920b115a3d043fe810f0bfd00a63bb876106f6156c5358a07021e0cc200ec01d05ba026c743401d9abe07ac6aa4015802a45d416e8f30802b0b5418f8f368017024c021400587d21be40f0816a8007000c0ce80c90052044c00a80050812002c00e802b022214cc2d985b1055215e401a815923ce0d4c12b94410f1e1e348b640358f1e43a2013c84d0c02030c02e4015801600740158003033a03240148113055201140d18007110e46840ac907921d64134874900f047a0222005c01d0056000c0ce80c90052044c15480450352068c06a8027006a002c614888723420c8c17e8fc520fa43dc17b853f0119002e2ac81a3033a000c064802902260aa4015801d004e00d400581110a6615e4043878f20a2005432c927d21e9005600a836f07d500d63c790108017009c00e802b033a03240018029022214cc2cf8113055200142bc81a903461564003832f0ee2126c2048021014600d495c9443001640447ff9013047a020201ac64b109a1804061828280170cbc19492b928861e3c0054027803a067406480030052044429985b30b6215e408982a9000a01140d1821700de05648f3835300260ca412b80a328821e3c2ac800b0f1a40c2005c00b0f1a430a005c00b0f1a41ba005c067028e002a00ac067002900760ce80c9000600a400280350812028c01581110b66044c1548579084606a40d18559003a))) (q (ReplayFast.packedGroup 4 0x11140069209000a00247d1806300fd00260608009000a001c0078003001605549be8087003651bc1c081aa801f000c0c6400981ea059c070852d0a9a001400380e300120aec31587170cca1f0c3ba400981c214b42a680f5000a001c071800f0012000c3cc87c3003a16e40cb8bd304dd003e07a811303320242004c0f502ce0384296854d08b2001400380e32116482400e818d002e061c50280d102364a4c46c88dc800b021c05480050022035400480550116003c5588b3516762ccc06f8b3d130e069c19a882506f623cc4808b0c801f02a402a80d5000a021c00880090116003c1b18374801f0d8c55c8abf15820f5ca3d40098116021c054800500220d8c06a80c900aa289c50b83d7001228f455c400987c6008a002c0d5019202a402a8087000a19fc008808b00121c2400f8019001e285c36c80238656287a00fc0c901aa004400c8003003e0ddc0718133027206b403984570571007e5588b3d1666037c19a89868033283400c8c0d16f6301c9728bf880331b6456c801915a5003e1bb836f14d9001600180a900aa038c0b4818d000a06ac2b8801f004e008c21c8051001e04f43a492ab0e8a0c7430b839b096e033c38c4027815205a42b8818d0c8e04f2011c0a9010e0044225401f8152000c0b485692672063407181910866) (q (ReplayFast.packedGroup 3 0x60718005000e002400580c701a2022c06a8087000600040088887001e0034487804b0996030ca608449152201fc009807d04c2015400b826b0f02005200bc0c9003100360078009000a002c06880870022221c00180550042022c063887d0a720a2400b8709001a01fc00d9209033e045a007c009000a002c06880870022000c06380550042022c007887d0a72005c006801b033e00740aa811724110076002800b01a200840048003010e00440078539110e0094384807703f1006e071814c802f001c0718449136e09842bb400f8192012ca7b94c108924c3403f400b80120014005808701820042005c4430c0a) (ReplayFast.packedGroup 2 0x45800501aa021c5588087167a021c00080030eb24b8c599400580aa000400293cf0eb2242c9fc87ef11750016002800100062b6c1bb897f16c1001600080d50ffe01ec56040018002021c06481f0800703240438a170116289c0018a0d0772230a001c0551449)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36555 : (runProg 6 (evenMask 217) (s36555,get4 s36555 0) p36555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h60 h64 h76 h78 h80 h84 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s36555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R Z7203 u24 24),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4652,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5358 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2498 49),Z6358,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z141,Z3637,Z7498,Z141⟩,⟨Z1139,Z4858,Z1139,Z1139⟩,⟨(R u44 Z1833 44),(R Z5565 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2666 120),Z6536,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R Z7637 u24 24),(R Z349 u103 103)⟩,⟨Z1329,(R (R Z5108 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2035,Z5772,Z2035,Z2035⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6808,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4190 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5203 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6068,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6989,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,Z7243,(R u65 Z29 65)⟩,⟨Z981,(R (R Z4762 u14 14) u78 78),Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3690,Z7518,(R Z190 u84 84)⟩,⟨(R Z1172 u24 24),Z4893,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),Z5623,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2753,Z6586,Z2753,Z2753⟩⟩,⟨⟨Z383,(R Z4018 u103 103),(R Z7676 u24 24),Z383⟩,⟨Z1356,(R (R Z5129 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u120 Z2073 120),(R Z5826 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,Z6836,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z599 76),(R Z4288 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1490 93),Z5245,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z7056 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,Z7312,(R u65 Z63 65)⟩,⟨Z1009,(R Z4789 u84 84),Z1009,Z1009⟩,⟨Z1758,Z5433,Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R Z6452 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3764,Z7553,Z277⟩,⟨Z1198,(R (R Z5072 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1940,(R Z5681 u103 103),Z1940,Z1940⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4143 u14 14) u78 78),Z7709,(R u80 Z399 80)⟩,⟨Z1390,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1390,Z1390⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨Z2991,Z6895,Z2991,Z2991⟩⟩,⟨⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5283,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6184,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,Z7098,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7350,(R u1 Z100 1)⟩,⟨Z1101,Z4824,Z1101,Z1101⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6488 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z310,Z3823,Z7584,Z310⟩,⟨(R u29 Z1261 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1974,Z5737,Z1974,Z1974⟩,⟨(R u120 Z2822 120),Z6728,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z495,(R (R Z4163 u14 14) u78 78),Z7757,Z495⟩,⟨Z1412,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z6008,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3015,Z6956,Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4546,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5330 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),Z6238,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3324,Z7122,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,Z7207,(R u1 Z11 1)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5366 u84 84),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3644,(R Z7503 u24 24),(R Z162 u12 12)⟩,⟨Z1144,Z4863,Z1144,Z1144⟩,⟨Z1837,Z5591,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z6548,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z3885,(R Z7641 u24 24),Z353⟩,⟨Z1341,(R (R Z5114 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2045,(R Z5789 u103 103),Z2045,Z2045⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6818 u24 24),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u76 Z548 76),Z4234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1471 29),Z5217,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2253 44),Z6082,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7024,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7251,Z35⟩,⟨(R Z985 u84 84),(R Z4768 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1734,(R (R Z5391 u84 84) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,Z7523,(R u65 Z226 65)⟩,⟨Z1179,(R (R Z5058 u14 14) u78 78),Z1179,Z1179⟩,⟨(R Z1869 u108 108),(R Z5631 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2762 120),Z6606,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4123 u14 14) u78 78),Z7688,(R u80 Z387 80)⟩,⟨Z1360,(R (R Z5133 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z5837 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6848,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4311 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1494 93),Z5257,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3195 128),Z7066,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R Z7320 u24 24),(R u65 Z67 65)⟩,⟨Z1042,(R Z4793 u84 84),Z1042,Z1042⟩,⟨Z1762,Z5449,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z6460 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3773,Z7561,Z289⟩,⟨Z1230,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1230,Z1230⟩,⟨Z1956,(R Z5709 u103 103),Z1956,Z1956⟩,⟨Z2787,Z6681,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4150 u14 14) u78 78),Z7721,(R u1 Z421 1)⟩,⟨Z1395,(R (R Z5155 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨(R Z2995 u124 124),Z6911,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z776,Z4444,Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5291 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7105,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7364,(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),Z4831,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6500,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3860,Z7599,Z318⟩,⟨(R u93 Z1292 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,(R Z5753 u103 103),Z1984,Z1984⟩,⟨(R u120 Z2867 120),Z6737,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z505,(R (R Z4167 u14 14) u78 78),Z7771,Z505⟩,⟨(R u60 Z1417 60),(R (R Z5177 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3041,Z6968,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4557 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5338 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),(R Z6248 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z7134,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7221,(R u65 Z21 65)⟩,⟨Z953,(R (R Z4754 u14 14) u78 78),Z953,Z953⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5374 u84 84) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3651,(R Z7508 u24 24),(R Z166 u12 12)⟩,⟨Z1148,Z4874,Z1148,Z1148⟩,⟨Z1848,(R Z5600 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6560,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R (R Z3979 u14 14) u78 78),(R Z7652 u24 24),Z366⟩,⟨Z1348,(R (R Z5118 u14 14) u78 78),Z1348,Z1348⟩,⟨(R Z2054 u56 56),Z5797,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u49 Z2895 49),(R Z6823 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R Z4258 u84 84),Z556,Z556⟩,⟨(R u29 Z1477 29),Z5226,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6092,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7034,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7280,(R u1 Z39 1)⟩,⟨Z992,(R Z4776 u103 103),Z992,Z992⟩,⟨Z1749,(R Z5397 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3738,Z7535,Z244⟩,⟨Z1186,(R (R Z5062 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5653,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨Z391,(R (R Z4130 u14 14) u78 78),Z7693,Z391⟩,⟨Z1370,(R (R Z5139 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u109 Z2116 109),Z5852,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),Z6861,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4326,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),Z5267,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,Z7085,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7326,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4806,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨(R u49 Z2576 49),(R Z6472 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3799,(R Z7570 u24 24),Z296⟩,⟨Z1241,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1241,Z1241⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨Z2807,Z6692,Z2807,Z2807⟩⟩,⟨⟨Z459,(R (R Z4154 u14 14) u78 78),Z7735,Z459⟩,⟨Z1402,(R (R Z5159 u14 14) u78 78),Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z5986,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6926,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4482 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1554 29),Z5306,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6204,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7110 u24 24),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7390,(R u65 Z118 65)⟩,⟨Z1122,(R Z4841 u103 103),Z1122,Z1122⟩,⟨Z1825,Z5545,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6512,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z323,Z3873,Z7608,Z323⟩,⟨Z1307,(R (R Z5100 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1996,Z5759,Z1996,Z1996⟩,⟨(R u120 Z2872 120),Z6795,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z525,(R (R Z4171 u14 14) u78 78),Z7804,Z525⟩,⟨Z1424,(R (R Z5185 u14 14) u78 78),Z1424,Z1424⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨Z3045,(R Z6978 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z901,(R Z4592 u103 103),Z901,Z901⟩,⟨(R u93 Z1594 93),(R Z5342 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6272,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,Z7149,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R Z7232 u24 24),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4758 u14 14) u78 78),Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5381 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6392,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3680,Z7513,(R u76 Z178 76)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨Z2742,Z6578,Z2742,Z2742⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4012,(R Z7662 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1352,(R (R Z5122 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u120 Z2068 120),Z5810,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2927 113),Z6830,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4278 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1486 93),Z5234,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7044,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7308 u24 24),(R u1 Z43 1)⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨Z1753,(R Z5411 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z266,Z3759,Z7542,Z266⟩,⟨Z1193,(R (R Z5066 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1924,(R Z5664 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2774 120),Z6656,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z395,(R (R Z4137 u14 14) u78 78),Z7699,Z395⟩,⟨Z1381,(R (R Z5143 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u44 Z2138 44),(R Z5907 u24 24),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2979,Z6876,Z2979,Z2979⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u29 Z1504 29),Z5275,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6172,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3242 128),Z7091,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R Z7335 u24 24),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5492,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6480 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3816,Z7579,Z300⟩,⟨(R Z1248 u84 84),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1969,(R Z5727 u103 103),Z1969,Z1969⟩,⟨(R u120 Z2815 120),(R Z6719 u24 24),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7742,(R Z483 u12 12)⟩,⟨Z1408,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1408,Z1408⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u60 Z3005 60),Z6948,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z830,Z4518,Z830,Z830⟩,⟨(R u29 Z1564 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6216,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R Z7115 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7492,(R u65 Z128 65)⟩,⟨Z1133,Z4848,Z1133,Z1133⟩,⟨(R u44 Z1829 44),(R Z5559 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2628,Z6520,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3877,Z7625,Z340⟩,⟨Z1322,(R (R Z5104 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2030,(R Z5766 u103 103),Z2030,Z2030⟩,⟨(R u120 Z2876 120),Z6801,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4184 u14 14) u78 78),Z7835,(R u76 Z539 76)⟩,⟨Z1440,(R Z5196 u84 84),Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z6060,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3049 u124 124),Z6984,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z926,(R Z4630 u103 103),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5352 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3355,(R Z7176 u24 24),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7204,(R u1 Z4 1)⟩,⟨(R Z931 u84 84),Z4670,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5362 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6360,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z148,Z3639,Z7499,Z148⟩,⟨Z1140,(R Z4860 u103 103),Z1140,Z1140⟩,⟨Z1834,Z5570,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),Z6538,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z3882,(R Z7638 u24 24),(R Z350 u103 103)⟩,⟨Z1330,(R (R Z5109 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2037,Z5774,Z2037,Z2037⟩,⟨(R u128 (R u120 Z2881 120) 128),Z6812,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R u76 Z545 76),Z4210,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1468 29),(R Z5207 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2247 44),Z6072,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6992,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7244,(R u65 Z30 65)⟩,⟨Z982,(R (R Z4763 u14 14) u78 78),Z982,Z982⟩,⟨Z1712,(R Z5388 u84 84),Z1712,Z1712⟩,⟨Z2522,Z6408,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3691,Z7519,Z194⟩,⟨(R Z1173 u24 24),Z4897,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1866 u108 108),(R Z5625 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2754,Z6588,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z384 80),(R Z4020 u103 103),(R Z7679 u24 24),(R u80 Z384 80)⟩,⟨Z1357,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1357,Z1357⟩,⟨(R u120 Z2075 120),(R Z5827 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4292 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1491 93),Z5246,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),Z7057,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z7314,(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),(R Z4790 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1759,Z5436,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R Z6454 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3765,Z7554,Z283⟩,⟨Z1199,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1199,Z1199⟩,⟨Z1943,(R Z5682 u103 103),Z1943,Z1943⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨Z402,(R (R Z4146 u14 14) u78 78),Z7710,Z402⟩,⟨Z1391,(R (R Z5150 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2170,Z5968,Z2170,Z2170⟩,⟨Z2992,(R Z6905 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R Z747 u16 16),Z4418,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5285 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z6186 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7099,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z7351,(R u1 Z101 1)⟩,⟨Z1102,Z4825,Z1102,Z1102⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6494,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z3825,Z7585,Z314⟩,⟨(R u93 Z1281 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨Z2828,Z6734,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4164 u14 14) u78 78),Z7761,(R u76 Z499 76)⟩,⟨Z1413,(R (R Z5172 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨Z3018,(R Z6959 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z6242,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,Z7125,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z7209,(R u1 Z18 1)⟩,⟨Z936,(R (R Z4751 u14 14) u78 78),Z936,Z936⟩,⟨(R u80 Z1649 80),(R Z5368 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3645,(R Z7504 u24 24),(R Z163 u12 12)⟩,⟨Z1145,Z4867,Z1145,Z1145⟩,⟨(R u44 Z1838 44),Z5592,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),Z6550,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3886,(R Z7643 u24 24),Z354⟩,⟨Z1342,(R (R Z5115 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2048,(R Z5790 u103 103),Z2048,Z2048⟩,⟨(R u120 Z2885 120),(R Z6819 u24 24),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z550,Z4236,Z550,Z550⟩,⟨(R u29 Z1472 29),Z5222,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6084,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z3067 60),Z7025,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7259,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z4771,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1735,(R (R Z5392 u84 84) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,Z7525,(R u65 Z227 65)⟩,⟨Z1180,(R (R Z5059 u14 14) u78 78),Z1180,Z1180⟩,⟨(R Z1870 u108 108),Z5633,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2763 120),Z6608,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4124 u14 14) u78 78),Z7689,(R u80 Z388 80)⟩,⟨Z1362,(R (R Z5136 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2107,Z5841,Z2107,Z2107⟩,⟨(R u60 Z2958 60),Z6850,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4314,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5260 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3197 128),Z7082,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7321,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R Z4794 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6462 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3774,Z7562,Z292⟩,⟨(R u120 Z1231 120),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2802,Z6682,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4151 u14 14) u78 78),Z7725,(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5156 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z6918,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4450,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1535 93),Z5296,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6196,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7107 u24 24),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7367,(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),Z4836,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6502,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3861,Z7602,Z320⟩,⟨(R u93 Z1293 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z5754,Z1987,Z1987⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6742,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4168 u14 14) u78 78),Z7773,(R Z510 u78 78)⟩,⟨Z1418,(R (R Z5178 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨Z3042,(R Z6971 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z883,(R Z4560 u103 103),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5339 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6250,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z7137,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7224,(R u65 Z22 65)⟩,⟨Z957,(R (R Z4755 u14 14) u78 78),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5375 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3672,(R Z7509 u24 24),(R Z167 u12 12)⟩,⟨Z1160,Z4875,Z1160,Z1160⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z3980 u14 14) u78 78),(R Z7654 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1349,Z1349⟩,⟨(R Z2055 u56 56),Z5800,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u49 Z2907 49),(R Z6825 u24 24),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z557,(R Z4262 u84 84),Z557,Z557⟩,⟨(R u29 Z1483 29),(R Z5227 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6096,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,Z7039,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7281,(R u1 Z40 1)⟩,⟨Z993,Z4777,Z993,Z993⟩,⟨Z1750,(R Z5401 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3739,Z7537,Z247⟩,⟨Z1187,(R (R Z5063 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u109 Z1906 109),(R Z5655 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6620,Z2770,Z2770⟩⟩,⟨⟨Z392,(R (R Z4134 u14 14) u78 78),Z7694,Z392⟩,⟨Z1376,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5856,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,Z6869,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5269 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z7086,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3543,(R Z7332 u24 24),Z87⟩,⟨(R u93 Z1076 93),Z4812,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5476,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z6474 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3800,(R Z7572 u24 24),(R Z297 u78 78)⟩,⟨(R u120 Z1242 120),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R Z2809 u56 56),Z6696,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4155 u14 14) u78 78),Z7736,(R (R Z480 u12 12) u14 14)⟩,⟨Z1404,(R (R Z5160 u14 14) u78 78),Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z5988,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3000 60),Z6929,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4490,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1555 29),Z5312,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7112 u24 24),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7489 u24 24),(R u65 Z125 65)⟩,⟨Z1127,Z4842,Z1127,Z1127⟩,⟨(R u44 Z1826 44),Z5550,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2616 113),Z6514,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3874,Z7618,Z329⟩,⟨Z1315,(R (R Z5101 u14 14) u78 78),Z1315,Z1315⟩,⟨Z1999,Z5760,Z1999,Z1999⟩,⟨(R u120 Z2873 120),Z6796,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z531,(R (R Z4172 u14 14) u78 78),Z7805,Z531⟩,⟨(R u60 Z1426 60),(R (R Z5186 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2236 u108 108),(R Z6054 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3046 u124 124),(R Z6979 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z906,Z4593,Z906,Z906⟩,⟨(R u93 Z1595 93),(R Z5345 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6274,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,Z7238,(R u65 Z26 65)⟩,⟨Z962,(R (R Z4759 u14 14) u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5382 u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6396,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3684,Z7514,Z180⟩,⟨(R Z1169 u24 24),(R Z4882 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1857,Z5611,Z1857,Z1857⟩,⟨Z2743,Z6580,Z2743,Z2743⟩⟩,⟨⟨Z380,Z4013,(R Z7663 u24 24),Z380⟩,⟨Z1353,(R (R Z5125 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2069,(R Z5817 u103 103),Z2069,Z2069⟩,⟨(R u113 Z2928 113),Z6831,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4280 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1487 93),(R Z5239 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R Z6122 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7047,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7309,(R u1 Z44 1)⟩,⟨Z1003,(R Z4785 u84 84),Z1003,Z1003⟩,⟨Z1754,(R Z5417 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6440,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3761,Z7543,(R Z269 u14 14)⟩,⟨Z1195,(R (R Z5067 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u120 Z2775 120),Z6660,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4138 u14 14) u78 78),Z7702,(R u80 Z396 80)⟩,⟨Z1382,(R (R Z5146 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u44 Z2150 44),Z5935,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2982,Z6887,Z2982,Z2982⟩⟩,⟨⟨Z741,Z4378,Z741,Z741⟩,⟨(R u29 Z1505 29),Z5276,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3243 128),Z7093,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7337 u24 24),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z4816,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1813 u103 103),Z5493,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6482 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z3818,Z7580,Z302⟩,⟨Z1254,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1254,Z1254⟩,⟨Z1971,(R Z5731 u103 103),Z1971,Z1971⟩,⟨(R u120 Z2817 120),Z6720,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7743,(R (R Z485 u12 12) u14 14)⟩,⟨Z1409,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2196 44),Z5998,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u60 Z3006 60),Z6950,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4522 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5322 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6220,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,(R Z7116 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7493,(R u65 Z129 65)⟩,⟨Z1134,Z4850,Z1134,Z1134⟩,⟨Z1830,(R Z5560 u103 103),Z1830,Z1830⟩,⟨(R u60 Z2648 60),Z6524,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z343,Z3878,(R Z7633 u24 24),Z343⟩,⟨Z1323,(R (R Z5105 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2031,(R Z5767 u103 103),Z2031,Z2031⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6803,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4186 u14 14) u78 78),Z7840,(R u76 Z541 76)⟩,⟨(R u76 Z1442 76),(R Z5197 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2240 u108 108),Z6062,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3050 u124 124),Z6986,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z927,(R Z4646 u103 103),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5353 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6352,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z7205,(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4674,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1639 128),(R Z5363 u84 84),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z154,Z3641,(R Z7501 u24 24),Z154⟩,⟨Z1142,Z4861,Z1142,Z1142⟩,⟨(R u44 Z1835 44),Z5579,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2681,Z6540,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u103 103),Z3883,(R Z7639 u24 24),(R Z351 u103 103)⟩,⟨Z1335,(R (R Z5110 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2039,Z5777,Z2039,Z2039⟩,⟨(R u120 Z2882 120),Z6813,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4222 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1469 29),Z5213,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6078,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3061 60),Z6995,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7245,(R u65 Z31 65)⟩,⟨(R Z983 u84 84),(R (R Z4766 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,(R Z5389 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3699,Z7520,(R u1 Z195 1)⟩,⟨Z1175,Z4903,Z1175,Z1175⟩,⟨Z1867,(R Z5626 u103 103),Z1867,Z1867⟩,⟨(R Z2755 u56 56),Z6592,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z385,Z4028,(R Z7680 u24 24),Z385⟩,⟨Z1358,(R (R Z5131 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2078 u103 103),(R Z5830 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u60 Z2947 60),Z6840,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4294 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1492 93),Z5252,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),Z7060,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,Z7316,(R u65 Z65 65)⟩,⟨(R Z1014 u24 24),(R (R Z4791 u84 84) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1760,Z5438,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z6456 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3767,Z7555,Z285⟩,⟨Z1200,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1200,Z1200⟩,⟨Z1946,Z5688,Z1946,Z1946⟩,⟨Z2780,Z6678,Z2780,Z2780⟩⟩,⟨⟨Z406,(R (R Z4147 u14 14) u78 78),Z7718,Z406⟩,⟨Z1393,(R (R Z5151 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R Z2993 u124 124),Z6906,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4422,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5287 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R Z6188 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3293 128),Z7101,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,Z7356,(R u1 Z102 1)⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨Z1819,(R Z5524 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3830,Z7591,Z315⟩,⟨(R u93 Z1286 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨Z2831,Z6735,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4165 u14 14) u78 78),Z7763,(R u76 Z500 76)⟩,⟨Z1414,(R (R Z5173 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨Z3037,Z6960,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4553,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5333 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6244,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3326,Z7128,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z7216,(R u65 Z19 65)⟩,⟨Z941,(R (R (R Z4752 u14 14) u78 78) u84 84),Z941,Z941⟩,⟨(R u128 Z1650 128),(R Z5372 u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2510 113),Z6378,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z164,Z3647,(R Z7506 u24 24),Z164⟩,⟨Z1146,(R Z4868 u103 103),Z1146,Z1146⟩,⟨Z1845,Z5593,Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3931,(R Z7644 u24 24),Z357⟩,⟨Z1344,(R (R Z5116 u14 14) u78 78),Z1344,Z1344⟩,⟨(R Z2051 u56 56),(R Z5791 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6820 u24 24),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z551,Z4250,Z551,Z551⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6086,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7028,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7266,(R u1 Z37 1)⟩,⟨Z988,Z4774,Z988,Z988⟩,⟨Z1736,(R (R Z5395 u84 84) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6420,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3732,Z7531,(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5060 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u120 Z2764 120),Z6610,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z389,(R (R (R Z4126 u14 14) u78 78) u84 84),Z7691,Z389⟩,⟨Z1368,(R (R Z5137 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z5845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2959 60),Z6857,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z618,Z4316,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R Z7083 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7323,(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),(R Z4798 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,(R Z5465 u103 103),Z1765,Z1765⟩,⟨Z2574,(R Z6464 u24 24),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),Z3793,(R Z7567 u24 24),(R Z294 u78 78)⟩,⟨(R u120 Z1236 120),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨Z2803,Z6683,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u14 14) u78 78),Z7730,(R u65 Z446 65)⟩,⟨Z1400,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R Z5982 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z6920 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4466,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1552 u78 78),Z5297,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2360 109),Z6198,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3300 128),(R Z7108 u24 24),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7383,(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),Z4838,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1823 44),Z5537,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),Z6504,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3866,Z7606,Z321⟩,⟨(R u93 Z1299 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,Z5755,Z1989,Z1989⟩,⟨(R u120 Z2869 120),Z6793,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z512,(R (R Z4169 u14 14) u78 78),Z7784,Z512⟩,⟨(R u60 Z1420 60),(R (R Z5181 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2232,Z6036,Z2232,Z2232⟩,⟨Z3043,(R Z6973 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z894,Z4561,Z894,Z894⟩,⟨(R u93 Z1592 93),(R Z5340 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6254,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7227 u24 24),(R u65 Z23 65)⟩,⟨Z958,(R (R Z4756 u14 14) u78 78),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3675,(R Z7510 u24 24),(R u76 Z172 76)⟩,⟨Z1161,(R Z4876 u103 103),Z1161,Z1161⟩,⟨Z1851,Z5603,Z1851,Z1851⟩,⟨Z2731,Z6570,Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3986 u84 84),(R Z7655 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1350,(R (R Z5120 u14 14) u78 78),Z1350,Z1350⟩,⟨(R Z2056 u56 56),Z5801,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2908 49),(R Z6826 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z564,(R Z4270 u84 84),Z564,Z564⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7041 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7285,(R u1 Z41 1)⟩,⟨Z997,Z4779,Z997,Z997⟩,⟨Z1751,(R Z5403 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6432,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z257,Z3756,Z7540,Z257⟩,⟨Z1190,(R (R Z5064 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z5656,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2772 120),Z6624,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4135 u14 14) u78 78),Z7695,(R u80 Z393 80)⟩,⟨Z1378,(R (R Z5141 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u109 Z2122 109),Z5868,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4336,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5271,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6158,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z7087,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R Z7333 u24 24),Z88⟩,⟨(R u93 Z1077 93),Z4813,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z6476 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3810,(R Z7575 u24 24),(R Z298 u78 78)⟩,⟨(R u120 Z1243 120),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨(R Z2810 u56 56),Z6704,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4156 u14 14) u78 78),Z7737,(R (R Z481 u12 12) u14 14)⟩,⟨Z1406,(R (R Z5163 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2187,Z5990,Z2187,Z2187⟩,⟨(R u60 Z3003 60),Z6946,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4492,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5314 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z6212,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z7113 u24 24),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7490,(R u65 Z126 65)⟩,⟨Z1128,Z4843,Z1128,Z1128⟩,⟨(R u44 Z1827 44),(R Z5551 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2617 113),Z6516,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3875,Z7619,Z332⟩,⟨Z1316,(R (R Z5102 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2001,(R Z5762 u103 103),Z2001,Z2001⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6798,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4182 u14 14) u78 78),Z7806,(R Z534 u12 12)⟩,⟨(R u60 Z1428 60),(R (R Z5192 u14 14) u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2237 u108 108),(R Z6056 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3047 u124 124),Z6982,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z907,(R Z4625 u103 103),Z907,Z907⟩,⟨Z1604,(R Z5347 u84 84),Z1604,Z1604⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6278,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3352,Z7165,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,Z7240,(R u65 Z27 65)⟩,⟨Z979,(R (R (R Z4760 u14 14) u78 78) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6402 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3688,Z7516,(R u76 Z182 76)⟩,⟨(R Z1170 u24 24),Z4887,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1860,(R Z5617 u103 103),Z1860,Z1860⟩,⟨Z2744,Z6582,Z2744,Z2744⟩⟩,⟨⟨(R u80 Z381 80),Z4014,(R Z7664 u24 24),(R u80 Z381 80)⟩,⟨Z1354,(R (R Z5126 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u120 Z2070 120),(R Z5821 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4282 u84 84) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1488 93),Z5240,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z6124 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7050,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7310,(R u1 Z45 1)⟩,⟨Z1004,(R Z4786 u84 84),Z1004,Z1004⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3762,Z7544,Z270⟩,⟨Z1196,(R (R Z5068 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1936,Z5671,Z1936,Z1936⟩,⟨(R u120 Z2776 120),Z6664,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4140 u14 14) u78 78),Z7706,(R u80 Z397 80)⟩,⟨Z1383,(R (R Z5147 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z5956,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2989,(R Z6889 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z742,(R Z4390 u103 103),Z742,Z742⟩,⟨(R u29 Z1507 29),Z5278,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3245 128),(R Z7095 u24 24),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7343,(R u1 Z92 1)⟩,⟨Z1091,(R Z4818 u103 103),Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5497,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6484 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3820,Z7582,Z308⟩,⟨(R u29 Z1255 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨(R u120 Z2818 120),Z6723,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7745,(R u76 Z488 76)⟩,⟨Z1410,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z6000,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3009 60),Z6951,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4526,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5327 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7495,(R u65 Z130 65)⟩,⟨Z1137,(R Z4851 u103 103),Z1137,Z1137⟩,⟨Z1831,(R Z5561 u103 103),Z1831,Z1831⟩,⟨(R Z2651 u56 56),Z6528,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z347,Z3879,(R Z7634 u24 24),Z347⟩,⟨Z1327,(R (R Z5106 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2032,Z5768,Z2032,Z2032⟩,⟨(R u120 Z2878 120),(R Z6806 u24 24),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4187 u14 14) u78 78),Z7844,(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),(R Z5198 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2241,Z6064,Z2241,Z2241⟩,⟨Z3051,Z6987,Z3051,Z3051⟩⟩,⟨⟨Z928,Z4649,Z928,Z928⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5355 u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6354 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,Z7182,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7206,(R u1 Z9 1)⟩,⟨(R Z933 u84 84),Z4706,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5365 u84 84) u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z160,Z3642,(R Z7502 u24 24),Z160⟩,⟨Z1143,Z4862,Z1143,Z1143⟩,⟨(R u44 Z1836 44),Z5580,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3884,(R Z7640 u24 24),(R Z352 u103 103)⟩,⟨Z1337,(R (R Z5113 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6815,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u76 Z547 76),Z4232,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1470 29),Z5215,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6080,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7010,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7246,(R u65 Z34 65)⟩,⟨(R Z984 u84 84),(R (R Z4767 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1733,(R (R Z5390 u84 84) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z7522,(R u65 Z221 65)⟩,⟨Z1177,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1177,Z1177⟩,⟨(R Z1868 u108 108),(R Z5627 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2757 u56 56),Z6596,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z386,(R (R Z4122 u14 14) u78 78),(R Z7682 u24 24),Z386⟩,⟨Z1359,(R (R Z5132 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2083,(R Z5831 u103 103),Z2083,Z2083⟩,⟨(R u60 Z2950 60),Z6842,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4310 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1493 93),Z5253,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),Z7062,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7318,(R u65 Z66 65)⟩,⟨(R Z1015 u24 24),(R Z4792 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z6458 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3769,Z7559,Z286⟩,⟨Z1229,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1229,Z1229⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨Z2785,Z6680,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4148 u14 14) u78 78),Z7720,(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5152 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2179,Z5976,Z2179,Z2179⟩,⟨(R Z2994 u124 124),Z6909,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4426,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z5290 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3294 128),Z7103,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z7362,(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),(R Z4830 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1820 44),Z5526,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),Z6498,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3854,Z7597,Z317⟩,⟨(R u93 Z1287 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z5746,Z1983,Z1983⟩,⟨(R Z2839 u103 103),(R Z6736 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4166 u14 14) u78 78),Z7770,(R u76 Z501 76)⟩,⟨Z1415,(R (R Z5176 u14 14) u78 78),Z1415,Z1415⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨Z3038,Z6963,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5335 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z6246 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7218,(R u65 Z20 65)⟩,⟨Z943,(R (R Z4753 u14 14) u78 78),Z943,Z943⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5373 u84 84),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3649,(R Z7507 u24 24),(R Z165 u12 12)⟩,⟨Z1147,Z4869,Z1147,Z1147⟩,⟨Z1847,Z5599,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6556,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,(R (R Z3978 u14 14) u78 78),(R Z7646 u24 24),Z360⟩,⟨Z1347,(R (R Z5117 u14 14) u78 78),Z1347,Z1347⟩,⟨(R Z2053 u56 56),(R Z5794 u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2889 120),(R Z6821 u24 24),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z554,(R Z4254 u84 84),Z554,Z554⟩,⟨(R u29 Z1474 29),Z5225,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6088,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7029,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7278,(R u1 Z38 1)⟩,⟨Z991,Z4775,Z991,Z991⟩,⟨Z1737,(R (R Z5396 u84 84) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7533,(R u65 Z233 65)⟩,⟨Z1184,(R (R Z5061 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u45 Z1873 45),Z5646,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,Z6612,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4128 u14 14) u78 78) u84 84),Z7692,(R u80 Z390 80)⟩,⟨Z1369,(R (R Z5138 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2961 60),Z6859,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7324,(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),(R Z4805 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨Z2575,(R Z6470 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z3794,(R Z7569 u24 24),(R Z295 u78 78)⟩,⟨(R u120 Z1237 120),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1962,(R Z5717 u103 103),Z1962,Z1962⟩,⟨Z2805,Z6684,Z2805,Z2805⟩⟩,⟨⟨Z455,(R (R Z4153 u14 14) u78 78),Z7733,Z455⟩,⟨Z1401,(R (R Z5158 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R Z5984 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2998 u124 124),Z6924,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4470,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6200,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7109 u24 24),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7385,(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),Z4840,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,(R Z5543 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6510,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z322,Z3868,Z7607,Z322⟩,⟨Z1304,(R (R Z5097 u14 14) u78 78),Z1304,Z1304⟩,⟨Z1994,Z5756,Z1994,Z1994⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6794 u24 24),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z524,(R (R Z4170 u14 14) u78 78),Z7789,Z524⟩,⟨(R u60 Z1422 60),(R (R Z5182 u14 14) u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨Z3044,(R Z6974 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z900,Z4568,Z900,Z900⟩,⟨(R u93 Z1593 93),(R Z5341 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6260,Z2435,Z2435⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z7230 u24 24),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4757 u14 14) u78 78),Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5380 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3677,Z7512,(R u76 Z176 76)⟩,⟨Z1165,(R Z4877 u103 103),Z1165,Z1165⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4010,(R Z7661 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1351,(R (R Z5121 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z6829,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4276 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1485 93),Z5233,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z6116,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7042,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7307,(R u1 Z42 1)⟩,⟨Z998,Z4782,Z998,Z998⟩,⟨Z1752,(R Z5410 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3758,Z7541,Z263⟩,⟨Z1191,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1191,Z1191⟩,⟨(R Z1920 u103 103),Z5658,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2773 120),Z6654,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4136 u14 14) u78 78),Z7697,(R u80 Z394 80)⟩,⟨Z1380,(R (R Z5142 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨Z2978,Z6872,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5272,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6170,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7089,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R Z7334 u24 24),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4814,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,(R Z5483 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R Z6478 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3813,Z7578,(R Z299 u78 78)⟩,⟨(R u120 Z1247 120),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R Z2812 u56 56),Z6717,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R (R Z4157 u14 14) u78 78) u103 103),Z7738,(R (R Z482 u12 12) u14 14)⟩,⟨Z1407,(R (R Z5164 u14 14) u78 78),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5992,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3004 60),(R Z6947 u24 24),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4494,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1557 29),(R Z5317 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6214,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R Z7114 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7491,(R u65 Z127 65)⟩,⟨Z1132,Z4844,Z1132,Z1132⟩,⟨Z1828,Z5554,Z1828,Z1828⟩,⟨Z2626,Z6518,Z2626,Z2626⟩⟩,⟨⟨Z334,Z3876,Z7620,Z334⟩,⟨Z1321,(R (R Z5103 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2002,(R Z5763 u103 103),Z2002,Z2002⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6800,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4183 u14 14) u78 78),Z7810,(R Z536 u12 12)⟩,⟨(R u60 Z1431 60),(R Z5194 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2238 u108 108),Z6058,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3048 u124 124),Z6983,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z908,(R Z4628 u103 103),Z908,Z908⟩,⟨Z1606,(R Z5350 u84 84),Z1606,Z1606⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6284,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3353,Z7174,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3428,Z7242,(R u65 Z28 65)⟩,⟨Z980,(R (R Z4761 u14 14) u78 78),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5384 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6404 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3689,Z7517,(R u76 Z185 76)⟩,⟨(R Z1171 u24 24),Z4888,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,Z5620,Z1863,Z1863⟩,⟨Z2752,Z6584,Z2752,Z2752⟩⟩,⟨⟨Z382,Z4016,(R Z7675 u24 24),Z382⟩,⟨Z1355,(R (R Z5127 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u120 Z2072 120),(R Z5822 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2934 113),Z6834,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4284 u84 84) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1489 93),Z5242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7054,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,Z7311,(R u65 Z62 65)⟩,⟨Z1005,(R Z4787 u84 84),Z1005,Z1005⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6450 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3763,Z7552,Z276⟩,⟨Z1197,(R (R Z5071 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨Z398,(R (R Z4142 u14 14) u78 78),Z7707,Z398⟩,⟨Z1388,(R (R Z5148 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u44 Z2152 44),Z5960,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2990,Z6890,Z2990,Z2990⟩⟩,⟨⟨(R Z745 u16 16),Z4401,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),Z5280,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3246 128),Z7096,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7347,(R u1 Z99 1)⟩,⟨Z1095,Z4819,Z1095,Z1095⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z6486 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z309,Z3821,Z7583,Z309⟩,⟨(R u29 Z1260 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u120 Z2820 120),Z6725,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4162 u14 14) u78 78),Z7756,(R u76 Z489 76)⟩,⟨Z1411,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z6006,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3012,Z6953,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5329 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,Z7120,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7496,Z139⟩,⟨Z1138,Z4852,Z1138,Z1138⟩,⟨(R u44 Z1832 44),(R Z5564 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2660 120),Z6534,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z348 u103 103),Z3880,(R Z7635 u24 24),(R Z348 u103 103)⟩,⟨Z1328,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1328,Z1328⟩,⟨Z2034,Z5769,Z2034,Z2034⟩,⟨(R u120 Z2879 120),Z6807,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4188 u14 14) u78 78),Z7846,(R u76 Z543 76)⟩,⟨(R u76 Z1451 76),(R (R Z5200 u84 84) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2243 44),Z6066,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3054 60),Z6988,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z929,Z4650,Z929,Z929⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5356 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6356 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,Z7202,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36555 ok36555)
