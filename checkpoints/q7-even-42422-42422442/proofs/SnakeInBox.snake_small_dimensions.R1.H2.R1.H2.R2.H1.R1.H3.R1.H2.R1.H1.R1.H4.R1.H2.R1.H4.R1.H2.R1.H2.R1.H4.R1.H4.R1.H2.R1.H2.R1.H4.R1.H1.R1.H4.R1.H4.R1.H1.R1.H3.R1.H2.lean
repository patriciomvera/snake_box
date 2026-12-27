import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s28401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552819324) (lf 57349) (lf 57349)) (node (lf 8781505959783715651726) (lf 8855355985369596788782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663131) (lf 16844980294) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1108015258624950352) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9597722763) (lf 1080959575597105180) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 8855401037858544992332) (lf 1548459) (lf 1548459)) (node (lf 16443547845) (lf 7969669054559328321544) (lf 16443547845) (lf 16443547845)) (lf 3506479)) (node (node (lf 117659959222406) (lf 117659824472094) (lf 117659959222406) (lf 117659959222406)) (node (lf 1646665) (lf 972862741059141644) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 6493929535256949604372) (lf 139104396091565) (lf 139104396091565)) (lf 3187075)) (node (node (lf 8486322024707362447522) (lf 131952670539872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271053890756680) (lf 1130522264732368932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986913395) (lf 8560172052492199690288) (lf 7986913395) (lf 7986913395)) (lf 12080971939))) (node (node (node (lf 872488965) (lf 1144026468625399884) (lf 872488965) (lf 872488965)) (node (lf 1450159) (lf 139650192015486) (lf 1450159) (lf 1450159)) (node (lf 8523604055) (lf 118757658394704) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 13758734477) (lf 963880277192015900) (lf 13758734477) (lf 13758734477)) (node (lf 8389107757) (lf 1144046255204073568) (lf 8389107757) (lf 8389107757)) (node (lf 15638257831) (lf 9002893888271801679880) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 10478164998020038606868) (lf 112156629106718) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259970569) (lf 137998239318030) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567834670) (lf 882787995705966614) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 12080930883)) (node (node (lf 1044931881915957384) (lf 1080962878159061036) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14832672917) (lf 972868789379727398) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 8781713125362212110384) (lf 2023543) (lf 2023543)) (lf 98967589584931))) (node (node (node (lf 13221601413) (lf 1144052856904466556) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 138550545711200) (lf 16308936883) (lf 16308936883)) (node (lf 1925349) (lf 1062977065811017832) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 1171597) (lf 1144046255204073500) (lf 1171597) (lf 1171597)) (node (lf 17114325175) (lf 85221278531592) (lf 17114325175) (lf 17114325175)) (node (lf 8855486620552901755048) (lf 9076861008551869251592) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599)) (node (node (lf 1315075282931302404) (lf 900814494748966956) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1663051) (lf 137998641971220) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 90165322760228) (lf 16040911023) (lf 16040911023)) (lf 117653516083228)) (node (node (lf 90673421238059478307651620) (lf 9298077842039919706156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108007568621101266) (lf 96767425773616) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050110474928310) (lf 1107993268392165444) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 1144021519279570988))) (node (node (node (lf 9597689991) (lf 138549740404764) (lf 9597689991) (lf 9597689991)) (node (lf 105015642742935) (lf 1135024766056366166) (lf 105015642742935) (lf 105015642742935)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 94564442800158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 140754333794312) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 738668409583337486) (lf 68727060930605) (lf 68727060930605)) (lf 3178857)) (node (node (lf 8412526037914533249156) (lf 117659959361622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472097464460) (lf 137998776270870) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488242360368) (lf 7969876236634862157862) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 112155286855710)) (node (node (lf 26941189316623) (lf 1080962878293278766) (lf 26941189316623) (lf 26941189316623)) (node (lf 761939) (lf 138001863196740) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 140751984590918) (lf 2056427) (lf 2056427)) (lf 12080381987)))) (node (node (node (node (lf 1204357) (lf 109957605818403) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8855401021365870575662) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389402717) (lf 138004279394374) (lf 8389402717) (lf 8389402717)) (node (lf 141304358887647) (lf 8781713156148537688168) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7453250302387237781643) (lf 117659824472092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 1135019264605683788) (lf 1564843) (lf 1564843)) (node (lf 1892455) (lf 738665110377365512) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 729111) (lf 139650057355294) (lf 729111) (lf 729111)) (node (lf 40136939708425) (lf 1130533258238197772) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 8781325800401094754324) (lf 130307497500845) (lf 130307497500845)) (lf 3416479)) (node (node (lf 97318121824421) (lf 1144052855092527228) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728659) (lf 1130533259848810532) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1044931877553094704) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112161461657676))) (node (node (node (lf 1409392645) (lf 1135024766928781398) (lf 1409392645) (lf 1409392645)) (node (lf 11879686313) (lf 1080973873812209736) (lf 11879686313) (lf 11879686313)) (node (lf 17114587351) (lf 129752774836304) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 25840603750407) (lf 112156629106716) (lf 25840603750407) (lf 25840603750407)) (node (lf 2072765) (lf 1130480481410842632) (lf 2072765) (lf 2072765)) (node (lf 1108016365787996326) (lf 1044909887320539144) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293511)) (node (node (lf 10551960982613777399830) (lf 117654187327518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745161) (lf 1062934733740933134) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 8707836062781040951318) (lf 132507192090799) (lf 132507192090799)) (lf 13087604764)) (node (node (lf 90068884478223274941366282) (lf 963870387358842924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269854691476) (lf 1062940781927301158) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13798732086116386390102) (lf 107757508804676) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 900814494413422636))) (node (node (node (lf 7231862348606289805445) (lf 12079841308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8929043885775664726162) (lf 1144052855897833596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925351) (lf 1099005862830047336) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 1450127) (lf 12215189534) (lf 1450127) (lf 1450127)) (node (lf 1548465) (lf 972862740790706184) (lf 1548465) (lf 1548465)) (node (lf 1925227) (lf 882782497476739084) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 99517413531813) (lf 1144008874627416108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925323) (lf 1130531059751780372) (lf 1925323) (lf 1925323)) (node (lf 62129856946281) (lf 972867685371740196) (lf 62129856946281) (lf 62129856946281)) (lf 131954482479132)) (node (node (lf 130303739125901) (lf 9298122878036193493036) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568621101206) (lf 1044931880975925296) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 974953) (lf 8781623064364780814404) (lf 974953) (lf 974953)) (lf 918841538044854318))) (node (node (node (lf 11208351879) (lf 100067101212700) (lf 11208351879) (lf 11208351879)) (node (lf 1107989974220161190) (lf 139650191573088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 7231754255613330292744) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 12147925139) (lf 98967723819038) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 738675560435449868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792233005) (lf 1153018271159943182) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 1324114368627269666) (lf 109962437853256) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 16040845455) (lf 1071941933532561430) (lf 16040845455) (lf 16040845455)) (node (lf 141303419363561) (lf 1044926379994955814) (lf 141303419363561) (lf 141303419363561)) (lf 6442999838)) (node (node (lf 61026049777679) (lf 918834391219273774) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810643) (lf 1044942876092203076) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 1108015258624950342) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 131954483036272)))) (node (node (node (node (lf 1204359) (lf 1135017070347386952) (lf 1204359) (lf 1204359)) (node (lf 167133284016174) (lf 1135002771931267118) (lf 167133284016174) (lf 167133284016174)) (node (lf 8389369885) (lf 138004682096710) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 9076897092324469669996) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 24740957888517) (lf 139650057355292) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466523) (lf 9372081008709192351820) (lf 1466523) (lf 1466523)) (node (lf 7986864231) (lf 792708305905909768) (lf 7986864231) (lf 7986864231)) (lf 3506491)) (node (node (lf 729097) (lf 131953610063902) (lf 729097) (lf 729097)) (node (lf 57730333745223) (lf 1130537656284774412) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855504637150434525356) (lf 738672807629848598) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539325)) (node (node (lf 128104447402121) (lf 7895990184446622285868) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564352149) (lf 140754334023716) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 1044931877553176624) (lf 16980549875) (lf 16980549875)) (lf 11275624544))) (node (node (node (lf 4630683653) (lf 131948912312387) (lf 4630683653) (lf 4630683653)) (node (lf 1450153) (lf 1080976072835465292) (lf 1450153) (lf 1450153)) (node (lf 1585320401457348696) (lf 138005219033168) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 11745222795) (lf 117654187327516) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 738675560167014408) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 140746615734280) (lf 132506789404873) (lf 132506789404873)) (lf 3490125)) (node (node (lf 319523) (lf 131948912312350) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1130485979774369812) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114734831) (lf 9076861016248450646038) (lf 17114734831) (lf 17114734831)) (lf 12080930844)) (node (node (lf 11745452171) (lf 1144014372453990444) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 1130537658029604902) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 1071964470836248644) (lf 140204310323415) (lf 140204310323415)) (lf 963864884028997667))) (node (node (node (lf 2617319431) (lf 117653515780124) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 1144024268729729096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990891) (lf 140754334580840) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 1450121) (lf 138549740404766) (lf 1450121) (lf 1450121)) (node (lf 1597507) (lf 1062934733338279944) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 972854491232124940) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 125906229469349) (lf 1135002774884286510) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162629) (lf 1130537656821645332) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 1098968476817162276) (lf 62129856913457) (lf 62129856913457)) (lf 139651063988252)) (node (node (lf 130303739076749) (lf 1144008871808598060) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288983) (lf 1071953478740197424) (lf 6510288983) (lf 6510288983)) (node (lf 958553) (lf 1153051260133146692) (lf 958553) (lf 958553)) (lf 1135014320159031342))) (node (node (node (lf 1188989884648439812) (lf 1080958476085461020) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516157) (lf 8855355999663247949896) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 5534689829625983565832) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 2080563219) (lf 963865983540641822) (lf 2080563219) (lf 2080563219)) (node (lf 15369576645) (lf 792718755963994124) (lf 15369576645) (lf 15369576645)) (node (lf 132507057873069) (lf 1044913185855422478) (lf 132507057873069) (lf 132507057873069)) (lf 3285391)) (node (node (lf 100617059377319) (lf 963882481718313036) (lf 100617059377319) (lf 100617059377319)) (node (lf 130856783528078) (lf 140747891458070) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057856689) (lf 1062940778772955174) (lf 132507057856689) (lf 132507057856689)) (lf 138546787147806)) (node (node (lf 131403519221927) (lf 1135007173333450798) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827027) (lf 1071964473856475204) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 1098997064119550032) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 139651064430718)))) (node (node (node (node (lf 1597579) (lf 112156629106755) (lf 1597579) (lf 1597579)) (node (lf 132503030849709) (lf 9372080992216517935150) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 138005219033158) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 11610988683) (lf 131953610063900) (lf 11610988683) (lf 11610988683)) (node (lf 2056347) (lf 9298239994716249522262) (lf 2056347) (lf 2056347)) (node (lf 7986798631) (lf 882780299124572168) (lf 7986798631) (lf 7986798631)) (lf 3178821)) (node (node (lf 1269907) (lf 109957605818398) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 747682759824424974) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7969786155846221561878) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 792726454291169416) (lf 900818893063913516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832836757) (lf 91269867552806) (lf 14832836757) (lf 14832836757)) (node (lf 139104664461493) (lf 8560262124484747264048) (lf 139104664461493) (lf 139104664461493)) (lf 138549740724348))) (node (node (node (lf 11074084997) (lf 139646433230915) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1080981570393604182) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 1130537661385048152) (lf 843877) (lf 843877)) (lf 3227913)) (node (node (lf 1433743) (lf 131948912312348) (lf 1433743) (lf 1433743)) (node (lf 1564855) (lf 792718755695558664) (lf 1564855) (lf 1564855)) (node (lf 128108474212521) (lf 1098953083654373384) (lf 128108474212521) (lf 128108474212521)) (lf 3162451)) (node (node (lf 1368227) (lf 1144046255204073502) (lf 1368227) (lf 1368227)) (node (lf 127556839309448) (lf 1130500273425743892) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773485231) (lf 882795691616272420) (lf 140203773485231) (lf 140203773485231)) (lf 109964249595932)) (node (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 882802294390292528) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365782) (lf 1044942872669454404) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 1080958479508570156))) (node (node (node (lf 4764852231) (lf 139646432690204) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319459988) (lf 1135019268498227276) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990819) (lf 1130538762238869612) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 5570207763) (lf 100067101212702) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 1098963530357309448) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1044912086343876620) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 125905692565637) (lf 112162267005004) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947140) (lf 792718756635082774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722499121) (lf 792724799251415078) (lf 62129722499121) (lf 62129722499121)) (lf 107214061027358)) (node (node (lf 8707709976289488486540) (lf 900818893198131246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729161) (lf 1130538758212337712) (lf 729161) (lf 729161)) (node (lf 1040507) (lf 130849266335814) (lf 1040507) (lf 1040507)) (lf 109964250480712))) (node (node (node (lf 13490004101) (lf 900815587817930780) (lf 13490004101) (lf 13490004101)) (node (lf 417835) (lf 1135017065582428232) (lf 417835) (lf 417835)) (node (lf 15638241445) (lf 6124994647185017716744) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 118209782145159) (lf 1144009971319816222) (lf 118209782145159) (lf 118209782145159)) (node (lf 12027664485213765386246) (lf 85221546967052) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 1071934784022380558) (lf 139104396091621) (lf 139104396091621)) (lf 3252619)) (node (node (lf 127004935774343) (lf 1144026466813460556) (lf 127004935774343) (lf 127004935774343)) (node (lf 62127843418185) (lf 1130500274499485732) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837104) (lf 1153052357631524902) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 94569275613228)) (node (node (lf 131403384938639) (lf 8855337970971087274030) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 140750642962500) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1071984262045827152) (lf 2089087) (lf 2089087)) (lf 12214599715))))) (node (node (node (node (node (lf 90119) (lf 139651064447102) (lf 90119) (lf 90119)) (node (lf 8781505959783715618958) (lf 9298077843139431333934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956932425629850) (lf 118757658394694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 140753326932048) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476770955) (lf 1135002771930857500) (lf 11476770955) (lf 11476770955)) (node (lf 1548443) (lf 9298122895628379537484) (lf 1548443) (lf 1548443)) (node (lf 16443547813) (lf 8707538817509052563464) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 1543675913) (lf 12080381982) (lf 1543675913) (lf 1543675913)) (node (lf 44535120453701) (lf 1044920335097200652) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 675621313334919188) (lf 132507057627309) (lf 132507057627309)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 138549740404832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512451469747699730) (lf 1044925283906158628) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 1153029268558086192) (lf 7852679251) (lf 7852679251)) (lf 109962438402120))) (node (node (node (lf 1409359877) (lf 117654187327555) (lf 1409359877) (lf 1409359877)) (node (lf 16174686383) (lf 918844287226576968) (lf 16174686383) (lf 16174686383)) (node (lf 6376054815) (lf 138003205521488) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 918828891447050372) (lf 109957605818396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107741) (lf 1144052852273938528) (lf 8389107741) (lf 8389107741)) (node (lf 16577847527) (lf 1153029265873731592) (lf 16577847527) (lf 16577847527)) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 1080976068271767582) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333810761) (lf 137998239399950) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503521126143666995246) (lf 1153029266813255702) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 4496539676)) (node (node (lf 1044931881915941000) (lf 1135006073687605292) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16443285653) (lf 1130522264866586662) (lf 16443285653) (lf 16443285653)) (node (lf 8523800691) (lf 9076861030542101807152) (lf 8523800691) (lf 8523800691)) (lf 98967590559788))) (node (node (node (lf 11074183301) (lf 11274534940) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 139650057355360) (lf 12282388627) (lf 12282388627)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 11879440525) (lf 1144052852273938460) (lf 11879440525) (lf 11879440525)) (node (lf 17114325167) (lf 137997836664840) (lf 17114325167) (lf 17114325167)) (node (lf 1049465172316979368) (lf 738667310071709708) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539287)) (node (node (lf 1315106069726666786) (lf 918828893258481708) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1679563) (lf 85222083919892) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 972867685371658276) (lf 17114718383) (lf 17114718383)) (lf 117660831105052)) (node (node (lf 90673421238059478307651596) (lf 9371864818334892130348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999917878962176150) (lf 138000521101360) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9372058511608756486326) (lf 140750642348100) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 98967723819043))) (node (node (node (lf 10134560903) (lf 139649252048924) (lf 10134560903) (lf 10134560903)) (node (lf 135802505322663) (lf 1144031965311123542) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852597349) (lf 1130538762775740532) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 1220629) (lf 1080958476085461022) (lf 1220629) (lf 1220629)) (node (lf 11953940561512800755778) (lf 698139315498287116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129722466349) (lf 747675608838094862) (lf 62129722466349) (lf 62129722466349)) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 12215189600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1044920335768289302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 1153029267886997542) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 112163272884254)) (node (node (lf 61026184060967) (lf 1135006073821823022) (lf 61026184060967) (lf 61026184060967)) (node (lf 778315) (lf 107762542051396) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1062977062656868422) (lf 2072701) (lf 2072701)) (lf 12080930912)))) (node (node (node (node (lf 1335429) (lf 109957605818435) (lf 1335429) (lf 1335429)) (node (lf 167129056133164) (lf 9298122879135705120814) (lf 167129056133164) (lf 167129056133164)) (node (lf 6510321693) (lf 129752774836294) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106334) (lf 9076861061328427384936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1155085) (lf 12080381980) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 1144026463994642508) (lf 1564827) (lf 1564827)) (node (lf 7449944167) (lf 738665111048454152) (lf 7449944167) (lf 7449944167)) (lf 3326259)) (node (node (lf 172041) (lf 112162400469022) (lf 172041) (lf 172041)) (node (lf 48933703852103) (lf 1071941932861472780) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127393965) (lf 738671708118220820) (lf 139104127393965) (lf 139104127393965)) (lf 3441021)) (node (node (lf 92919941079177) (lf 810743601981407276) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309215443) (lf 1071946881670430756) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1107982273275805744) (lf 2007157) (lf 2007157)) (lf 112163273637964))) (node (node (node (lf 2483134469) (lf 1144031961552699427) (lf 2483134469) (lf 2483134469)) (node (lf 132503030833321) (lf 1144024268595511368) (lf 132503030833321) (lf 132503030833321)) (node (lf 2089183) (lf 138004547862608) (lf 2089183) (lf 2089183)) (lf 3416479)) (node (node (lf 9961448981879698046982) (lf 1080976068271767580) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 1062924286098456584) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 10551960982613777399822) (lf 1080981565829988382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485861384) (lf 1071941932995690510) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735783) (lf 8781623039076013375510) (lf 140203907735783) (lf 140203907735783)) (lf 94568939094044)) (node (node (lf 11745468587) (lf 100067101638700) (lf 11745468587) (lf 11745468587)) (node (lf 1098997070428668052) (lf 1130533259983028262) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310421719) (lf 972885277557702724) (lf 140204310421719) (lf 140204310421719)) (lf 900827139401121836))) (node (node (node (lf 1105927) (lf 12214059036) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 918844287360794696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990887) (lf 1130537662458789992) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 1155209) (lf 117659019165726) (lf 1155209) (lf 1155209)) (node (lf 2105533) (lf 1130522262853320712) (lf 2105533) (lf 2105533)) (node (lf 7449976939) (lf 882782498147827724) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 95119098552453) (lf 100067236446254) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663115) (lf 1062934734143586324) (lf 1663115) (lf 1663115)) (node (lf 62129856946257) (lf 1044925280483409956) (lf 62129856946257) (lf 62129856946257)) (lf 138546787147804)) (node (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 1130531061630828592) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974937) (lf 1153040265016705092) (lf 974937) (lf 974937)) (lf 963877534318641198))) (node (node (node (lf 11208417415) (lf 918828887084204060) (lf 11208417415) (lf 11208417415)) (node (lf 1107989974220161174) (lf 1135039059707527280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 630578719320277000) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 12147925125) (lf 100067235446814) (lf 12147925125) (lf 12147925125)) (node (lf 11953940561512599404548) (lf 1130493675819008012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016382146554406048989228) (lf 882783596988366862) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244397)) (node (node (lf 10847144907794593103878) (lf 1080973873006903368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15973728458) (lf 1130534358420930582) (lf 15973728458) (lf 15973728458)) (node (lf 132507192074417) (lf 140748629000230) (lf 132507192074417) (lf 132507192074417)) (lf 13087014942)) (node (node (lf 91276186993368266130636814) (lf 963870387493060654) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810635) (lf 1130531062973005892) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 1044953867785797712) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 138550546030716)))) (node (node (node (node (lf 1335431) (lf 1144024269602144328) (lf 1335431) (lf 1335431)) (node (lf 167133284016172) (lf 1144009971320225838) (lf 167133284016172) (lf 167133284016172)) (node (lf 1810637) (lf 134150821412934) (lf 1810637) (lf 1810637)) (node (lf 9408965512754617893054) (lf 1153056760375722092) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 42333143932933) (lf 112162400469020) (lf 42333143932933) (lf 42333143932933)) (node (lf 2056371) (lf 1080981565830070358) (lf 2056371) (lf 2056371)) (node (lf 7449927751) (lf 792708306576998408) (lf 7449927751) (lf 7449927751)) (lf 3522875)) (node (node (lf 1261056275651919880) (lf 138550679928862) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 48933166964745) (lf 1107970729880502284) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007368015970476) (lf 9076536757075279380502) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359103)) (node (node (lf 128104984289445) (lf 783720899605282860) (lf 128104984289445) (lf 128104984289445)) (node (lf 14161584277) (lf 792724804284579878) (lf 14161584277) (lf 14161584277)) (node (lf 139104664576181) (lf 1062946276331094064) (lf 139104664576181) (lf 139104664576181)) (lf 13087604832))) (node (node (node (lf 4630814725) (lf 131954482479200) (lf 4630814725) (lf 4630814725)) (node (lf 16174686377) (lf 1135019268364009548) (lf 16174686377) (lf 16174686377)) (node (lf 1585320401457348688) (lf 17181139024) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 1171595) (lf 1080981565829988380) (lf 1171595) (lf 1171595)) (node (lf 4228243487) (lf 1130493675550572552) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404841) (lf 972852292208951304) (lf 132506789404841) (lf 132506789404841)) (lf 3178833)) (node (node (lf 352291) (lf 138546787385374) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 738675560972320788) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735727) (lf 747687703466000420) (lf 140203907735727) (lf 140203907735727)) (lf 13087703068)) (node (node (lf 15772016811) (lf 7527172396562072010796) (lf 15772016811) (lf 15772016811)) (node (lf 65426915254343) (lf 1107976778201088038) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 1098986069003124804) (lf 140204310323383) (lf 140204310323383)) (lf 94564442800163))) (node (node (node (lf 4764803079) (lf 6442696732) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574676) (lf 963882482657837132) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 96766553849992) (lf 139649252048926) (lf 96766553849992) (lf 96766553849992)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1044912086343794700) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 125905424130181) (lf 1144009974139043886) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388872717) (lf 1130538756333289492) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1107975676206120996) (lf 62129856716849) (lf 62129856716849)) (lf 11275624478)) (node (node (lf 6936768500368374268044) (lf 9372026947921477763116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729175) (lf 1130534360165761072) (lf 729175) (lf 729175)) (node (lf 860249) (lf 118753162035270) (lf 860249) (lf 860249)) (lf 1144021519413788718))) (node (node (node (lf 11342520455) (lf 1144008871808172060) (lf 11342520455) (lf 11342520455)) (node (lf 1007677) (lf 963880277863219272) (lf 1007677) (lf 1007677)) (node (lf 15906709733) (lf 666607517010395144) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 2080563207) (lf 95663954444318) (lf 2080563207) (lf 2080563207)) (node (lf 13490495621) (lf 1130500272888872972) (lf 13490495621) (lf 13490495621)) (node (lf 139104127639757) (lf 140747018387470) (lf 139104127639757) (lf 139104127639757)) (lf 3342703)) (node (node (lf 127005338443943) (lf 112161461108812) (lf 127005338443943) (lf 127005338443943)) (node (lf 15973728398) (lf 140754333909014) (lf 15973728398) (lf 15973728398)) (node (lf 141303419347121) (lf 1071947978161913894) (lf 141303419347121) (lf 141303419347121)) (lf 138551552344094)) (node (node (lf 131403519221903) (lf 1144014372588208174) (lf 131403519221903) (lf 131403519221903)) (node (lf 1827019) (lf 1098986071620747332) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 1108004263508508752) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 109964250497096)))) (node (node (node (node (lf 1597587) (lf 112163273048140) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 112162401321036) (lf 11879702697) (lf 11879702697)) (node (lf 6510338135) (lf 17181139014) (lf 6510338135) (lf 6510338135)) (lf 17249050865)) (node (node (lf 13758472331) (lf 138550679928860) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150015983770) (lf 9372026971011221946454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6912794663) (lf 7969876220142187741192) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 1269899) (lf 1080973869248479262) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 792718756098211854) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 9076590800270807924758) (lf 69826572574767) (lf 69826572574767)) (lf 3473791)) (node (node (lf 1044931881915957412) (lf 918833291573428268) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16443449541) (lf 137999849930790) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 9076770958549554233392) (lf 16980549813) (lf 16980549813)) (lf 138551552704636))) (node (node (node (lf 13221568645) (lf 139651063988320) (lf 13221568645) (lf 13221568645)) (node (lf 1378164161560985618) (lf 1135024765922148438) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 827427) (lf 1130538760896692312) (lf 827427) (lf 827427)) (lf 3293449)) (node (node (lf 11745222795) (lf 138546787385372) (lf 11745222795) (lf 11745222795)) (node (lf 1564847) (lf 1130500272620437512) (lf 1564847) (lf 1564847)) (node (lf 132506789159081) (lf 140746615816200) (lf 132506789159081) (lf 132506789159081)) (lf 3227987)) (node (node (lf 1400995) (lf 1144052852273938462) (lf 1400995) (lf 1400995)) (node (lf 1044953874296242312) (lf 882790749048438804) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 882795692287361060) (lf 16040943791) (lf 16040943791)) (lf 112155286855708)) (node (node (lf 59926672416805) (lf 7896125292435443646508) (lf 59926672416805) (lf 59926672416805)) (node (lf 103366625961301253300994070) (lf 1130511270421233712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280365750) (lf 1062957271447371844) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 1080971124496269356))) (node (node (node (lf 2617434119) (lf 95668786282524) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 1144026467752984652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1597603) (lf 140754334613612) (lf 1597603) (lf 1597603)) (lf 3440927)) (node (node (lf 3422740499) (lf 900814488306286622) (lf 3422740499) (lf 3422740499)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 140746884251660) (lf 68727060930667) (lf 68727060930667)) (lf 3195235)) (node (node (lf 125906229436549) (lf 12080971872) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886822541) (lf 1130500273559961622) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1153018272770555942) (lf 62129454063665) (lf 62129454063665)) (lf 12080930846)) (node (node (lf 8707709974640019669132) (lf 918833291707645998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564384969) (lf 140749300785200) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 134148203872326) (lf 2072827) (lf 2072827)) (lf 112162266251299))) (node (node (node (lf 13490266249) (lf 918829986595848220) (lf 13490266249) (lf 13490266249)) (node (lf 94905178124558540946620442) (lf 1144024264971386952) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443613413) (lf 6493929528659879837704) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 100065692762246) (lf 12215287838) (lf 100065692762246) (lf 100065692762246)) (node (lf 12027736542807803314182) (lf 137998105100300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823949) (lf 140747018469390) (lf 132507057823949) (lf 132507057823949)) (lf 3309943)) (node (node (lf 100617059360903) (lf 117659019247702) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192781) (lf 882795697320525860) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804336) (lf 882802288686039088) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 107213927809068)) (node (node (lf 7010555477762724118670) (lf 9298059828740921819182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056403) (lf 140750642700356) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 140753058463824) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 12214599747))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844288233209928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 9371864819434403758126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 138003205521478) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 140753461166160) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11476787339) (lf 1144009971319816220) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 9371909871923351961676) (lf 2056381) (lf 2056381)) (node (lf 15369543845) (lf 8781325793804024987656) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 188437) (lf 131953475846174) (lf 188437) (lf 188437)) (node (lf 48933166964805) (lf 1130531059214909452) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590605) (lf 7969669061156398088212) (lf 139104127590605) (lf 139104127590605)) (lf 3375485)) (node (node (lf 8486322021408760414342) (lf 139649252048992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761491) (lf 1130531060825522212) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 96762392526896) (lf 16577896691) (lf 16577896691)) (lf 109964250382408))) (node (node (node (lf 2483101701) (lf 117660831187030) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 963880283500363848) (lf 16174686383) (lf 16174686383)) (node (lf 8523603999) (lf 127553751547984) (lf 8523603999) (lf 8523603999)) (lf 3227907)) (node (node (lf 1171471) (lf 1144024264971190300) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 9372081028500401651824) (lf 1548469) (lf 1548469)) (node (lf 16040911015) (lf 74772159971336) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 10551816850382935736334) (lf 1135019264605519902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933703852041) (lf 1044920335231418382) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735787) (lf 972859988790345750) (lf 140203907735787) (lf 140203907735787)) (lf 13086474268)) (node (node (lf 1400875) (lf 1144013272942362668) (lf 1400875) (lf 1400875)) (node (lf 1098999269854691524) (lf 1044926383417786406) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800679) (lf 1153051258790969392) (lf 8523800679) (lf 8523800679)) (lf 98967589773356))) (node (node (node (lf 13221666949) (lf 94560953024540) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 1135039059573309552) (lf 16308953267) (lf 16308953267)) (node (lf 1876163) (lf 1071984265065775208) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 1171593) (lf 94569274638366) (lf 1171593) (lf 1171593)) (node (lf 1564849) (lf 85221278613512) (lf 1564849) (lf 1564849)) (node (lf 1080992019110232232) (lf 1153011673955860492) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391835)) (node (node (lf 10773348923200854310916) (lf 94569275064364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 137998642053140) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017710) (lf 1044925280483328036) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 6442999836)) (node (node (lf 90673421238057828838834188) (lf 963864884700430380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798002144061571222) (lf 972874286937866288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 8560262135479863541828) (lf 7986913385) (lf 7986913385)) (lf 100067235446819))) (node (node (node (lf 11208302727) (lf 783720896249823260) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 131953610063968) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258181) (lf 140754334679156) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 1946329107) (lf 1135001672419213342) (lf 1946329107) (lf 1946329107)) (node (lf 11953832472922519257092) (lf 1130484879725854732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792429645) (lf 1153012773601722382) (lf 68726792429645) (lf 68726792429645)) (lf 3309929)) (node (node (lf 1368103) (lf 139650191917182) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 1130531059885998102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 91264834388006) (lf 132507192107241) (lf 132507192107241)) (lf 117653516083230)) (node (node (lf 61026184060943) (lf 1144013273076580398) (lf 61026184060943) (lf 61026184060943)) (node (lf 104576584825608356753915930) (lf 138001863278660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 1071984262045827142) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 12080382019)))) (node (node (node (node (lf 1597573) (lf 109964249792584) (lf 1597573) (lf 1597573)) (node (lf 1369155862660497452) (lf 9371909855430677545006) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8389369933) (lf 138004547862598) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 1153051262549065832) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 24740957888523) (lf 131953475846172) (lf 24740957888523) (lf 24740957888523)) (node (lf 2056383) (lf 9298239989218691383372) (lf 2056383) (lf 2056383)) (node (lf 7047274567) (lf 747672309632122888) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 5972860937) (lf 117659958689822) (lf 5972860937) (lf 5972860937)) (node (lf 57729796874311) (lf 1130534357749841932) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368016167116) (lf 882786896194338836) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473789)) (node (node (lf 128104447402149) (lf 819750801236148268) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309182611) (lf 1098968479434702884) (lf 16309182611) (lf 16309182611)) (node (lf 8389566579) (lf 140749300088880) (lf 8389566579) (lf 8389566579)) (lf 117660831776854))) (node (node (node (lf 4630618117) (lf 1144031966183538774) (lf 4630618117) (lf 4630618117)) (node (lf 1450157) (lf 963882482523619404) (lf 1450157) (lf 1450157)) (node (lf 12986944728738600517712) (lf 138004682096720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3449251)) (node (node (lf 1215988393071165446) (lf 1135019264605519900) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16980091061) (lf 1130484879457419272) (lf 16980091061) (lf 16980091061)) (node (lf 7584161865) (lf 1071931485487415304) (lf 7584161865) (lf 7584161865)) (lf 3424585)) (node (node (lf 1335331) (lf 1135024762163740702) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 1130534357884059662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194343) (lf 9076770944255903072278) (lf 16175194343) (lf 16175194343)) (lf 107213926793244)) (node (node (lf 11611234443) (lf 1080963977670688812) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269451923604) (lf 1071947981182058534) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140204310421687) (lf 1044942872669372484) (lf 140204310421687) (lf 140204310421687)) (lf 918828892922937388))) (node (node (node (lf 1006706695) (lf 109955994861596) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 109963377377352) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 1108013062084804712) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 11879424137) (lf 11275075614) (lf 11879424137) (lf 11879424137)) (node (lf 2105521) (lf 1044920334828765192) (lf 2105521) (lf 2105521)) (node (lf 16040960235) (lf 1153029266142167052) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 125905692598437) (lf 900815594260594734) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1130533258775068692) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 1062939679261327396) (lf 62129856946225) (lf 62129856946225)) (lf 138551552344092)) (node (node (lf 130304007577765) (lf 1080958476085887020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1062946279485440048) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 1153049061109858372) (lf 7852597337) (lf 7852597337)) (lf 107214061436974))) (node (node (node (lf 747680011046158471) (lf 963864884028997660) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1107986125593821334) (lf 1144046258962284656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852564549) (lf 630578719991365640) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 98966046916740) (lf 900815587817930782) (lf 98966046916740) (lf 98966046916740)) (node (lf 13758963909) (lf 747682759690207244) (lf 13758963909) (lf 13758963909)) (node (lf 139104396091627) (lf 1153029266276384782) (lf 139104396091627) (lf 139104396091627)) (lf 3309933)) (node (node (lf 1324114368157466630) (lf 1135017068535447624) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14899822734) (lf 1130537656955863062) (lf 14899822734) (lf 14899822734)) (node (lf 141303419363505) (lf 972868784883367974) (lf 141303419363505) (lf 141303419363505)) (lf 131948912074782)) (node (node (lf 91277957943850287122169894) (lf 100067235856430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2056413) (lf 1062957274601717828) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1062968266563715152) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 139650057355299)))) (node (node (node (node (lf 1597575) (lf 963882483530252364) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 9298239972726016966702) (lf 11879702701) (lf 11879702701)) (node (lf 2072797) (lf 138005084799046) (lf 2072797) (lf 2072797)) (lf 141304359002353)) (node (node (lf 42334217805837) (lf 117659958689820) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400987) (lf 1135024762163822678) (lf 1400987) (lf 1400987)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 237595) (lf 139650191573022) (lf 237595) (lf 237595)) (node (lf 57729259986953) (lf 1130538755796418572) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298226494919463764140) (lf 747680006213517334) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707)) (node (node (lf 128104447385737) (lf 9297942734051098345516) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832836805) (lf 882796796832153638) (lf 14832836805) (lf 14832836805)) (node (lf 16443662517) (lf 1071953475720052784) (lf 16443662517) (lf 16443662517)) (lf 131952670957680))) (node (node (node (lf 9463472261) (lf 138546787385411) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 1144026467618766924) (lf 16174686377) (lf 16174686377)) (node (lf 1585320401457315920) (lf 17181925456) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761)) (node (node (lf 11745222791) (lf 1135024762163740700) (lf 11745222791) (lf 11745222791)) (node (lf 8523341871) (lf 747682759421771784) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388489) (lf 1044909887320621064) (lf 132506789388489) (lf 132506789388489)) (lf 3211601)) (node (node (lf 417827) (lf 139646433230878) (lf 417827) (lf 417827)) (node (lf 127557845983428) (lf 1130494775867523092) (lf 127557845983428) (lf 127557845983428)) (node (lf 16175194287) (lf 792723699739787300) (lf 16175194287) (lf 16175194287)) (lf 12215148572)) (node (node (lf 8633859947400709554314) (lf 7896107278036934131756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 1130538757541249062) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 140750642266180) (lf 140204310192311) (lf 140204310192311)) (lf 94568939520044))) (node (node (node (lf 1543626759) (lf 131948911771676) (lf 1543626759) (lf 1543626759)) (node (lf 1098977826827436180) (lf 112162400632908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 1204243) (lf 783720896249823262) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1071941932593037320) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 140746884169740) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 99517413499013) (lf 12215287976) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 747682760361295894) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 140748494864420) (lf 62129722695761) (lf 62129722695761)) (lf 13087604766)) (node (node (lf 8707709976289488486564) (lf 9372080991117006307372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288969) (lf 1098975076504469552) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 127550328799302) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 12215287971))) (node (node (node (lf 13490004103) (lf 98967723819036) (lf 13490004103) (lf 13490004103)) (node (lf 516147) (lf 9298122893429356281928) (lf 516147) (lf 516147)) (node (lf 16443580645) (lf 7969660047360073564168) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 5838725143) (lf 1080959575597105182) (lf 5838725143) (lf 5838725143)) (node (lf 13758931077) (lf 882790748511567884) (lf 13758931077) (lf 13758931077)) (node (lf 139104127639725) (lf 972855590743834638) (lf 139104127639725) (lf 139104127639725)) (lf 3457393)) (node (node (lf 100616656707719) (lf 1080976072030158924) (lf 100616656707719) (lf 100616656707719)) (node (lf 130856783528078) (lf 747687708499165220) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419314353) (lf 140748629082150) (lf 141303419314353) (lf 141303419314353)) (lf 139646432993310)) (node (node (lf 131403384971431) (lf 7527172397661583638574) (lf 131403384971431) (lf 131403384971431)) (node (lf 2056415) (lf 1130537660042870852) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 140751984590928) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 112162400469027)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080976073842098252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 117659959459926) (lf 11879702697) (lf 11879702697)) (node (lf 8523620447) (lf 17180876870) (lf 8523620447) (lf 8523620447)) (lf 141304291885296)) (node (node (lf 11610988677) (lf 139650191573020) (lf 11610988677) (lf 11610988677)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 10478020865789331144716) (lf 1144024264971190302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57730333745221) (lf 1130511268139532302) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 1153018271696814102) (lf 69826438324271) (lf 69826438324271)) (lf 3506559)) (node (node (lf 8560081976655523119240) (lf 963869287847215148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14564237461) (lf 91269867634726) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 8707908134668730171440) (lf 16443547829) (lf 16443547829)) (lf 139649252352126))) (node (node (node (lf 10000375941) (lf 1135039060579942512) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 1144031965176905814) (lf 12282405043) (lf 12282405043)) (node (lf 106994141370981130044981282) (lf 140751984877656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 11745222791) (lf 139646433230876) (lf 11745222791) (lf 11745222791)) (node (lf 2089151) (lf 882790748243132424) (lf 2089151) (lf 2089151)) (node (lf 1080992019110461640) (lf 8560262102494514708488) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342675)) (node (node (lf 1466531) (lf 783720904437121068) (lf 1466531) (lf 1466531)) (node (lf 127557845983368) (lf 1130511268542185492) (lf 127557845983368) (lf 127557845983368)) (node (lf 17114718439) (lf 7969876235535350530084) (lf 17114718439) (lf 17114718439)) (lf 112163272884252)) (node (node (lf 59926672416781) (lf 918828888426643500) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215151126) (lf 96767425691696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280234678) (lf 1071964470836330564) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1135001675037114412))) (node (node (node (lf 4764917767) (lf 117659019165724) (lf 4764917767) (lf 4764917767)) (node (lf 135801968418983) (lf 117659958771798) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 1130537662861443182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 10134659219) (lf 918828887084204062) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1130538755527983112) (lf 1663171) (lf 1663171)) (node (lf 68726792478797) (lf 9076861010750892507148) (lf 68726792478797) (lf 68726792478797)) (lf 3260771)) (node (node (lf 8412526040113757855906) (lf 139650057699454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1062970472097464516) (lf 85222218055702) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992464) (lf 882796791127900198) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087719454)) (node (node (lf 8707709976289488437388) (lf 963869287981432878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564376776) (lf 140754334122032) (lf 14564376776) (lf 14564376776)) (node (lf 2089211) (lf 17180524614) (lf 2089211) (lf 2089211)) (lf 112163273736268))) (node (node (node (lf 900812293645844612) (lf 963865983540641820) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564861) (lf 9372026963314640552008) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 675614715594063880) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 117657878806662) (lf 109963242962974) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217821732469624815622) (lf 85221547048972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 9076861011850404134926) (lf 132507057823917) (lf 132507057823917)) (lf 3424633)) (node (node (lf 127005875364007) (lf 1135024765116842070) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 90170355925028) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011597586608) (lf 882802289357127728) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 95668787241006)) (node (node (lf 8781505959783715651750) (lf 7896125293534955274286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728667) (lf 140754334285892) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 1071986461069115472) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 13087719520))))) (node (node (node (node (node (lf 1106053) (lf 963880284506996808) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 963865984212058158) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 127553751547974) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953183) (lf 9076861052532334362712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 13624270987) (lf 112162266251292) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 1080976068271931468) (lf 1564851) (lf 1564851)) (node (lf 9003074085041038983332) (lf 9076473698983914684424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244337)) (node (node (lf 188425) (lf 138550545711134) (lf 188425) (lf 188425)) (node (lf 57729259987013) (lf 1062934733606715404) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 8707538824106122330132) (lf 139104127590573) (lf 139104127590573)) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 1144046258022760560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1990867) (lf 1062939682415673380) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 972874282441424944) (lf 16577880243) (lf 16577880243)) (lf 112161460944931))) (node (node (node (lf 4630585349) (lf 1080981571400237142) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 109963243159624) (lf 11879686313) (lf 11879686313)) (node (lf 1827031) (lf 138004279394384) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 25840603750411) (lf 963882476215304220) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548461) (lf 698134917183275016) (lf 1548461) (lf 1548461)) (node (lf 16577781927) (lf 972852292208869384) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 10551960965571011592206) (lf 1144026463994478622) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 1130531059349127182) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194347) (lf 140747555340310) (lf 16175194347) (lf 16175194347)) (lf 11275624476)) (node (node (lf 3154485291) (lf 918834391085056044) (lf 3154485291) (lf 3154485291)) (node (lf 990910679371776148) (lf 1130531060959739942) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800663) (lf 1153052358302613552) (lf 8523800663) (lf 8523800663)) (lf 107214464712748))) (node (node (node (lf 13221798021) (lf 95660598870044) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 1144046258828066928) (lf 16308920467) (lf 16308920467)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (lf 3162383)) (node (node (lf 11879440521) (lf 95668786282526) (lf 11879440521) (lf 11879440521)) (node (lf 2105535) (lf 137997836746760) (lf 2105535) (lf 2105535)) (node (lf 1080992018976014504) (lf 1153018271025725452) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490139)) (node (node (lf 1315106069256880132) (lf 1080958479844114476) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980235) (lf 1130522263658627092) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 140748494782500) (lf 1974385) (lf 1974385)) (lf 13087014940)) (node (node (lf 130303739125925) (lf 8855401020266358947884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108004270019068054) (lf 1130522265537675312) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974965) (lf 8707836088069808390212) (lf 974965) (lf 974965)) (lf 900827139535339566))) (node (node (node (lf 10134610055) (lf 98967589584924) (lf 10134610055) (lf 10134610055)) (node (lf 855784546461073558) (lf 138550679928928) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258149) (lf 140754334695542) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 1946329093) (lf 1144008871808172062) (lf 1946329093) (lf 1946329093)) (node (lf 97926681079912863791333380) (lf 698140415009931276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792429613) (lf 792711605111881742) (lf 68726792429613) (lf 68726792429613)) (lf 3342697)) (node (node (lf 1324083581831888902) (lf 918844286421270600) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16040681615) (lf 1062934734277804054) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 972868784883286054) (lf 141303419363565) (lf 141303419363565)) (lf 117660831105054)) (node (node (lf 61026049810447) (lf 900819992709759022) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827037) (lf 1130522266879852612) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 140753058463814) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 13087703136)))) (node (node (node (node (lf 1138823) (lf 1080973874818842696) (lf 1138823) (lf 1138823)) (node (lf 1369155862660497452) (lf 1080959575597514798) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6241755165) (lf 130852286480454) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 9076870070726705397868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 42333143932939) (lf 138550545711132) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466539) (lf 9372026965513663807564) (lf 1466539) (lf 1466539)) (node (lf 7047274535) (lf 7231916385199915925512) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 729109) (lf 12214599710) (lf 729109) (lf 729109)) (node (lf 44535120453641) (lf 1098963530625744908) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 9076861015148939018260) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506557)) (node (node (lf 128104984289447) (lf 7527055302971760164908) (lf 128104984289447) (lf 128104984289447)) (node (lf 16443449555) (lf 140748495478820) (lf 16443449555) (lf 16443449555)) (node (lf 8389566565) (lf 972874282441506864) (lf 8389566565) (lf 8389566565)) (lf 11275075619))) (node (node (node (lf 2483200005) (lf 131952334995552) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 112162266415180) (lf 16174686381) (lf 16174686381)) (node (lf 12986944728738600517712) (lf 138005084799056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 1215997189164187654) (lf 1144026463994478620) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980091053) (lf 1130485978969063432) (lf 16980091053) (lf 16980091053)) (node (lf 13282160193960349040712) (lf 1098953083654291464) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457353)) (node (node (lf 303139) (lf 1144031961552699422) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 140754333843470) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058031) (lf 1153040261929697302) (lf 132507192058031) (lf 132507192058031)) (lf 107214061027356)) (node (node (lf 15772000427) (lf 1135007173199233068) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269854576788) (lf 1130534359494672422) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 135805995245751) (lf 1062957271447289924) (lf 135805995245751) (lf 135805995245751)) (lf 918841537910636588))) (node (node (node (lf 1543577607) (lf 112155286552604) (lf 1543577607) (lf 1543577607)) (node (lf 846776247694688404) (lf 1080973873946427464) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892515) (lf 1130538761970434152) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 1450125) (lf 131952670539806) (lf 1450125) (lf 1450125)) (node (lf 140750240579760) (lf 1130531058946473992) (lf 140750240579760) (lf 140750240579760)) (node (lf 15906726091) (lf 76971183226892) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 99517145063557) (lf 95668786692142) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710733) (lf 1071941933398343700) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913489) (lf 1071946878650286116) (lf 62129856913489) (lf 62129856913489)) (lf 139646432993308)) (node (node (lf 130304812884133) (lf 1135001672419639340) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510288983) (lf 1130533260654116912) (lf 6510288983) (lf 6510288983)) (node (lf 958569) (lf 9076861041537218084932) (lf 958569) (lf 958569)) (lf 1080971124630487086))) (node (node (node (lf 1122313) (lf 94564442800156) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 1144052856032051324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564517) (lf 639585918575034376) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 1237015) (lf 918829986595848222) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 1130494775330652172) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507057873101) (lf 972855590743752718) (lf 132507057873101) (lf 132507057873101)) (lf 3162479)) (node (node (lf 10847144907794593103878) (lf 1144024267790205000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15973564558) (lf 1130538756467507222) (lf 15973564558) (lf 15973564558)) (node (lf 141303419347177) (lf 1044926379995037734) (lf 141303419347177) (lf 141303419347177)) (lf 131954482479134)) (node (node (lf 91277957943850287122169870) (lf 1080963977804906542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810587) (lf 1130533261996294212) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1071975465952673872) (lf 141304224719085) (lf 141304224719085)) (lf 139650057658494)))) (node (node (node (node (lf 1335435) (lf 112161125564492) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 9372026949020989390894) (lf 11879702701) (lf 11879702701)) (node (lf 16980353229) (lf 135250333057094) (lf 16980353229) (lf 16980353229)) (lf 17249067261)) (node (node (lf 9887797121270128132100) (lf 12214599708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 1144031961552781398) (lf 2056363) (lf 2056363)) (node (lf 7986798663) (lf 882780298453483528) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 253979) (lf 918844280247222302) (lf 253979) (lf 253979)) (node (lf 48933703852101) (lf 738675560569667598) (lf 48933703852101) (lf 48933703852101)) (node (lf 9298240007367613317292) (lf 792716002487304214) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408255)) (node (node (lf 128104984289417) (lf 9371729710346070769708) (lf 128104984289417) (lf 128104984289417)) (node (lf 16443482329) (lf 1130511269750145062) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 140749300170800) (lf 16980549861) (lf 16980549861)) (lf 131954482937968))) (node (node (node (lf 10000343173) (lf 138551552344160) (lf 10000343173) (lf 10000343173)) (node (lf 1974449) (lf 117659824554070) (lf 1974449) (lf 1974449)) (node (lf 1585320401323098192) (lf 1130531064315183192) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211529)) (node (node (lf 1171591) (lf 1144031961552699420) (lf 1171591) (lf 1171591)) (node (lf 8523341855) (lf 1130494775062216712) (lf 8523341855) (lf 8523341855)) (node (lf 132506789388457) (lf 1062924286098538504) (lf 132506789388457) (lf 132506789388457)) (lf 3244369)) (node (node (lf 1351843) (lf 1135039055815114782) (lf 1351843) (lf 1351843)) (node (lf 118760746287240) (lf 792718756500865044) (lf 118760746287240) (lf 118760746287240)) (node (lf 17114718443) (lf 1153018272636338212) (lf 17114718443) (lf 17114718443)) (lf 13087719452)) (node (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 65426915254295) (lf 140754334040102) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 972885277557784644) (lf 135805189939383) (lf 135805189939383)) (lf 107213927219244))) (node (node (node (lf 2617368583) (lf 138546786844700) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 1080976072969683020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990851) (lf 1108015261108060268) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 1543675923) (lf 98967589584926) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 972854491232206860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)) (node (node (lf 125906229502117) (lf 109963243749448) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 1130494776001740822) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 9076861023945032040484) (lf 62129722695729) (lf 62129722695729)) (lf 107213926793246)) (node (node (lf 8707655931444491223180) (lf 100067639148590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794713) (lf 1107982275759226928) (lf 794713) (lf 794713)) (node (lf 1024123) (lf 129749620490310) (lf 1024123) (lf 1024123)) (lf 109963243708488))) (node (node (node (lf 11342520453) (lf 100067235446812) (lf 11342520453) (lf 11342520453)) (node (lf 1007679) (lf 9371909869724328706120) (lf 1007679) (lf 1007679)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 118209782145171) (lf 1135002771930857502) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412634141899923931268) (lf 1130511268005314572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307900154029) (lf 1044913185855504398) (lf 130307900154029) (lf 130307900154029)) (lf 3482023)) (node (node (lf 127005875314855) (lf 1135019267558703180) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395977) (lf 792723704772952100) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587504) (lf 9076861025044543668262) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 139651063988254)) (node (node (lf 131403384971407) (lf 900815589428756526) (lf 131403384971407) (lf 131403384971407)) (node (lf 1826971) (lf 1130538759554515012) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 1062977062656868432) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 117660831891542)))) (node (node (node (node (lf 1089541) (lf 1135019269370642508) (lf 1089541) (lf 1089541)) (node (lf 132503030849705) (lf 12215287904) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510338079) (lf 17181925446) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 13758472325) (lf 918844280247222300) (lf 13758472325) (lf 13758472325)) (node (lf 4094009373) (lf 1135039055815114848) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 8707745983091911983112) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 10478164980977407000588) (lf 963882476215304222) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933166948361) (lf 85221681184782) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 882787995034877974) (lf 69826438291503) (lf 69826438291503)) (lf 3539327)) (node (node (lf 1044928033423917192) (lf 98967590010924) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16443449493) (lf 137999850012710) (lf 16443449493) (lf 16443449493)) (node (lf 1135041812513980596) (lf 8781695110963702595632) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 139651064332414))) (node (node (node (lf 11074117765) (lf 1144046259834699888) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 131953475846240) (lf 12148170899) (lf 12148170899)) (node (lf 1892581) (lf 140754334449752) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 9597722761) (lf 1135039055815114780) (lf 9597722761) (lf 9597722761)) (node (lf 12819292335) (lf 1130511267736879112) (lf 12819292335) (lf 12819292335)) (node (lf 1080992019110461608) (lf 1153049057083326472) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408215)) (node (node (lf 1351717) (lf 98967590600748) (lf 1351717) (lf 1351717)) (node (lf 1044953874296242312) (lf 85222083837972) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203773452463) (lf 8560172045895129923620) (lf 140203773452463) (lf 140203773452463)) (lf 117653515821084)) (node (node (lf 59926403915789) (lf 8855355984270085161004) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415255) (lf 138000521019440) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 1098986069003206724) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1135014320024813612))) (node (node (node (lf 4765048839) (lf 11275075612) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418967) (lf 1080981570527821910) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876069) (lf 1108016360619688046) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 12013723795) (lf 963864884028997662) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 140747891343368) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 1153051256375050252) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)) (node (node (lf 8412490009117514285188) (lf 109963377967176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 990904631520952460) (lf 137998776188950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510795824) (lf 882796791798988838) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 109964249595934)) (node (node (lf 1433647) (lf 98967724228654) (lf 1433647) (lf 1433647)) (node (lf 778333) (lf 107762541969476) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 1044953867785797702) (lf 2056435) (lf 2056435)) (lf 117659824472099))) (node (node (node (lf 1006739467) (lf 95663954444316) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 9372081006510169096264) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 675614716265152520) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 117659959222418) (lf 112162266251294) (lf 117659959222418) (lf 117659959222418)) (node (lf 12027736550504384708614) (lf 137998105182220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 1153052356020912142) (lf 139104396091597) (lf 139104396091597)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 1144031964371599446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271052884082760) (lf 137999715713060) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1990771) (lf 7969876242132420296752) (lf 1990771) (lf 1990771)) (lf 107214062026798)) (node (node (lf 8781442908838841073806) (lf 918829987938271278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056395) (lf 10402529350) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 1099008059235991632) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 138550680248444))))))
set_option maxRecDepth 524288 in
private def p28401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130a055c191032e34cc69a80ab1a22032c3218cc28157126c02f82d51e2e19cc06580c50d2a330c67086ab00fe02ac07a82fc9e6f02bc77086a68d470fe41f983c08c873cd4311c49b00be04c416a81e100fe05ac33686730e061a5431186ab05fa0ec476880fd1a160354014800485cf34cc06880c51a6a33840f0895f129a3b4c15f828f03f507c67898d3b005a128416a84c308e635341ab82e70d321a7438086f90d46190c0f88d35037a025c03f8f35818a3382754cea90cd53cce14081fa9e1f3c3c6a74f13894206441988f12887710ec21c816c9e4f0b6c0208f269de334cc7788f169e6339e477f8f1a9e5f0d0c1b84f2d899613aa34dc69b09893cae226844f00393ca616a8ee91e2e3bfe77f86a8892f125c17d4f2786b60bda792c42708050ba616982e883e307c46a7852189260bea0c3c521030d3bc6778867284c7014c17d425d84ba098c14d46fb88723ab2290cd411dde10e429045a9892e0b5477483b90d5216a436586fa9e3304e40c24f1388ee130a34dc5751aa917e609880511e31061e0c38d331a823c8c7898eee830f3bbc6a584a1030e350402982d508e63c4c03886370e061a6c2fc4f2389363ab22fccf211d4617e2790c56f1aa93c7e169802705d13c760d9829a9e3704c478cc49902d9061e6a68d411dde061c6a54f178262126c0b641879e26061c6a98f15892e3ab22fcc2e91a75061e78a8d3300a63c4c038863d0d2a1bcc0c38f008a433c4c7564187894204e413283bf030a061c2de818f03be17e469a8d550c0a353c265854d0926148278ac0531e133c4c78480709e27009c0118d0b073a34ea788c0231d593c3e2b48d549e1b07840b54f0b8d523bfc0b54f098c7a1a543558ebc9cf30b5424b83b305f907c60f88e789e0f0e141e54f05873a342a781c3bf07b91a9672886a49dd71c0c7754f01820e344277fc6cb0ce13b2625186051d923bf622885449df70bec77cce9f0dc13bde0f1816a9deb0b4c23682e89de718f4778c6950d560bea777c1111a910f263028d5485f30b5417c43c7878e0fc41e44eed8b0a120422e4eeb8d360ba2774c49707720bf2773c6cb0c7509be031807c84db09b4143826e9dcb11d42614edb82623b6a055c13103c205ac0558ee38cde3b8637c86489dbf002400380fa9dbb001c07e4edb891e016c0b64259829e03ac12ac25904fe095276cc1170bb2107415b85ff0e2604a272dc427078104061618e5a81ff0fb41f382c10c1d0046080801101fd145e1a1836c81db037407645138a2e11042894ed78e1a19ee37b867a87270e4c2014ed58b0a167a769c2bf04cd3b4606e80fc9c3f10fc220854483df07bc2ec8e1e8dcf1a543734ecf88fa39022e0c7010d460bea0a2c12f005606fc0a245bd8b7a112c2e04d939b2636542a48d909d9b04e4765c4a7030d1c7e15d8e888d271c7c13d86970d253b2625186050b753b1e2dd85b904ca0f0a762c3870b113b0e09d81ad00393b0630285449d5b014c7564ebf8026117275ec49b05f70b5417d4ebb85aa017c17e4eb9847a0a6a75bc139094a117275ac6d90c693a961878ea48cc701c433187030c6d1a1e37c86869d6712bc0b58eb18db21b82754c7010d053a967528ea900e13abe74f86b29d5b0b5417d8eab80e21a8c754c7010c693a9e193830d15853a96098866b02d93a8e19684bc8e0f127425f462b8e0e18ac37ec6cf086118b631686fc9d430b4c1734e9f8e021a8a74ec3ef08020d7a74dc12f0289179e2eb85e68bcb175c2f24e9985a6119418c82e69d2f39543324e958b3617ca749c41305da0d7a748c5dd085216d43074e8f8b2e164422e4e8d8bb2169c2fd4e8b854213a42f54e89835608541004e87857a1842742c3bd0d82196a2fac4170be93a0e2ed85f30bea161423d845c9d0310cc3008e7f8ca61b32325c6ff0c9539f616186129cf7119c0a24e79827212840c781829cef091414d4e7588260d82739c23d04d1184e2ee86129ce30b6c09b804700392cb620984028ddf1c043774b2b965a2cac2014e6f9c9a1b8a736c485008e0bda34fc6cb0d3d393638186628cd316142df46298c5219a2044c11b0111195e72686569cd70d0c1af4e6982960072730ce610cad399e28c82008c67195c31986cd086539962ee8187094a129c3094e638272061a06fc0df01f5398638a86cc9cbf104c1d34e5d9c9e10ca72dc5dd0856150c3084e5989b2070272bc69d1cab1be432146eb8df21baa729c5db0be93946381869a8cf31c2433c4e4f9c361b3a726c7150e091b0631686c09c97086c1674e498d3e1b2c3334e47882e0d8a722c2a71c6918362ee860c9c871a6c38186e29c8313342874e3f835607f2263c49f09791316262843f098d38f621a870e8deb022c26c8e348c5f18bc37a4e2b853e38aa71dc6530e0938e61c4801c9c6f04ec09e829a9c6b06ac0ec4e338bb60abc28585f69c47175c711464f8e12193a718c1490556074a717c2dd05be100a716c4e1038538ae20884e10bd538a611e8e2783560aac14d4e25822a10440904e23882217a2710c6610db31c0433546218c421b6421e4e1f8c021c6c33fc6f70cfd19f638a867c9c3b037400e4e1b8e121c1a70cc7150cad1c4e38e865d8dae1972329c7150e2518c604581d8886f0aac0ea44358c62194a1efc43707be10d270bc4d7052a100a70ac34906d5) (q (ReplayFast.packedGroup 6 0x11841c846f1892639f2335c32d0cd516a602e85a88dbf04e473246dd8bc2385a36bc2a11c5919262a686488877016c21d46d585b63bb2365c05f1e511b2616a8ee88d8f04bc73d46c58bae3a2a35ec5db1d291aee2108e8c8bdb11dc7514121822a0482092c117024904ae08b812a85d7175c2f64143825e050a0a0c12f0281051e097814682470454091411d822a047208fc115023d0b8e16982e285cb0b4c172416785a60baa094c1170251049e08b8126826304c40b342fd85aa0bf20b5c13102d505a609881688bfb17642fe46038bb2180a2ffc5d90bfd17ee2ec85fa8d2f175c71545e98bae17a217fc2d505fd17ae2eb85ea8c031764300465f8d2e197a32ac6970ca91a4636b86908d631b5c36a46958dae1ac211dc695047518f634a863c8c4f1b2c31346a98d961aa2322c6cb0c891abe37b86ae8d5b1bfc356468f8e121a3a33ac7090ce91896378862483531be40d446b78df21ada320c7030c811a2638086888c3f1c0430f443d8dbe10f235cc6dd08790f9636483e48d231b1c1f2468f8d8a0f921c1c6bd07051a2e35d83828d131ae41c1427b8d2209ea33ac68f04f508ee345823a8c4b1a2411d41a98cea06a2002c6250009187e30f80048c4f189c0024e3388a2143a290c0590a41388e02f8f169aa3177c762414588d605126a5c05f1d7917d62ed85f49a93177474340e1823203822c4c5df0b1106d609d81b48c171774305460f8bba183a308c5dd0c21060e09c8182830304e40c04163826e058a0b0c13702c1057609b815c82bf04dc0af417f827205fa26bc5e109ad17ce2ed85f28be3176c2f84249827a09222fbc5db0bed35061518e2285ef0b6c17b43c988560f2269dc2c11d21344616d8e6c8db7105c7194623851e0a2413440358c46350401a80591e69077600e844d0305075e0eb828103b90fa61f58370875f03440cd4035806a35041d783e906020c441838d491a760e6c6a885c50db50fa61d780351a82123477880350ba6352c6a443af9a220fa401a85d3075d3bde23e8f269c530afc7144d53818a0dba339c6950ce5352e2e48d53094e0efc1328d4a9dd70d0c1b04d4f8946353a759c13103c615447594ecb80760cbc1374ea99df212ba645c3f907950e8616a8c8a87270e841c94e8185a61194775416d826205b273ec1310a4207a47854d55891a3bca6a7c6050b713536035813904ca3b2a6a5c0350b9e16fc2c28d509a6b123417d4c8b876a0bf2311cc8b0222188a699c1311ded188e64583af0c45342e2478eee875f352401a85cf075d3386232848b0aa212ba379c48d1df51b9e17680a28db73c0c6a9463b8dca1b2c31d80708d370e7419c45718c7a1b9c25744c98dce18f21e4c5431cf90e462ab84ae86cb0e44201418588260ea20b7c41d1d0100d66a0818506ca322c0328d330936018c688804b05aa352c78b86730d2a1aac0b78d49006a127c782416f830a018c0848d10806b06141b28c8b00c6344401a8d35079234ec1ce83e8806b35040c2836519160194699849b02620184670804b006a0c046a58197098a151c2b585711a9e35340f484cb1e4205ba1e4c18506ca322c0328d3300c634446a0849b00960b5478b86730d2a1aac7828185009635041b28c8b00ca34cc78b86730d2a1bcc355806119c2078424d8d4b099211cc6a6869b1a9e0f2422182d51e1216e234dc4cb0a9a148a264c18506ca322c0258d4100ca34cc78b86730d2a1bcc33687030db6018467081e1093604c4009801505aa00d41808d4b097a13242bf85851aa211b421e8d550ad215bc78044c98a8e117426485231e1d0d9601a8d4106260d946a443738686100a1b7c36f07e60dca335c03b00f9191e38086468c9306f423483571e590836754820c830b350401a83011a9619246a4831319161a6c0c28d331a92352c24d805f05aa19ac24f8d5307663c6c33986950d560bfa335c1851a66352401a831319160c1469d8d4b08ee0c0469a849b00be04c425e8f0d19c207840b5866b0e021a0c6854f0d806a35241898f0c8c93350401a83011a9619247988c8b0d37065c34d4f39806e01f2798c3651a813c862918cc38ce61a543794649830a0d946458d331a6a126c02f81311e4233840f0816b0cde1be432480af00fe330a790c3651e1b03146454f0987620bfa782cd5307720bfa685c5471a963c841068d4d037a330a38ac42b1c5d0d961b280348c47042c68541858c4606146a44623806a352c189830519163c4c69d41859a96188c0c28d530e2a11d42e38d508c4734446a580350602041c64581910c451c566a584a1006a0c0478284c28d1b1c54346827a830b352c2508139006a09940c28f058322322c1b2c3091a76042c782418788260d9201ac035030e352a661c0cb19853c066a784cb1a993bbe0988f0c85cf16142dc41879dde018c688818700ca018c199807305cd3bbe6a08c8b1dde012c780806b1e1234ca771c473099a15942884e7988720bea321cee3015d188e03e803707d3041468543af873e35421d5c3ab07d20eba0f8c05f1e61061e0848d4881570a9c0e94035830e322c6a58d41015600d41998d49021234440658cc301a2031469a8ce10c4601fc02c8139094206140c1826503be354c79b8e78806b01f401b80351a16330c0828d1101a2031469a8ce100b207c4311c6231a6507c625081f108be) (ReplayFast.packedGroup 6 0x3c4602c8cc1073a3c446874fa188ce3df27cfc4651d2b01c474a86368423123418a802508ce08427cec1b50535135626a81b49ecb3d946984f9b804a01c272bc4670916154472b8f7c9f33014c6f44f7b9f2a381a754c02100e115c6010848b0a9e08462b88070815f08447058059198202bc1938e009c1f01640388cc0815f37a470782111c16122c02c8cc100a63ab400f80270046373c6878e010a9e368c05784631ef60cf22e6c3a30b9a381a6d1c48b1d5133766ab847105d1084602c8cc11bd23c0c7078de919ba368c1088f531aed08467cc8dcf1c1e37a424980591982084462c8c5700d23e6c6ab80251d593e6e0238f629f33383c6f4849300b233047b9c0271d593d8e0c68f629a671254699421199fa01646608211004e008c6e78d0f073a3dca7cbc4750979084666e8da31c1e079402c8cc1009a3e4431c86870422154c7004f9180b23304789807099bb3374789cf131bd13e162388ea09c2712540108f8499bb383c709818f1aee125402c8cc1019e3e4466e4f9388de051a709cf931c253e5602c811119813e4e18080591982033c66e8f931c1d3af62388ebc9f2737a47c7c4931f1d3e466f48f8f80423ab27c6c23d01bd0d161a284d69f1708f41354f899a1e01640858cc09f0f042c6874f8583d23e0e0388eb502d53b1e2498eac9c273b1c7094f819ca20b927bfc6a905f53dce0888e069ee301ac7b14f6580b2041c6604f1380b23304781c30f1c013b962ad830d095d3b2e30f863f012d0166772805901963c4a02cc059073a3b2c7814f1399ba380402c8f130666373c0c383531f02259a781cf731a613b9678981911aee3dc477280d11b46015c7b28f029ee704146874f6d87620f72789ce0b1e263802782c0571e093c4e0688da300b2173c708839b1b9e3b9418c855b1d5e3db2772cee51c1612346f44ee59c023b947bf8d769dcb0164199848918b2315c0328f1303223dcc6e78f391dca09544ab8f81860637a27bfc49b1bd13d960658f649efb00ac0dc8e9a9ef70e7c7084f79866600e40ca826e9eeb0ec417f4ef5873e343a748c23d057e09aa2e6c5cd1c2134f601c807c87030aac71a40758142061a02cc3811aae381c6f48e911c160c440658059031635dc7b880d11a7a368a02cc0590702355c01c8cdd00ea05841558f7480eb381c6f48e911c160c4424680750702355c01c84850906373c708802d1dea1a6474f83a104de34c27bac05901a238d47038de91d22382c18880750702355c01c8da31eee35dc7ba8f709eef019403e4f7583c22532748cde91c0e3a441858e009d233dc41c08d57032a11e403a8de901a2032c7484f73832a00e40328f629d23368c66e807f1e6e383c24e84c280b301d46f483811aae00e470380d11b4603140658cfd1c02337402c830b1d22382c0ca8f0988f2057a748c48d0ab60bec35986a71b9e1adc7488d1080eb37a4784807b00ea0c041c08d57007203446d18c5918ae0cd47b18d771a7a3dc60628cfc9e130cc47b88e0a9caf393437184ae870303147008cfd1cae381c1eb838100b237a21c0c3811ee23c247054f718ba6381a784cf0908260d0c06583609e4b0e14792438181a2368c18083311bd20e047054f6f88263baa72bcdcf006611c470380d11b4603140658cfd1c02337418b81b906a601fc72b4f6d819633727b5c03308e23da61748f678d4218a40a34f179e2e12ba7b2c07f19b93bee24e8efa9ec7128423c8f619e32060c0b08e2902bd3d7e24281609ebb0a240ec4f5b890a057a7acc1cb02bd3d5e2138f2e9eab00cc1744d0b891e342a7a9c49b00be078c3394f518a0615da7a7ce6b06860f9c1b540af891a0c3417d86a71d3e1adc37080ae83f307e47a6c4a51cc51c260fc87089d5f3abc736436587320d921d0c05d074119a625382650cd1072636684308107072426880829e970d342864f4985720b3a359c02d06a61aca73cc4310d1e1b3a359c37f0d6a1acc7288e9f1cf13cde02c852103ca3cda7a3c23d049d3d1625381829e870e8c1284f418366117279fc3f708020db279ec1e50a453cee26a8083810606d279ac46900fe00b40de8e57812e395c7504f3186a23a62774cee906fd3ca62098f2786860d7269fc2c10535342e685855b1a7d3aa617d854f1d513c5e3708e9f1a951b5626686d49e1f0d0c7494f0d81d20382736c02d1cd93c2e2c28d4e9c87390c1714f0182da3bfc17e40af86fe12bc1a68f00800b00140574f09807611dc17b4f0580fe3c0e0f086429e03117c17b4efb8ad212f277cc49f05cd3b8621c8ea0800b3b8400246a58d4a0bf2778c3a71ddb0fe41af4ee98d6e1a72763c57509893b165be8b7f08053af61a98ea09cf339e47504eb392d2259c1bd896a9d630d4c4b34eaf9c863a1a69fceb11d0d34e669f8d45063234e2752ce8708ca00c4751c6e31d2b39441744e91869a0dfa746c34b06e1342e02b8d0a9d17123c0b54e8788ca12ba1c0c48d0ab60bec75783809cfb352c73dceff1c4539b61a98e989a7f0c341818d3e9a7b016469e46738ce6352a732c47d05ed38b61f883f906d938ae2b284bc9c2f386c34b4d3d9a96126c0f086738d5619cc0b54709894a060a381c7031a860c0c69e4703862e0c2c69c46ff87ce1bfa321c64302d51c062658f208dff0fac1b6449989323a9237cc4a71d8d1bde2478eb28723))) (q (q (ReplayFast.packedGroup 6 0x3a8c2b88aa718162bb40c1848909423f4458145718a9a06f42b8835708d219244c789bf0dda078c34f8ea11faa2ad418d8b9c9fab060c25085768ae306f455e893d172a060c2508bdf17d2014c18a84610ae22f8a49ec1e312793a8e021803902360464738801f1d463f5455e8fdb82162cea7eac35708d219243768fd38d3e059a751c54d099600e45538c0b15da0634581848b1fa1302e0f1849500a23c840b54b2b88020fdc1b546e58dca3f4c58346e5837206f45c345c18b8207940f08bac8b8310041fb83ef07fa2c640f18b2a82a70a0c14a81d908020fbc0a98bcd15e217041b08b77037e1eb41aa8bc08b832bc45e68283052a0764200811907de046c09b8e7108b200741b18bb906ae11a40168bbd0b822014750807b0d422ae431e8fd48b830c1c1848bc9032a2ae222cc1190236302a0a9c6e505060a540ec8ea308020fbc1b081190236054c0de87ad17520d5416d8e71173a2ffc00e80350936017c223814505ee198418085c082a7046408d8afd0ab23f6c57481bb0f5a2ea416d801d08b2111c22784550ef21ee417b807b02a53f6e57c8afd0232046c09b8e71003a2bd45d483030f1620744028fd980f612ec19c4c419d6a01c2605c15f026e111400e47ad8232046c3d687af00392ea65d4835506a22bd25d4cafd06ae2f8a372c283052a0764751811902362ea4372801d18822fb4605849b160e04dc5c381b90ef200ac2238fd905ee0c04756807b15a13f6620083ef06c13106141829503b204dc5c38b07037210041f782e106c63f643d646e585060a540ec8ea3160e10041f782db06c62fb43728fdb170d1b965d48c0b09360b6c5f6802d088a057c3728c41032a2b447bfc3091d591b965d48c0b00be126c16d8bed060e11947bf849b0dca3b946144ea3880204641f7811b0272007416d844506c63a8c5838bed181600b47ee8b8702be062c0c68ad118820c847efc48d1d593f7616d8bed1fb706e43d78fd986a630a27eac05300e13a8e1f7840105b60d8c75183ef08020b6c1b181bb0f5e3f5457a835115f93f5e0888b009fab0b6c7ea4ea3888a0b6c75181bd0f5e3f561ab835517c53a8e57a8af915d211a40af818b031a2a9c58180270642155c2468ea3095d3f4e0dd8ae89fa3046c08c8e7115ea00e40218aa715c60c847524fcf81ea049a35ec415055a1af20cec0950245054e25d819d026e00740a9845c89f713bc27d845c9f9b0b7c1e144d38bc2134c2014163849a058a7e5c1b104013f2616d82dd06b93f1e2c9859908b90f161fc83f307893f160958fbd9cc210c210fc21f1f793f0e3298e19056e3ea40958519014a0dd2645c42719160dd276cc385084e0f6c72d83c30b4203bc76c4fc19b7232d41848dd4997f0c6c18c8cbe9f7f370c65183271b993ef60b881fe9f7702dc1b741638906058a101c54303ff080c14481fe9aef02e429a822504011b162038d770d893ee627f835c9f6f05c41364fb58c4607f27d9c47902c527e611b822113f13ec609f81c08303129c0c04faf8552394a7d6c06902fd3eae28d8fa9856e10943004fa788fe057a6f4c0e31bd13bf62258efc9f4b10342f54e67814a399a7d1c42b1a91070e0d3820903853e8620686c49f3314d405c83709f2b0d2c05980889f2317bc0eb4e6582f63b4a278c4fd09e21172210c4211cc93e260a4823f049d3d9604e8f649f0f06ac10b80b90a860b0c1004f738292093a7b8c51b0c013d9604c801c9eab08a40a481989e2708f41294f0387e60d8234ac5a101de09b21acc69506b13c0625281809de7194c30040e184860e240704e658b4e17fa70ec2a3082213642f54e118292382c2f781d49c1705241284e01870a0f0a6f4c58b04a5373e034801c9aef1c3c358842c9aaf02e438f4d1589c21a5c76b81c09a1f0ad415b88ec99bb1c4c0954cc1851e07521c7c38f08051a5634a870e98fb074c63cc1af0a1931660228e6498af03bc2d0826a8b9b238c04a885480b705c40fd404f809e016c02f805d18f1016e0278c8d00b631f2027c04f00a2014c68a443b88e23df21b4c4790072057a057c0671c39016621d80af00b2330462c8c5706d20d9c2e680270046373c1c98d0e8b9b17346f48059198238041878e0b00e117366f48059198238041878e0b0b9a337431b86351c9a3a7c6a582fb1aee10e40c68d57004a051a707c49b02d5198e3318f7c9c1701647cc8cc08b9b01646608f991bd201646608e0f004e373c0118d0f1c160e742e64e0f80b233047058315091a3bcc70741f980d207e2703c0250cc63e82698c49d0ad212fa66ec059198233747818de899bb33746f44cfd87623c0266ec0af08761c2473e8d768e1301a4384443b9e2601646608cfd009a3d946e7802700e218dc7288f890876010c66e443b9e2601646608cfd009a3d946e7802700e218dc7288f8908763d546ab82e9049a11b4708443b9e2601646608cfd009a3d946e7802700e218d436c86371ca23e247038d7701da34c421d82e89ecb3dcc7c44f1188ce009431b8ef59c9a051a703c05919823c446ab802519fa01347c886371c9a3e4c708811102163bd47034f5588e23d52788c05919823c447058c5918ae06347b28f7100863e1a7bdc043090609340b04f119e2237a27b9c39d1ef53c4602c8cc1062a12347ca8e071ee63c446e74f73891a016466083151ee5) (ReplayFast.packedGroup 6 0x2c5a2b8cbbd0ae20c2c5e045718ae22ae4578813705060a540e9840107de1de43938783012a0cc41af8788969704e45c98b438db2388a2b8caf1026e2ddc015813917260114564815300a215c418080710c6a3a7c6a58bbc9593046408d8f2a8dcb1acc2a384be89d7112428a410d879a0e9a022c10d008a2ae40888bc4808b043402283ef07fa13aa086c0451772007c578810d09122ef47bf8ab906662f0474e8353060601dc4b3410d808a2ee40a98af1052a0a0c086803700862ae40e98ac90dca2f42564c47308020fbc2b284cd06be1442086c0451772007c0a98af1021a2b241808333177a2f0455c805306a62cfe0388f810c6d04360228bb915e22f44086803915721b965e0831b1f1e2ef2086c04502a611cc0248333097a0cfc0a9404582a611cc01d8045021a0cb43728b17867e12f2564c4731c5526fe5de849b061e3ab2372cb37157212242508b93177a01440818b590dca0ec471186710d520bfa372c11901f915c623984c1067f15bc5ed415382a60cfc2b88bb9021a011c0228af1179a2ddc0df8283052a076420083ef05220d845e083550736095c4cd410d808a2cdc01d810d157115c619f8af1179a054c2b881bf0dca2dda086c10d1789251e24183ac8ae30cfc0a985710dcb00e40218ab902162cda2b8c33f15e22f341ab846902a62ddc00f8e9b1fa6199a28fc0a51e7d0cfe19f81530a3e2b4401c8283052a07642b88bed160e1b9461483ef08020d8c1a989468a3f0cfc0a9857117da007c58389bf170e010c28f49bf8876199c34f89bf1d7a30a24dfc31b185115c601d804515a2147e0858b4a867f054c2b8833f07fa0fbc01d84eb806e0e9a19fc57105060a540ec815309d6147c19f8b168dbb01fc04b433f959206f4141829503b210041f78361158a15641aa89bf0dba2cfc1708b4f067d2cfe1798abc8dbb26cc1858ac08ae30a0c14a81d902a613ac28f8b17037a007c20083ef167e0d84562855906aa26fc2b886dd157a2d0c4d98ac1061a2b345a7c56915bd2d0e235832d159a2b042468ee51cde05122b8c1bd06aa15642348b43060215c25a1c9b306062b0259fcb1708020fbc01d8363007606f45d48947806e00e41418291128d2c5e200828307de0a44553803b007200dc1b186e51752251e127899a8ae33ba4750451f8a3e2be428f81530ae20c3c57e4571803e014c03886371ca239344a38ae908d615c24a3c01f0232046c7388af508d22ea475045718dca3a6c574451f8ae2251c2b8840107de0d8428f815305060a540ec8bff037a01bc58b8327180d24f617989b28ae310041f783610a3e06f4037815305060a540ec8571127a0c3c58bc9b305e60ce249ec05300de046408d8c250aae084418a8035136639c419c457180a60d545d48c25008e155c10880348a3f06f42758153003e0a0c14a81d908020fbc148851f027e04bc2358f7d0cc215c41b0893d05aa014c3318309061e2f8c02282571686219c4cd808f01ca187a49ec571093a007c58b893d0ad2306a58bc46b1efa199472a81bd0cc6000c04b894786aa2ffa49ec46b1efa199c34f801f127a17b47518bde927b0fbc1fe8c03063e24f45ef457188d63df43328e55037a007c2b880970006198c18084751df630cc1878c1a8ae32ea4022835507362d0c0868c208a3f06f40a98283052a0764200811907de046c28f8571128e39c4021814f06c6266c1ab8fda928f01bc0cc493d808a0ea22b8c1bd09d60a0c14a81d90ae22e3c2b489470ab200d22b8c4eb05060a540ec840102320fbc08d8e7108f20d8c0de893c8a3f06f4275815305060a540ec840102320fbc08d851f0ae239c423c8363127b250c698835717f115c638485708a3f054c0c6851f0c721adc01a8b7d0ab20d54187837e8ae32c5c03f81bd003e147c31b8641012e0d5c2b847a586ae3cd2376c6ed0d3e3a82275c295051613ac05c82008dbb1b74023803b15611b7655e803916f51a1e0858b3e8ae32dec022810b166513ae2b88fd109d62ac40a98b4f0a9a1b9428f863904271a1c109457f883e3f1228fc01f08020fdc1f783fd0a3e01c40298ec48a3f042c599804516f60c245be44eb88d6147c7e881530ae22d3c2a684cb0dca051433286eb09d60d54562851f02a615c45a784cb0dca153423581450cca1bac27583551752054c022810b1685147e7e88283052a07640a98571169e153437283ef07ee10041fe86dd003e2ba4553846b1d36198436c893d0a3e2bb40288d328a3f132c2a68ae908d6007c74d8e4d0dc61984097800b001a0a0c1488fd516061284731851f15ea0b4c3d286210afe117423a84b704a226823d2c49315f1147e574812f001600341418291008a11dc127845d0afe1e944c586210922147c58985ad13493f5624584af062a2be249ec283052a076449e89471faa2bb27e8c1530ae22d3c3728fd115d211ac01d854d0996007c7ee8e9a9fa30fbc200815300760d8c141829503b215c45a7854d09961b947e8846b028a3f7633286eb175213aa7e8c03b16f60d5c03b8942969f2e2c2358b0b028a199c34f8fd10076011456a810b169d3f46585801f17e23a8e1ab81668ae3054c141829503b2100408c83ef023639c41b1857117e22c2c1ab81bd1286053c4cd4c0b8942060a2b8c3ef0802046c08c8e7106c6054c01c801f05060a540ec84cb0a9a)) (q (ReplayFast.packedGroup 6 0x122c4d9847308020a5408c828307ee046c177834d0c82198c1b5836d0aca3b8c0e98e71136e025c359835317be3c8c5ca46b395f23c8c57646638232046c5648e71162d1906177834d008a122c4d9815308020a5408c828307ee046c5538353157a39c40e98b5885df054c022848b136611cc200811907ee0fbc08d8663154e2b041778ab11ce20d7c55e802d06062cac26685650a1a0db456f85ef15b211b475086991d3e352c55a8097831a1c22001c303005a0dfc35986b50006190404b42ef88020fdc1b58283052a04fc0e9804502a6122c4d984730802159424e8ee31d3a0bbc7498199098118ee239863a8cc7054c022848b136611cc3318301061e1de4607863b8aca18ea3bcc40107ee14641b54663808a122c4d9866315f2014c08c811b0ef22ba47388b1715ea1bee03886371ca21bec750477980a6054c2398045052a0a0c09f802503a601c431b86350c72394474f86b71f0a2bd45668b0b0aca3b8c1778d4b15d9198e022848b1366054c200829505060fbc0108959027e2c6c0e9866306be2f7c7718f8f17e1198e511895905060a5409f81d30ef2198c49e87ac8cc70b6c1418295027e074c0228153091626cc239811902360bd400e813908aa1ea425d850f0ef600845cc8c1b00a217bc331846f18251dee0108053169d1de608c811b0ef2250c3bd8941137e3a724acc045091626cc0a98401052a0a0c1fb83ef07fa25640e98ec500a600842398f8f00e22e2c31a85651dc63a7c5ba495994460084022848b1366100408c83ef023639c41af8b7d17be25640c68b9900a22cfa4acc11b023204dc4a1878b003a05544ac4b7d8042014c7558053023604647388021008a122c4d980710c6e39445c3818d16f92e1e069840107ee352c17d843906d63a843848b9496fb352c17d8ee117292b362a9837e9447288c31a8e9f0c6e01140dc81b70042054c24589b308e62b347c78b7d171615947718b759d3a0bbc6a58b7485df0b6c24e8119023604e400e82ef09792df60db840102320fdc1f7811b1ce20d7c5accee306d52b360dc811902362df47388f8117bd288e02281b9036e122c4d98ea900a601445cc8b7d031a116402186869367046408d8b03159a30946038021061e014c5ac89b303722e0c7388b3f17d126ce5818acd184a301c5ac830f080204641f7811b170e2e0c09b8e7106be0ce44d98805003a05545114b8780a60c3c0108b4e96b3014c18780210232046c1a98be91ce22e0c5a7c6fb0cc52c6e18d8b1a9697041c5734b3780e23ad46994b1b8876392475e4b1995da2eb45cc8a7116312c5e010802715e92b5674b8096959300940108ae8936f0c044db83090c76301a4dbc30117d218ee24e84bc8917122c31d8ac5061a2b0231dc63b09151ee63dc8321064e2f8a3dccac506322af2109c2130cc918ee193831517fd122e022848b0c762bf42ad87b88c7701142458119023600844db8e710c76156c5ff8be300a63e7a4dbc045091626dc255840107ee0fbc1fe8ec51c0e395c028804d181e2e6458f81a30e1108465ef821116f518ee01084ab080204641f7811b1ce20d7c19c863b15733f7c5ef463b80422ae45ff848d00a618ea55cc1370232046c1a9880512ce00740a78a228f73046408d8af90f7212340298e7115ea009c31dc63b1d0d26de0108fde8f732ba457c821180a60842245c9b715aa122c02285510f722af45538eaf15891bde02f86f694e301fc79b49b782a62b7c2b387b9157a2a9c255804508020fbc562835f0ab60d4c19c8a708f732a9c0228153052a0464141811b1ce2074c55881b91cae2b5426687b90ace2b7a3dcc47d05b6046408d8511158a156c4db87b9137f0bbc00e47218ace143a2b8c571094a128c5d9457198be129c5d6412d80a60bf2046c4cd1d6d01160228bc90ba601145e4808d025a15c455c8327178115c601d8bb906322f02096c04517920234372801f15e204b401d803917722ddc5e08f671cd904b60228bc9011a1b9400f8ab9025a15c403846e588ca119c5dc804716ed15c631b8e4d1ca2007c1748bb9008e051c5bb433f85d22ee2096c053177902365e2804517922bc408c811b1782023400e813702722ddc5c9802b08ce123c096833f095e3bd4371433f861a2ef2096c153008a2f2408d8119011a0074223845505060a5409b81d302722e4c247812d095a2f2409b8b7702722e4c578802b067e2ae40288f1100e10cfe09b8139065e066c3c1412d97822bc420083ef17720d7c18c8eaf0a8e1442046cbc1008a2f24578815308020fbc16d844508a62ee41af808d0a8e14345ed85ef0b9e2f52046ce6d0d3a1adc1a9831906fd01165788153080204641f7811b08e60114564808d003a0b6c5dc8bbd17820d7c1a98303100a04b45e283331572014c19f84bb0dc90cfe2298473052a0a0c28881d305b62ee45de8303097e063473e8b92825b0b6c229847307de0ff41e68bdb0ade14342f783a4811b15c45e28283052a04dc0e9845502a611cc578840107de2f04046835f067e1442046c13716ee00ac1418291073a2cdc1cd8bd504ae11bc39887a3011a1c843988139172604dc5bb812d137e051c55c8667018a2c6c07280570c4d15c6578813716ee00ac141829503a611540228ac902a611cc2b88b17060212ec2888e9d06622ef455c8053169618d40384b1788e6) (ReplayFast.packedGroup 6 0xa8c68a416f8bb205ba2e0c3070b81190e02b864295d30c346d14ae7891a3b92571c3191d5d2b7e18c8d0a95b3015c7094ad1856a3dc2566c4231f9d2b261558e0a805f00bc0a04abd80ce03f255cc0571ddd1a2e16c868a8d130b64344438385b20e0a11dc1350475189609a8624835304cc0d44ab5853e06724dfc425137d19ce15186729563018c7684669877e19a2364c05d0d912a9e0238f5a86d306541b44a23880e0dec219419d881e06724dfc2b70bfd26ce15184110c9e386c0908de91a81250e0b88ed28f7308fc35347a98c32352237dc41b081610c237bce8502511bc621180f502511b9620f85d9086605bc36685191c321c7c052812a8dab10c435bce7f0bfd016e15f805a8d4f07f410080811b9d1a961558cc104a11a1e15581491982382a339c411024519ae09186550e2217aa31dc0691d9918e6319812a8b831234013846507a61a94174457180ca0644335452188260d0c792448b893e130a1d0c3d907ae0f4c539404d8232046c026415d82a6007c0e6847f05060a444a1825302b90cfe3e38543102505a60f18168803f0cfc00f86cb09150cfe3d4877a8423017c108428b80be1bc205ec0cb0331012e01984711d35007e0a9801f00960c042e0404b8d960e84145804517fe0cfc0258013002a054c00f847315f2008403886350db23cfc0348b991a66303c2668565093a143405e845c867f0d34022804b05160e8400f815315f2008403886350c721b6435b833f093a3cfc0348b99183615c478d8c16867f2b34607428b8516008401186cb162e2b8c1ce8fd685171b2c145432d802a3afa145c153003e11cc022801500260cfc2668565093a117419680bd817a133414183ef05161814741432d808a054c00f863b067e3cfc033806908e613342b2805300e218d474f850d00a63c8c17c8e9d16aa0ed41968ba0867f014c03886350db201141d0833f0a4201ac75684930d4d18ee00f81530b8318ec595452193661704707433f808a01a4791833e817b10041fb80bd0a890e8600f8153177a14841d086d517a21b2c02286730d0d1b560a983a1177a148476343a180420e8457846cb88020fdc363c0c106d91a1e78a8bd68ce712745ed857188020fdc55380bd817a0db2290c30f17810dfe060804486b702e40fd433f9d8e2eb2108c49b0ce5007e037815306fe007c1808ef70f72007c1bf815306023bdc5f4831b1849013609b803f0039007e00f837f009a2fa401381530236301c02982111706074401f80a3069a1bea108c04d17d211c40b1c053004e3a52026c1530232046c16d804106b63bdc05181b703a22e0c012804d174a04e400e8c07009601a40358071164a2d8c31b86351c9a3a7c74d85210d9211bc6228c4d0ae21b52026c02500de014403886371c9a3a6c2378c4907360cf200fc37f00de054c19f804d003e009c01280230d0e156c363835b04222cec0e881630b9e2fca363c11b014607445bd8b331dee0e7419e46878d96054a026c04d1fbe2ffa026c6870d8e18dc0388053009a030458f46c782a610041fb83ef07fa046c7288e4d0dca2ae474c834d014606dc0e886c71fbe3b12372c06f02a610041fb83ef07fa046c1ad8ef701460cf41cd81b703a21b1c7628b8d00a61234231807109923b92343c03f007a0104372863700e2014c34346e59c9a3a045bd8467028d0cfe0a9811b177a014c1d080710c6e394472686f7137e028c02086e5067d26fe1a6835b17823a645dc46f782a606dc0e886c716ed0e8608d83a08d971b2c08d80a303a200d2365c35b17c50e8600f8027004a2ee45bb835b03a2028a1bfc0451e7e01a41bf89bf07422bb45cc8f8f17590e860228f3f00d20dfc4df83a10d962c5c010802315e22be45858ae30dee118c1d18b0e8d97123c022804b00e218d436c8e8b0d96078c7568bbc8d97011403386a7820e2da21d0c04500962f245818ba5188a008459b437f808a3cfc03489bf06fe301c5818ba500423c8a1bfcf3f137e0114033804b06fe19c477386a900e22c5c010802315f22b9c571839d091a0e84580437f9e7e288c4df8ab102a61334022806700d2012c009801505060fbc55a848d1d5a0bec58b80210d4e11f45788afd0d961adc2ad84a3154e3a0c7a5837e956b3cfc022806700d22e6476d8b5c956302d402246cb96062b9c5768b13062a1b2a511c0451e7e019c51180211695288e0228f3f00d2054c2b38c1b1562288c7918ba485170fdc145829107fa16242f7860e9563123418a8eac955711947504aa7899a18142b385448dab1b5462449bf937e0c54511c30f184926fe603832717fd26de72e85ea93672c645c947ad807e1eb24acc4a1097d250e0218640927b011c32047ad88fe07440af47a980c23cfa3bdc0cb00891ad6030836c8c8307347d3451f86020ba20a9c40107ee0db40a980c1160d054e35a8ad10a3e2ca4045815300ce19020a9c0c902a51ad628f8b2901161ad2321c1e9092a190a098c6d902611de6212812a8d6b0184063815288b3010c22c46b388220a8c2f54663861e3e3a320c10716cd122e022851f016e2aaa106c1e3041a34ca177c49b05fd000e1a98002808b011420083f7012f03141b6404585de2b145ff80530cc6011457e848b136610041fb836b06da19047918b9d012e2d3c01a4641808a122c4d98153060218ea177c153008a)))) (q (q (q (ReplayFast.packedGroup 6 0x67604a84e30339401e15986f0a00b0aa41674e179c2e256a7fec4151d1e17ca7f9c17d0a8207fa72cce591dd5385e7fe8101046228fc48189df11160acc70b8a1e97430a8c3278e1b0ce62e840458ff29c2f34ec7a48a3705520a9c3788a41133e385c32c46578cae1bc27feca1f04623d2415c827f05520a9c51f8a431116240c5208ffd133d0d6e0b8835a9c7738ec2f54ffd97a23ff2720c4731c81400e241859ea0030c5473e4fff822a045c4294ffd8e0a1a5a06fc06b01bd3f5e15f8fd69ab707a46ad4ffb887e11fc7554ea9856e3aa25ebc2bf02e20adc212894317ae09a27a6c9bd1512273c2718a9e937b3d3426f89bc9e9b3d344e64ff9855e0a6a703c4b71c0d3fde23f850c9feb0b042158fef0a6e184a7f9c4d903ad3fc607183ac9fdf10ac22e8b170a7a184a7eac21505760a9c7ea4fed848a09a21f4c3e707d10e361c685889fd338643298bc89c970a9c280861b082a394a603c1370272066a13cc27904723fa2102c51904092e3e15d8e4a83870b04603419d83862e3c0ce4feb82e2016c0ff8eef851e3bba74cc2bf02e2086c74c865d0e3a26fc7d485a10a323ed274cc21b056e10943bc8129014a03bc74c805a9707049c0778fb7128618145c14e99851e250a10fc535043d07de0458e98810b07dc0424fe984d23f9e0b281ec9fcb14642d085fa9fc705ec0fd4fe184b607ea7efc24305353f760ea8fdb807e11e40b04fd79c32194c5e8828f17913f560d586f50e2e19645e4444b88ea12fc225859e9fa711e40eb4fd18a9617aa7e7c4d9030d3e9e72f83f91d2507ae15981ea8deb0a8c208864f1c361bd25e4c2b717911bd633986f50bd53e9632781209ebf011c7af4f9f84460aec1674f9d88ea167a7c7c215059d0bae20882a305d619ca7c2c2df05b60e927c0c03f007a093a58cc53916313dfe25d81a29d5f0ab475785f69ee30ab40068fc71edf094c02182509ecf185c0804f5b884a0adc0944f59855a166c7abc4150bed1de615b877886c7104c1b183f907593cbe29a8f2e9e9b13a45434f4b8686150c1b84f4188f211d412a4c13884e304a79bc519014a07fa79ac3db070a397e1768e5e82b7056c12a4f2b894e16fa777c6051ddd3c8e09d813903f93c760bd8e6500ce07fa78cc3491e493c56214861299bb3ea415b842519b93c461278ec502bd3c0e23f850e9dfb178478e4ef58c0a0a6c777c1f504d13ba629d854108b93b9606e82529dc711cc25f8ee18892143a59fc5df167d3b6e01e803f04a9135610081fb094a3c62042c08509a907ae70c867d024a07ac077816504cd205e40b881b00393b362c58bec97a3109415b8e190ca62f42762c24f0906094a75fc5a107953af670c8acc9d6b094414d813f034a0702757c25108fe1eda755c19b034601947314ea988421c7432e86f09d47186c35e4e9d8116136473a4e9989b23dba74ac0e904a5158e25685629d170af430c82ce85d719541754e8585660ad449a45f5857a17d2043c3ff010e0d247ce4e8187f60fb41d345f58c3217d26f4c49d1bd11bde21186f69ce301440b64e6f8b362b22733c6170d79397625285449caf109415b823d04d2383c5ebc5a101de2f5a712c2a31c49392625081a29c5713c45b3cb6708b92f5615b842517aa3ea2709c3071949306e15b8c1a9c1f08f41334c5f8116317a335c2a3082219aa5c9cb930ce50bae38882ea9c1715a41b74e07896611726f4c49f0c25373e70d8d409b47109c1b54d31851e074a5acc42716b1345628c836e9a17127c2dd4cc1856a108262fc4350ce5315e2518efd0b75180e2d08602983706ac0fd8e3f014a146460d8778989b055c3524c4980ca3c62389c71315a131160d1819b00ca3b32614c0651e99306e3898fa8843313f410c440d881a0d542f54c1780d6322a609ce2d0785303e11f80dd049d301e2da8612980716844df4be98a322fa25ffc1490456075a5fcc50303ad2d665ac83c297e70d2429b84d697e313642f781c117db04fc1284ba98bde09522fac531175113fe27f85f497d302947974bdb80820e9a3dcc287051e1ee25ebc9bf17ab1c4c0944bd1937e315c0944bcd827a2d8a5e4cfa91cce1de25e0c3e71e052ef62f081af05352ee628c80a51ead2ece28c8576975b13840d381c0975310ac3084ba58b162b225d0c4110bd52e7611c868c9733046411f8e26972b10441518121172738f46a04b8f8cf619425c6c1db0ae6074a5c5c06b03052e1e25a8157090d2e0e14781fc963f104c58f4b7d85560a3c12581d296f70a3c1408295169d2dde147828104a12dd652e80f5121d20ce12085888f6f0944129804302bd1ed63da87b708b920be417883308b926f627089bc96d3103420888a896cf0d2426b4b63847e0072583c41305da2c1c1d24b178b662c5a5aec41306b92d661fc836a96ab0b0c2ee85b30b5a2d3e71b8f4105352d2e01f8f08967f090414d4b3b85b60cd2243c2f10b3a121a57ecafd04ad2cde375866496670a6c71b81af08b92cae16e836a965301ac36f4b2582ae075a58fc2ed06b92c6e04281b4963314fc22e4b178b5a1172589cf6303ad2c3e6a080e30b160eaa585c03f1eb12c1e1fc835c9607137c7d24b0182a2068a57ec28f03b52be6268829a95eb149c296845c95e305240d1452f884e0dc210cc2ab0432055c0d581d48a5314a4297845c95db) (ReplayFast.packedGroup 6 0x39cc70785851dc907761558e94813f4074817815518160aac82b80850986127c13488c9079a38e2043c36f000e08bc7a8902f0182001c117857709b2007c57880b3016e02e405282ab0c3241741638087013e42140ee877f0eaa0f5c80841dd800e08bc163857709b2007c5788619003a0aac8318b63181e405204fc2ab030607748249063089a2d8c6074087800e0aac0aa8b8d051e03ac127408588ea3132003c0870ace3d64043856d0ad2001c0d08b01013e02140fc823d016e02942b685270a6a159c28c8619054a0ae4060804505362cfc1f68eb71dd640bc1eb814e872f1be41e0414f829e1f4c80b8776829f010415b82b50eb1027e043856d01a6001c2b481a3029e2c0481d809e85e7048c45b409f8a6a3cec2b382a5058e027c05186ff0a2e3f241fb9064813f006408d9064808310747798430800f0a940438569000e010405b80b305e5010600382c7054a021c2b685690ace034c29a8f3b06720b6c0208aa70dce005c08d8b3f090e2bd2003c2c7054a021c29a8619000e029438483d7206a421482188c9086208f48408e570d9e26cc468406da10a420c4b24007810e14d42b680d31e760b1c15285670dfe001c04d809f0a2e3f241fa83f7084e0a6c80f823d1e0200440364007810e14d42b680d31e76022c16382a50c3240bc00383d7210a10c4367864f0e520e5c71686ff01162f6c1d4834b01c60db408f84270f6d0e5e1ee842706da10041ff834b167e407c71b8edb15e9021e11b9063072e136400f856f06de02cc05b80b90c360a9430c80c1058e021c2778f4f16360b6c17a901e810f418c26c801f014a40bc25a81a109d6109c1eb836b119208f404344eb834202941eb904d1c1e232225ac4eb09b2007c0c18e63160208f457c8514872f0dbc80e839701823baa1cbc577054a0e5c5ac84bb096212d419b82db154e2d9c83e4b5986de03041b780b701720a941cb8045058e41842138b5906d63e3404350618c36418c16382a506de02dc0228e37203a15dc05980b9072e186483084b320ee06640a78e39a05a0b7c71c5077831a398c11e829b04a2093c77c9076a0c302941528c0b202a413655e80dd001208fc788501587ae383c7e247b790c6210c754885c872f0dbc3db8397202940ce204840b0e990e5e2b78b0109b2007c05980b7054a186c81d906305e60f7421383850a4213ac1cb50158f6e136400f856f06de02cc05b82a50c3640527e2d0351193421482188c9056e3f1280ac2f3202a41841ee5015a0c6407482f82f307ba109c1c285211c2a40cc28a801d0b3a3d0607590388f6f15dc1b780b3016e1edc2599029097612dc1ee8427070a0e5e595901d1c2a0dac22e83430b2a40e412c83968f6f0dbc060857706de02dc825804520c60a941638e370c3640bc80e80b9016e302c05980a5079a186482f90890f6e115c16e8b2b1e4a106455e85b908623e2c3678ebd1c3640523dbd05f205e0f3400e80eb1e822d9c26187b707b6162c77c907f1ce610c475e86cf11b2193c70d904d1a822ad449250898962127c1ee8e73084e03ec7835087853e048a76dc59d1db5421620e841f11a5420e46484311cfe3ea2394c79b0ce61ca2840c8631cae210a003c00f000e028a0eec13903b941fe20e841f083624ba649cd7d19260c246c2507d9e86093a83dc39b04a541e671e8fa0a0ef0a243118f8b20eb01ac76850738c9e19cc04582ab03b20a3c4d94631936619cc1478630a0e340a4261506f8d9e10ca836c42707852d9e09e8b6687530ea41d3859d00820bda832cb3f15e92d9e147824116cd415615590570d4a094c0ab90649b0336041848d889c5711740d78e2a992b414c64d90551979323e64a8c8f060e324281cd039075941ae1fc83eb075141a614f81208d6f1adc2194ef39de61b32833c28704fa0942832c24115e9415e09b905685e70cf419c839d07360b6c1798bcd04a5418e1fa83ff06d541862138b2aa0bf002411f80e91e21417609b813b17193c361c48f0c9aa309046a8505b8a023d6282cc9b30d9d414e8298dc50612377a82bc13b03a941561838ca6a0a70c541908daaa0a311fc28a504f89b2007a826c8931f42226a825c343203a0d82824cfad1e8a3e2a823c1071a49411623a847904a117a672785e8a087254c80b88d2a0830ab47e385f6a03b0f9c80e46d5883a1b5281fc41706b93af620f857f08620adc3668ebd14c540f61599022a07704dc09c819ea01b0aac8065029826e40a281ccd1104a918ce20f8633024d3e067c080a2a06f027c00e4f0d847e3c3281ac40908162182819c44708aa1452275c43f09d52f6e05180eb17b53ef620f8fbd024d40b6688902ca0631674128502f8812102c20388ac9aa316546a8502d874e09341d2439781d200721c7c397071d3a562ca8e9496670aac599502b8c9e048a814c1390331409e3278ab4a04b374c6f5831519652d8e15581c702aa2d8a7f6c2c10b5a3fb2730ce610251408e20f8fbd025134fe2ee823d1a7d408603380691c1d407e71b8b6396c60a6a80ec3eb06d5406e6b681e31bdd4066730812a8d8b107c3625017856615fa80ac7630eae3e843b950138a6210ac0308b2b003940461598fc4a01f1ac41ef500d8292303a2dfc457089a16fa5e4c6531c3206ac10b82bf1791402e1a180a11ce9158e1bc8562a0130dc420183871dd1)) (q (ReplayFast.packedGroup 6 0x4b45f0802702da1bb618d8c0082db177c2ee816d0b720efc5b5416d9736014460c8c410bf104b61468293025a0c24376826902da0a4c14682690bba2b7457484bb0fe52ba67768bb695bb200c2d382fc82db2f645da87f3097605b47a98c608ddb04b418485df0bba16e41d883bf16de0bf673d86ec825b177c2ee8b9709360bf45fb85b907620efc76d8e231dfe04b217ecb9709360a3414985a10bf209a433886a90bba200c02985a705fa0c3c5f2457388c638e4567819315862b746f08573157d2b7655b849b00be2aec14b828d0bba0a4c24f849d04d22b740fe8ad71e36078c3388ef30d523dd256dc3bf0b711bce24d805f0bbe177467e85b88ae72b0c55b8e7d15860c0c5634463809e38e425581a116a2118c55b8abf1c722b0c2478e39060e172456e85730ba63a1c2e78acb16be2b6c57083bf1e162b5a2b9c30700be1bca231cb511c7212ac0d0804f0bbe176c2ee85d30b92173c2319003049a3a042b98ae917c20c8478f86990db22cd41df85b9091239c45cd4b3582162d4a2b9c46508c22ff45f7857316ad2ba60278b510ba617242e784630bbe176c801824d2002042c59a44638bbe118c61c8c6318ca2ec41df8d4f00a2317460a8ae9185d2d467a88b511f1a174c2e78c389f1b0e8c088810b168d2d467a8839b073a173c0858b509ea33d441cd8e390b9e2b6a7a8ce390ba62b2a79ec5c915b93c8e2e4805896df04445d14b6b82223012108c5c9183105b62f085dd0a8a077c108405d86ae3a82027c05d0326013c5b5816d0b92013a5abc5e10bb62d5a5b5c1931c7217245674b5f8bc2176c2a3854915a62d5e0e68f0282db041c5b2404f85260a341338e39009e05b2556c31506422f820b6c5df0bba05b42dd8adc82db041c2ef85dd0b762dba027ce39009e2adc0838b56809f38e402784a315ba041c5b7404f9c72013c02e819305260a3413384a90912064c71c83f507f605b433886a916d60ec41e18aad16be041c5614aad9c720bf4556831516ca2e340828aaf873a2d22556ce39159e2abc1838105157e0e745564b6b8bba16f23fbcacf061a2b1a02ec293051a099c71c83f507f6068475e87f7091212cc24e83cb00ba3bb4633405d809e0a34149826700ba2d6e14b828d03fa17745df8b9b1822078c779405d852e0a340fe85dd00ba2d5c5d783b91de6298c28d8a5e80bb177478d86710d5201745b58ef303c62d6a779c9eb0b4e27ca772cbfd06122b823fbc13705260a341338e39034211e475e85e10bbe378422e81a107ea0fec1e58293051a099c7798ee50fee2b7460c830917ed1fde2ee87f69de70a4c146826709763bb41fa83fb0796177463387f79006169c3fb4eed8bb6177430e4ee585260a3413387f29db73b6c5658c0506122f9a76dcedb157e0c4c5f04edb860a0c7c5614ebd8bbe17746854b3d873e2cf275dc5c918cd3a5674a8be70632308a74ac31d06462f9272bce57061a0c645f04e5798020c1c5f24e3987fe0fd404b4e118b922f626f0c5e10bbe04dc16d848508b9372e1c885cf18a93606246848f1735330e2e48bb497ff174c2e78bff189b172461d4bff87362f6e2e48c62971b30245f58309159d118e232846317e9012e24d8ab91c42012a5b4c1bb1d350bfe1bd84df00d9017602e83b905fd0bee181835108d20bec0008ea096cf3bb41d64b63851e3f825acc51b02dd2cb615386f4936f0d0c596466f80c63ce2322c553041910e601581b90dba19bc32284390cce3df2337cab90dba3954337498993122d620b5c1e5092a05ac6618f3c9313262418589b696b336d46f08317136d2c060e58aa695fb014403846ed89363aea324c357005a1bb43244af9862e0c2c6da49b79b860c146ee49899b960c0c6fa48c9883e10cc73f89be8f730fe41f583a48f6f0a9483382ce8eff032c0c346b7883a1ada3aec3f916b91d561eb83de8e530aac0a48afc8dcf10442168e4f1a811b96367864f1c3619cc359808b1f9d1a9e1208ee90f711a962af869b8c5e1b4a27fc2a90c3613fa349c4b30aed170629e842b06d50d1627983448a0b14142cb85f68adb185c69d45278bb2069c3498ad089df106c1e7843089d70ad436a44b59b020c8418a8d7a8933014c2e0438d88122da2123c24707190a0e14a801f09b20a0c0ec4487804a00d21d4c2b70dc907e679186a683bb109c1b6414f884a3f0a04fc2ab1c21019e0338ed0810f017c24c406d881226da003c00720b6001c11780870ad22bc4155856720ae149c29685350a32186404f80a1205e053c05b82c703ba0f5c842806d210210c473986cd0d9e168432990730bf626220eec56915e214b429a856717163c0437f8e2d1f160774609833d1e1640b435241dd8a4e14b40ee832d02ae167435241dd802a16542d790550d360f720a7c3d70a322bc40c19085014240bc04c809d01160aac16384310d9e193c3948f65179a01b47398e0f03f203dc2dc409f95e20aac82b851901a6075c0ec80a5016e1c24163815502ae40d41eb828f0556053c7e2845d03f23b0a043c61b000e0dbc043856f013e03045ff409f86de0304003822f010e15bc825902f0556076414782c703ae0dbc05b80b9181602cc0528619013e077416d82dd00360cdc6d183cd01fa383c75e875c83bb021c258800702aa08bc155856f20ae02141b780b3016e00740ee8e2a83f3) (ReplayFast.packedGroup 6 0x2d843648c308087008c07183ed07f6251c0018469004600c431e81cb000217842ef8043019a309c1a8878b1d4225d434c854b0db2311c75b8162819b010c001863d000203341a8855512e90336246800308d2008c018863d05aa072c00085e10bbe176c2ee8137041a2c2c0668aff0a920d5c02e8c2d12ee1e2c3c389790d32136c22e86210946168c618420d891a000c01181cb1786155c75240438046072c2a380430a8e000c2348023006218f40e580010bbe04dc613835112ce1e2c75083390d3a00e4375815f036e3cb457a8c46819b11a424684af0dc63944798805d15fd000e011863d039617842ed8003185611fc28685470fe6309c021c48d1d49000e01180e31d02008c071863d03960fb41fd83ad0906010c09b83f50bbe0ffc2f080010396120c00183db0f0a259c4b4845d06f625ac296836a8007120c00085e107fe177c1fa828d0526000c2d080cd0f1a258417c8268819b16842f085df051a177414985a70f3e259413480599d6e418a001c483039600042f085db00b21eb428685150a8e06dc0e680cd00062c52066c5df0bba3be426485b917962e9c251820c80b317746218ef900b1010e2f085db091a3a942a3855b0a1a316c1668bce804718f40e5800107fe0fd41f685db0bba0fec1c88f7b074a008c066802d06a6259c3c5897905ca0f6c34c8e5112e21b6437185a700861bb4320833905c612345718ae70a8e18745ee8a71818e0db2376c5e10bbe176c09b847908ba127c258850d00b1010e0e58a7100860b8e62784c902c7388c5d340cd804600041c88f7b07f60fb41d2863d0396177c2ed85dd02c6190437684d906a2259c4bc82e306720f6c72889710dc6169c5388b0518a2313c066861d1a9e15da538c48d0aaa3a1a376c0011ef61bb40b18a710f5a173c5824a718b9e310a376c00118aa1eb4588464188ca11b4625416380023dec02186410dda058c3d6846d18a9190623c81cb00020a3414983331ef2122c135895e82c7072c00086ed0f5a058c569404388f2072c00085e10bbe176c2ee813706a2259c3c5897907b611744b8849f0962169c30e8c66804700041c88f7b0c7a072c09b8c2f08da008c61384790c8230ac538835715fe2c2c5e1804302c62b1a538c5e10bbe176c2ee89670f16117461a87f789621872011c00107223dec011464188f217842ed87f30a19010e103864100023dec02181cb052e0a143fb8c271e12032c0ec47f7985630bc236848d1b961b8c728805d01962bfa02ec02d00b9190600080430bc2176c3d6847f0c82143457f8bc30fee30b42b38c348fef072c53880c516451fce2b78c348ddf3d4c62946ed88f2072c2f085db15522c24013850d0aca3b1c5864391968a1bbc31e81cb00020fb41fd83ad1d02120c376839116911bbe000835106a62d343d68ae48ddb17744b3897907b625c477c85a716a50e462f085db091a0e445728ae30a8e15542868b4c872311940e580010f5a2c2c5a68b3906a2390c1c845238dde148a24bc1e31299072e18084970396344437687f3061e0c245f247f3958e0c0c55f46ed892e0c040e58d1115861bb45f0463d80020ffc1f6835f0f5a0d720e5c1cb0c7a0004021847902be028431e800106021fcc26241cb8c7a0c040008285052613143f98b4b1fb6072c3fb82530c7a0c0400084790986127424f84a1092e0fd4146829307f60e6c13483c115562d6c60c4aab95562b1c1858aca95570c3c1898c228fef18f40008301098a1fcc3d683ff07da0d723f9c00107fe0fb43f98aa706bd1fce1ff83ed0a060d8231ec63d092e2b3c3f98c088d572ab45618307157d18f624b85c39d4e2b1c18a8c00892f125c03083f507fe0db217dc2fb1a2112666048beb0606309a24bc301000234f217dc00107fe0fb449e8b0106c1093600082851ebe0a4c12642638c3a2b82027c31b184d008e2e78c2e8003013c00080230222042c602839f1681013e02780010b9e3052027c001009e06346044023800238e456140019c72008c24b8abf158e013c0c68e3900462b3c2328263091a062455d855b15ce2b8c37186e11552394474f82fb000211fc5694001891a17842ed8d3505f600045698aab03a2126224bc04f0bc20ffc2ef83f505b6121417cceb706d5098e027818d1c72008c3fb424d873a41ea011c04f031a09343f9804f031a093402982f904c61aac31e849700462d240c9c39d0325098e17c8de10912098a17cc04f031a09340298beb004e0be424bc04f031a2aba17cc0530c6a3a7c17c8497189d0be602984c907620be224cc34d0a290936027824d1bc2129c5ff424d8b9e013c2e18499049a30e40838b6d0b92318c334c3bf099109360278add049a12640858107168e2cc433485c916a52b762ef85db2005170e2e78bf50222042c59e8be68ae7177c2ee84a704ca170a264c5df0bba129c2dc4463958e0c8c565428b895e132457e420d9ea6311a0b6c54d0419013e0278463051637845d38e3918122e34379816c851715cc231804f174e38e40d0816d09463024623828b160a198c6134aaf981238e40388b8d0626042c5578c368517311c60480c3164e0a2c3f9c30f184d064e0888c3682db118c0278573189e177c2ed85c71896400c126812d82162d22027c285051a064c02784b31dda0b3a027c13708f2064c2b9804f1c7217842ef8de108ba))) (q (q (ReplayFast.packedGroup 6 0x6c00682dd0032404c1b6448385b60cd419b844d088a119603d84be88c3106c20f8766881b10441e1c3d708610e9e15183918c9e386c206867285fb0b7416f8e5b1fca368a108c80d05fa1d5410882db06d31b3c197c64f1c362c3c71242fd85fa0a8c16d864f1c3619cc359808b081a13640c3880485fb1964406821105b60b7c0e6880506f6203c17e82e385c60e9217ed01d0dfe14c405288130ef21d7a17dc35306a219aa17cce3d0d650bae298836a85c70e9c145c58b01c62e52137c2db05be193c70d8e251a82038c131c58b075908461e68211100a098c208880d08621b3c3278e1b1c4a19cc55a8d410d66038c04587ab0b1613643ec87290f0908461088263901a107c3af421188220b6c40686e50861083616e82db1f920d7c26c81f1811619aa0e6c2dd05b60b7c20983a516ba0d7c2c584d901160baa0e5c2db064a0c4c6d440cd9b360ee468c40bf899a13441004087860211cc2634059896a323a023c2a109c210242f54027837200ac1aa81451d2e1b72001c1bd02d9000601380011846000c6f085cb0ba630c424f8c268043174c62840018006000402383ff07ea008402c832f010d01660018de100b2128c831405d8b92174c61d405980b2174c62680598042000c05f833100020174621893d17960cbc61b8c091bc2121416d81cb0bc2177c0668059174d03360f88f53189e128c62340bf80060084000804707fe0fd4043c6b500f900860438ac3010e000c6f080210942129c1088c08804302fc043800100062a9c0db8de1004230245df8b9b093a01443228c10804302fc043805d0006378424481cb000230343d68afb177e2e6c01082e30b92078c60c84a3182102fe043805d0006000449e8c0c810f01740018de10002021c580893d15a62c2405f866318a502fe24e84a31e46310a043c5e100060b6c2ef848500b201740018de1000202fc0668087179e2f2c3d6849d15e6198c5e940878396000c6f080bf019a01742448001010e12742518c430f5a07347564087841a01740018de10002072c7a98c53188e1eb424f826318c2008404340cd819a2b3a05fc1cb017e09bc55d8ab71ea62b5a137c05d0002072c029820d04de01c401082630f5a1bbc5e7426f968618d2131caf31ea62c32106c05d00022eac5d787ad0cc62bba05fc0031bc2128c05f8cc300063784251805d04c6014c0e5820d15f9098e2558001039a1eb4791420d839635520e6c021039902fe0018de109463cf202ec0031bc212240e583ff07ea017413180bf159e15542308ac306d6129478b8ab6817f00040018aa709b20a5c142820d03b20ffc1fa80bf06d9098e00180cd1bc108360018de1019a000c17d805d07fe0fd4106826314e20cf2131c5db0bba0cbc131420d8002000c1178aa682c70f0c2de405d89b2000c6f0806f004e01740b182fb09620cf20e6cb050b922c520b1c0031bc20334001848505b6177c09b8af50aed0176013806f000637840b181cd041a033402e424d80a205b2106c5590a962f2c24e8bd2839b009c00182fb1bc20334037833c82c7009c03784ab0aaa017619e81cb000225aa013c24d0005008e247855b0515000e011806f04de18f400181cb00022f84013833900ba30343d68eb115f501760018be1004e09bc011806f067218f40e5800106a2259a013c02300062f84013826f0c7a072c000813708f20174606846906a23a8434e86eb039a06dc1068c1102c6151c383420d8a963cb20e6c00317c209bc02e8c0d06a2008c01381cb08d23a8434c86d908f200042f085df026e3c24006845d093e128460c85f91735008e137863d000604dc106847917c2008c02e8c0d06a2418c0b1c5e10bbe127422e881d0ad2307a02ec0030c7a07342b78c1e8047000c0118bbf04de18f42a38559039a3032011c20d00062b0c1b481b717c211e4137863d039600042f083ff07ea177409b80231616303457d846906a2017434e86eb05f2151c2a5816318210be62f085df1e5a304424e856b103a1172106c00315860344137800317c230241068c0d039600045df82f915f60bf45cd8adf017e2c8217ed0630002010a17cc55508ca19243d282f918221c24590420d80062f84137863d039600043d68023039a083457d8bbf0a8e06dc01683531cda1a747288e550dc61b7459082f90e12338460842f99b022b8a174cf3907590b962a58355037a3cb2171c0511f0509be0018c00841b17842ed905083e702e41b6404387fe0fd402141cd8bc2176c7fb4163893a15140f9836c804717842ed847f039a1452001c0030c7a17842ed802317de11fc28690630ace2ff2011c00300462fac230848d03962f942aa84af0dc200041ff83f51686418c5cb80438e120db2011c0030c7a072c00085e10bbe176c09b847902c6010c0118bf7093e11743cd878b09be1e5a0b1c5e10bbe1e1422e80cd893a418a011c1370002072c001847900862f9431e85dd00460d5457b8b0b177615644c389590b4e0bf45cb404397fa00c62b49062804717842ef85db0bba1e2c22e87f717f9000e31e82d5039600042f085df0bb6177409b80230062000c234804308f203341a8896712ee1e2c3c389791d42117434c8489093a127c25889750a96136c63085a30c4103360218479000611a4011803101c6072c0008e8105d21a6474f810b158e00e4199826f0916) (ReplayFast.packedGroup 6 0x7741268dbb012e01bc0688d7d06aa35042c580c509b70b7c37f83ac86d3114c226844508ae1ed422d87e686ab114c226844508ae1c2c38786ad0d620cae19583df0aae20ba126c5e308a6111426c850d0d660d3438786b107be08320eec09705b60da46d5824d1b5a0c9c0ee8c96849b0da416d80971b6a12d464b84450602113425e85750ade3bec6d8824d0182136a126c2db1b5e35ec5ef8be1002a0034664818706aa06f412687af1626357226dc36905b636d422280970602113425dce0b09790da61b1809705b60c3c1868369194637340658191032e03146668d631b0633b424d8f0486d3025c1b18369061a0c3c16d84bb193a0776062809706020b740ee83dc8977025c18783010822113422284bd1df615d42b784b50976130e060836e89770b6c64f801b002a003400c818718d20d5440b80d3017202943b190170f9112d62228301089a12f4257c0c51c150da6186830f0602113422282db1312326c6e28191032e35846bf805f093612f477d85470ade37246e381e30e0234ca1b1c09706020054006807d012e0da41b1448988c2325c1858c9888c30c5c1828ca486c70c04226844505b6118464c8ca5060e0d8a230c301089a111423083030632130c65444618602113422282db192e0c342618c9c86d3025c180844d088a0b6c3c983690d9e072c1ef831b061e0c9c2618dac83970c7c0e5436985b6193c70d83690ce61acc04584d9030e1e2a1b4c0970602113422282db074e120c6d4831506c7130c7e0435985560524718828f049d0be617c8e24865f08f41558f7285fb41e455a42639c36098c35942e39a82162c71280e30bc6114c22282db036e143c55a804706c62072108c6cf07bd073620883590d650436317855c812f073404b883b065e006c00a800d00320b8c1f683ef0826205c108810d09061c5c0e687fd06d2330417e882484230434006801b003200540e68413102e120c38b83ef07da025c41d821107b620943fe8cc106d311843e642e3839a025c41d821105c60f6c4128ea90ed5025e21581cd08a61134222801b002a003422b801909121c3c21a8673011612bc40b8ab50f6a025c02282290f25025e108809709121c3c21a8673011612bc71280e307b6177416e8e2f071e0da2257c2dd05b6123e209835e89130b7416d86b309b22d740e682110546114c22684450036005400684570032205c581882f09121e4a1b4c00d0036006400a81cd102e20941b482a308a611342228457091e12bc32a8711160620bc3b580fd01ea186469344af801a006c00c8015039a205c3f385e308a6113422284570ce62ad404587b5057a183c30c850d0e521e4a247c3ef104a17742df84610f9a1dac15986f10fce1964246c2a5091708f44d9446188a61134222845709161c3c21a8ab508c1122e229844d088a115c7d084618f6a38a43f3409785c60f9c04b42e385b60b7c171445b845205240eb409784220b7416d8096866f031419b432f865e073410883db08b50cbe0e6832f08b71184412432f8832006c00a82df07823f343b58425107616d407d41cd86d2116c197848b07be0f340e6448b88b60cbc16d86e488b7043422d86cf0907193c70d867306ae1aca22dc36904221044226844505b60f7c21983cd0832107c20e877708b6119619b84650669116e16e82ea865f0da43aa821105b61b343678e1909060cba1f1c0a5159904361b4845b021a19cc137c64f0d9e1d52131c4d920e50436045836905b6116c108841105ba122c086809504c6350438786b107be10cc1e68419012f025c19b426386d2116c086826306d2116c20883e31656407420c826f20dd0f8e2e8836905b6370c22d821108ae0f7c6db86cf07b60f8c6a785691b8217146dc410d86d20b6c6d48dc308b6084400d84570eaa043436686cf0dfe40743298e1b065e14646a083db0b1a2af440a8d4f1a421aec2d48dc089170b74749448985b63f621f1ce1b0d6613643dd87e9059a41ca131c2a308220bfc58184df07c60d62086c10d01c6389432786550d9e1c441ef8d41079a162c7c2410d85b60b7c131870f0d6204341ef426385b60b7c1318d4088b7116c10882db066e01ec3c9445b84220f6c1b482dd05b6370c22d836d05b62f8c5f2801b05ba2af41b28d211a1a040c0628c9888b70b6c6d488250036005422d8dc1077203f4690445b889a115c30385b886d30844244845b041a0da422d83a707b619641a685e308a611342228457091a1c3c21a8673156a022c3da87e7104a114c222822d091e1f341c0848b0a19123e24786f10ed5123e159876a891b0a8c229844d088a115c581882f0917209400d801505b61dac07e8ea901ea348c30c883a88c3108c3b5445b86d20f342088461074e1b3c22d446186d2104424586cf08c1122e208836908c21b3470c82db0c9e19cc0458e1b0d6613640c3836909070f6c137881509061bfa244c21106d2104416e82db05f6083423086cd0d9e38643278e1b0ce61acc04584d9030e0f6c137881507ce0db4241c0a5159a1d8a230c3cd08b70f6c22d420d9036104c106445b88c210c21b4c2db066a116c25d83690f25116e1b482a30bc6114c226844500360054006845705b6006441781cd0a1a205c17d8b0309be1c3c6e38435081b043c712436985b6116c1b4840c88b70b6c19b8419083e1074241877708b6)) (q (ReplayFast.packedGroup 6 0x25c16e82df083e04a40958fa901de0294836836d08561bc441644db8de22052061c4d90186007a25dc2db067112d60858d04895f1f2426f87d0892b0a9416744938e5e000c3e84489883e0acc80c842e8907000c414447185b611c47e08307062b0c5464c447185b636a41068dd488db0f4407a9022862f0b0c18b446b803e1c52234d0270d9d10e63ee87a7156a1cca1acc3590e490da61408e8a86c71024203881e86b3000c3b942eb85ba10ac17543558816101c39e4353855e14042f84169882e05a204bc0970e8d0d4630b8e168657186c2808fae812f025c3f343178a66080204bc793012e20ec18b876b1d321ff218bc79304620a9418b8f490ff90c760d3820915d90c5e3e680971076114c226844505ba115c001876b106e1094754861b104a20bc2a28ad10e3a19743bc80a50a5d025e3c98231054a0af41678617012d0c161528f1285f70b6c16f859b05cb10541d642e385ba0b6c28580a11c8d09366e1835719b5006639e874d08a6111400682db0032028c28a872d1f4213a43878dd119be1ac41a983de846b08f4108c2b904cd0776001881f08a6111400682db0032028c28a87bf012a2ad46668cdf0c9e0d441084127814a049a0cac2b5008105ae3a180f50e4905a616e82db1f7105860ca8160819b000c3a84087842a3912025c04b103a13a43dd404b89be13843d7402f819a361a016c169005e0c042268445009612f40b4802d010e00bc257804a82d300bc0168301002a0034182831702d201f204bc003106d021e16d898880970b6c0258dad064636a2025c311061636e2017c02d05b60c740ee824d032e064417d804b1ac2021c4c48547049a15a42b78235005e371a043c1dd05b605ac126404b85b6077418e802d049a065417181910602113418180331ada017c0258ded05ca021c7cb8df3012e37c2172c1dd0606012c6f682db05ca0932025c1dd005a0c7416d824d03220c0c6b6819505c6065c17d804b018a33d2017c4cb005d025e04b8f1a809706ec025402f892600ba0eec02d05b636ac18e81dd1ace064419541dd85b636ac1aa8d43063a00b46e983191bbe065c6c380cb03ba0d4c668435585b636ac18e802d032a0cae6ef83191ba50c7e1608fea863b00b41808015001a01f217dcd8f060635fa172c56f13110b8e16d870300690b4606581d6849b09346db83071bd5093618683031b8908d66f783031b91072e807870e830f414c1898329063e36b20b6c30506223272098c2a51d1500b601682db0262326c6538303196504c616d8131061e0c6c6d5413185b636dc1848dd2812f38847c9402f80be078c7908d328007025c180844d088a0b6c1b18003005e05a418b83231b5a12f416d8363000600bc04b8169062e00b41918dad032e35ec0c88d5d079a26242a385690ade36c46d784cb026203146754169805a0b6c1e689891b520c746ea81950322065c01a8d651b0a00cc23881691bb2078c24a816d0a8e15bc6eb84cb16d2148c330416d85b636a418e8dd502d70c042268445097905a616d8da9063a37541e689890602111477d402f812e00b416d83cd13120c04222830b060a0c446dc81950322065c01a8d5f1afa017c0178efb1b7900be2f18453088a0b6c699866d1c9a05a43598dbb0e1e15bc21a850f1c4a06dc0174169837605b2016c1cb05b61222001c363012e0c042f1844d088a000c0c3831b05f60c0c18c802d196232a425e8efb0a8e15d42b78cad192232ac2348169191200cc0dd8e9b166e3cb20b4c46909960c6c18c830319522b0c5608015001a3d8c6468495026231bc0b586e90db205a20b5c2e5018231aa098c05702d500b618c830308a6111406580c5065608d40ca818b19e2334c6f38d6900fe190c0168de5026206dc0de87211bc504c60f080570dba04c431f423586060c6419580c501960b440198471046a0644126423586060c64168832b046a0b8a195c0d11b1a12d46c442e39ad612d46b442d19a8a12d46a34235860608d2126ccf119a601fc0dc8ad51ef908d606880c50196066c25a8cf3087233520eec0cb018a334421c8cee830f000c1b18187012e0c04226844505b60774065820d1f8208d41848cbb097a03047054235811619cc32a87110d6613646a0858b012e0c041b1844d088a003416e82db0032377425e85750fce2d7434380a2841b0c8470941dd86c6025c1518453089a111422b820d03ba195438886b31f422c0c26c83570f6a20bc667822b06120c1c0eb8c6d032a33620eec20d06c6114c226844508ae389455a80e30f6a08a41ac87e6830f025c16d83df0d9e193c70d84831c4a19cc6a086b30052022c23684d9030e059c3508629028a00d43ee81490f5e0b8c0de82351b0a324c18381951b21000e16d81dd1b8636a404b8301089a111400180cb0182326418a84bb1b71000e16d81dd17c62f946e18da9012e0c04229844d088a0b4400a800d08ae332c1268c9900a60c546dc84bd1df615d42b78dbd1afa36ec24984cb000606f46af8f63006a075c097846b028a1ed433083df0c421b3c2c68dce849b0b6c0ee8dc3018a0934195856706dd0cae16d81dd01a235f40628ccb06c636ec0de836907be1b3c3278e1b1a82162c71280e305b6136a126c2db03ba03446be806f012e114c226844508ae09346dd83550ca2193c35786cf06550d5671280e305b6) (ReplayFast.packedGroup 6 0x148c21986cd0ca63864126800d05ba040c1ac82b315a204a409580f5014a14bc4164103866e0b8c04b816b0a4610cc367864f0d9a386400a82a7001a0aec38f81ab08a60ea40528633025603bc13888030fe204847c5825d0206031456243599c320b743e982b7029e1bc421387ca85d70cdc171809702d6148c21986cd0ca6093400a87510e4a2b441d4872e82d705ac171c015012e102420584070e7a0b8c3a6416b812e00340b58419083e0f3c1ac416b85d6185c1ac82eb0c2e0cdc04b84330d9a386415e800d06ea02940b584290c2616d42224375801a0b741ba416b8c662b34241816a85d700347d1424d89760bac00a822d095e20fc15e8515049912ee175809708161d22257c2eb0ede0adc04b841f066e003421986cd1c32194c0958129137e029407785a119161bc4413433785d6025c00682dd06d60dbc2158427014a0cdc3b7883f0e92209c3bc840b1c321b342774337812e0dec006836f0172029416e836b08561064175801509760b8c19b8821095e1f2225dc359019a124c257c7130ef1123e36683de86eb10ac1ba448985723e2a238c41d15a111ae15a8b5888cb0af428a445799d2356c6d344538576113610a8e3e888b1cdc001880085d7025c22282eb001a033420e83d7206610c43668e1906de02943bc8358888b392c00a423384663d2221cc0e302410f3e30b8d4886ff0adc378435d859a068a1aac2b50a4d0b6e15e860c805b02e40ff4015802a003416d8f4f001a130a00ac097002a0d5416e800d06de02941b58427085602e41ae83dd00590d764098d0f0ebe201c1e7857e867f02e41b743378ec60dec3b74015801a0dbc05282dd06d610ac20c8da3066e0f3404b835508621b343678e190c9e00543bc87630e4a2ad43ab4337801a0dbc16d8336866b18ac2f542df800200d40dd8bc284930a5c1244169861a0c9c64b40158eee2b34416400d812e05a400a800d0a3214d416f87630eb2101c15a82fb87ae010216fc169083a005428c82dd1f520adc38e865d025602941b6842707ae010420384da83e70e7c1274169801a05a417581f282d305a400682eb002a208420385350fa61ddc15982df0aca0f5c3bb82fb014a15fa17dc6ff1f5e033216fc77705ba0b6c19a83cd0afe408c05280f506da109c4164169801a0bac409801510420ddc0b481f38c3603320b4c169001a0b6c0f980cb0aca11920b4c00d05b611c42b48dc31bba0c2465d4153854a3d22061c1bb198901d620e85fa802b00340b48015001a0bac28c82dd05b6033420e8075081605bc21982710d9e193c091808b091d01d600682eb019a107400a851905ba0b6c3a6840902de10cc13886cf1c3617ac26c8b5c802b0b7416d8b5d002a003428184d902d20bac28c87510e9a1cb439284090542006671d8fa8802b102c00685650ace05a4175851905b6000c4208773056e01041e68af916762042006c2dd05b600342ee80150032105c81f835f09b2033c2354019802a003404b833f079a006420580030856150c28b87d1014a405c1ac4019802a030c1ac4015801a025c00c833f079a0b74215854306da0d54052801502a6000c39e837b00e9005621585dd002a0b741b680c90182011416f4153903e0dec41e40c3801a025c2ee833f079a0b7416d842b0a86145c052872f056615fc2028e2f1f92030c1af40758ede405c3e7404b81920dfa00cc00d00ea177419f8453088a0b7416d82fb0032185c28784391c5e054c1ae804a8873025c1e6841308721cb4392873d0d8a1d3221cc413080a025c1e680030f7e207c3b9841f08d210b2126c749000620f2025c04b107a1efc271881e80330bec00685dd067e0f3428c801905be10547d784d9003e081c04b823105ca1e5a00cc07508a61114287833f079a09342098019012d093604b8075067e0f3416e82db16ba093217dc42b0019093622984450a223ebc00c4075801a150c116800d012e0bec19f83cd0a32113422282dd08560db40528075097a031423887390f8e1d7c205901680eb025c1e683df08560b741b68075018a12ea03ac6d30c5e1b3470c80a505b612ac2ae84d900ea10e43b183590c2e03041264439857a107c09582b30a2a12ba1b1c22715e10bee04b800d067e0f3421585430f9e1d2420582dd06da0294244876e85cb1a941ef400d801a11342298545067e14641e682dd05b602e437f836d06be109c04580a1012e0b9441687c10ea21bec14f840b20561b3a172c2e50e4a1d9c35d8e7f0df50b9615b8ea90082102c3a1424980020752006c00d012e0d8c19f83cd0a320d6406681dd856e010200cc1dd003107ce16d8dc31bba0c1c6fd401b997e3efa006c453089a07cc04b842708320fdc1f38545067e0f3417282bb05520b341aa84310d9e193c04b8355089a115c2dc85db00360f740068737087206ac14d824905f62df407185338116047a21cc453088a14447ac8438801b006c00a80fd089a11140068fb704d609b474884bf051e3d8425d80cb03a610e2172c453088a0aec1548faf1f1e14420f9c44d08a6151416e81f285bf0b7416d82df06ca0e3c17245318d562e320cec29f0339033606688408a47107420f87768a2b0aa430b82ce88cb0934701433f889a111416d84650a32025c016875f083e148c36686530a2a3ea4159833e8a4700b404b83c308161ce228ac6531c32))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc01e833487eb0a9415d83f5059d017602e81fa87eb0ffc1fa85db0bba3e6430e4445884e145a1a2c1b3068910be2a1871e87f70cdc30743b98b6216ac01343af87a21bea1cbc54306dd0e4e0d58e89042e07ec71a804d03a50dd629e8537004d073e0e381cf05350d6624f8587004d0d367168e5a8103020401e8002866f128c72984cd006102be20f8e61085d000e00180ae866b000c353430780062cca175c0031c550ba6001904085c7000c5e642e18006407a16fc0031ff90a360019008840b000c7f741fd80063fd20fcc0031dd107ce0018b188377000c57a419f80062d3a0cdc00316f5064e0018b16831f000c5aa4163800607e2046c0030119058600184f08283000c294412f800613ea06ec0031f8d031e0018f6480fb000c761405d80063ada021c0031d1d00c60018e82804f000c22e401d80060072011c03902c100860108043004e03142e1402180420b3402180310046009c2558001052e0a340cd81fb00ba01f418384ab06b2078419b407d804e176c4a885dd12a6168401183cd0b9e253c204841d0daa10c413885e880bb0a5c14681fb000212ac0cd829304d201741cd8cc3129638440f08b1d06322c8a021c031004e12ac0008043075e067a021c96900620a3414982e30bba00c44b7841d00460f342ed896d081210c4366865300860a5c14684eb0bf608144a6404380420b342ee8027006212ac0008043033e25bc2ed896d00460f3414b82850182074c4a0804f054213644b480618812107419a4043804e00c42558001050a0a4c03080c703363ce403e40318062009c25580011c72068c021405d8b9e2f6a021c04320c500ee7a2826b02fd008e01180270bbe0fd42ee83fb0df20172011c02700760e4c0188027007600042e98acb178e2e045d18467004a008c611407d849e255a01dc0d10002009c255819b050a0a4c06e80630cde01f4127803b1d2a255a06ec28d0526099c02e83f50bba0fec0b140d581aa03744cd84df1341037627484e11461035651989a309c62912013c02700630b340104027804e008400085e1052e177c1428e3900623bb42b781d5025a037406a8001052e0a140ea8957127e0b7c1878c0d03762dfa06ecabb01ba2f0a096c0032052381a06ec957061e2efa06ac2e9127d00c600180010bc2177c1428293208a035422e84a1006206642624031896600c206ac44f20e1013e00081f316f22bcc0df8bce805715bc287402780020a14149812d009e063c0cd8027049e032c5a48001170a2f2c14b82850bb6177458281d30372268c4d28867021e04142088c3716ca19a44cf8c4f083a10c43678e1b0b8e3502013c04f0002063c0cd8065180e2f2c001803700022e14097829707fe03140658b2701122c14613802700fe007401581b91886035406e814116ca198433280551caa187c36e82d3069a31645f5418f83fa2fac0c9895703fa2fac0c9804f00020a14149824f006e01f4032818f181107f60008285052641f40fe419385c20dd2027c001050a0a4c56781a3032609444ab804f03fb2f2c0008b8503fa24fc0dd81b9072d064e0008b850772064c7b58bea831f2f2c14b828d174e0bac62786f30946063c62343b9959e30242988313073630da027c04f17d504b6068812c832700042ef82850bb60a4c1d18481049e167a096cacf0772064c09643b980022e145f585311ed50e5e5828ef7188501460288f9a8727118c193832918450dd672b849886b32f2c5e1830d177d0cde591830d16410c1e5d38b9b061a2e7a174c001156606ec56942df85be30aa0f9c00105d207cc5c442e9837606e458441fd80020a5c14281d31dee09220f9c1bd15d500c601884c4831f07f424b4021831e008475e8c670b8e172c63281f3187d008600085df050a176c2ee829318a200842e78ebb187e31941ba85ba831f307c001835902720ba40008b910bc20a5c2ef828505260c1c62884a108ba0cdc23b8473208a063c7728c5b17ba07540dd8998860f0ba4570830706b2099475d435980022e441748ae1004a0a342ee8293176e09a41338c1f1c4619b47268f930222319461f83bf028e3be42338c50866f0ba4142829308ee41147728956860f041c5b942e9852e0fd4146829307f603445ee82e900c201940318b2f03f62edc60f8b7304ce07841ac8c6707960ee44f542e9866e0c1c1c983ed07f607cc1cb857103220ba21cbc5df051a1774149826904ce127c56d41f38002177c14285db052607ca1c9c307066e000414285df0bb60a4c1c981f383e63e721c9cebd18ce171c6324375887e07cc76a430798a20cdc60f80011722119c1ba839b17fa00cc1838f6886eb31442e78c64866f0cdc5db85df07ea17741fd8397187e0e4c2b98374872730fc0848b7286eb172c633433781a22f7461f83370ce21aa460f8d4b061630d21acc0010bbe17744a58d0b18890cde60f849b1572031459742eb851a0a4c171c5a104d2257a16ec3931cd5093600181d903aa0204734416b857a3c52081c28f0502093a066cd390069025e001809b206d0136001847f01190056001804d008900260048edc801b08f45e84003866e0b8c04b816b0a4610cc3668653049a0054175800d000603343b98ad10752124a006c33705c6025c0b5852308661b34329824d002a00342ed81030eee2b446ab875882070cdc171809702d6) (q (ReplayFast.packedGroup 6 0x84e17682130b162c1c3dc84d903e23a4a126c24d0d7e0eea005c21700150dd6285900a86b7045c16c82d707ca197c09443378d46368a190c10502510b7e08b82d905ae108c1e9868f0d7e0b7a17bc4d9010d0bae6d186051cb50ba626f86b2839b137c0e642e388460b7c361865f06fd0b7e16c82d501ea0eea164c2a51d710b16115814d096e068a146c595004d07a670c865303d1093616b82d90d1d01b6151806c8427104c5ca8d4101c61c3c62f8ef0841710540ed41f3857a0aa420b81f2840b0b0c226410d821a1c3201cc18b007107f623d84cf004d002e005835a83f3002c1ff41f380160b8a0f7c00b0791076e00583ce837f002c1f54081801602020ddc00b06e906e600583b88327002c19b41878016093204bc00b012d000e005800282db002c175416180160ba20a2c00b05bd0506005828c8277002c1024139801607f209bc00b03f104be00581f281bb002c0dd40cf8016064a064c00b02c1031e0058140817b002c09740ad80160372055c00b018d010e00580428063002c01840278016009a00ec00b0039015e0e7815e803710ec0dc8212802713645d9400b8026002c09c8137017a006a028c2b503dd004e00580510bb6004c0c381bf02da076c15882bd0efa1e243ca879d0f22101c1bd8b5880a31e64005813b026e004c00d82a70116075426c866b0e4d006e005813b026e02ac009400b846203441668237089e111c00582c500a20bdc26087831f7e006c6fd83211975014616680cf046e1e5416282c90f120324068820702720c043c8837b1aea336c67d8cbb00a2015c03f8ad90c6e18d47268647028a02b42af841f04150b263c48137006a0dec3c842c5819e08dc22a844707de0b14164822d07da143c77543ef8192176c16282c91e7e38da0b6c0a102d90fb61f683ef1c6d11763298e19084a1174094446181de3afa22ec695137d114e78081810c150986130825b0535001602a807f00090e1e1c389b68803162c5c9403980723dda1ffc119018e0a0a1c9c10502410d6e15f81ab03f605ec2ed82af06b6031c08c8fde86b70abc2ed82bf03560a0c73b839286330b0477741cf8002073a106c31904190a1e1438b6286b30afc1ad429784120a5a125c22f049505b6157816c811b1854046413d827a0d62144c5651c810a1615c8e7284f3105c282419b8512066a011c47900450926142824884eb09d413c42eb83760baa1adc21d06b50816160820487f711cc7fd43f780163dc214bc2a117590216239808483370a5c0cd43f59e7e14821f5c4290772183a1e7c42907930aa415e82e2866b09142c442e5870a0f6c83642e38c2e0fec1e74281884e3cba0edc2af03b5092e0508bf88433081c00b8cff03c235e2108c5db1ff1082e34d8a2283d31de40f28fa8830f061c00941db8a02415a0b6c13b026e05b20dfc2bb042a061a0b6c50b03b5058e28d8bd4819b136480540c38ef23cdc7d440a3883e0f5c2048430805707a40f28d58802700ac00982b904fa04f409b8251049e166c071858b019a1ffa027c2a109c20df4036402b80260ae43ea40178a32115c0f281e319c9004e00b80130bb61fac00980170bba1f8c3f7875b08120f5c15b90230faa03bc0b140178146004c14285db08aa111c09e8137002e40a41678251049e00ac2c580e30196013c3de8b950e55028e603801780260a142ed813d026e1e64128824f05161c9a009c13b027a030c154829b003e13647ac80c30016005c009813b027a0aa414d8045014613fc1f7801f09b217dc200844f02da3e5c176903e82db04ec09e80c305520a6c0098045019605b2061c211037e030c15287a28187084406181bf8276004c09e877b0535030e16582110416032c09b81bf0186331c0dfc137037e06f469b421184220b3c09d813d05960a6c0098045011640a43a987270f3219cc3c8841f0822193c36783c28417007c71b821104160a9439887eb00f610443eb875b0fc60f5420f862b0d65084609c81370332082e1528780830f04ec09e82a720ae413c14d416da0761e020b1c139027a0842066cb950e6902fe2da83c8817709f4133408d89da023430883e707e6394c14084d6811b09f41448e5307d6135a02ec1711ce500f601e83f708021b1c141405980b231fc0858d0280b304140838c72807f080404681fa807b016401e82bb054a0b3c01f805d03a22ea202ecf59007f016415d83f51c4e0a9471b81ab00ba10dc0ab803f0669017602c80a1007a01640e8825508f6017415d850d018202fa034cea914dd017602c82bb03560a9459f83f51c6e08640a080c10e3d01661fa8e290576389c0d582a51c62074c0aa805905c602ec26a4059854a06ac0e982bb07ea0e0423f8b3f1c6e07e438f806908a500f60d583f5054a0aec01e8b7d05060a6a01ec2bb035600f421b82a507ea092c365829a807b00f41fa82bb173206ac0b182a509b2133400f8b3f00b211f4060805c80b30fd426c801f1c520aec0d583ff087e11cc06081fb00b20334624833b12be050e0c38c9508c205b464b40cd87fe11cc066405983560aec15283ff0a1203040fd8473087e117c1fa84d9003e38a401e8b9902c60b3c2b381d10a3206dc0ef8059019b032c5784059879a312419c805904161a147268143019a3acc01a405980b225ac4b3896906f60b921ffc2bb07ea136400f8e27054a) (ReplayFast.packedGroup 6 0x17a41eb83672036363a332c2b30999198e4f9815313c9197e6f78d8f03ca33d2324cd951ae6078467c4611845a11922d4c92306fa245a0e1c1c30c2111fe1a185a881030f6c040405788fe015a0dfc619037d16262ac85888c7313f45c3453189fa14c21adc35b1f450b261558f8884b70ae416440df84b6037a02ec2bf00b9165e4fa837d1401115e2c885970c710d361b7845709460d32323c07b000d180e07782e4878b107c38b86590d9e26fc7d48f5b0ef210c42d0851901de02941e243cb856e0f2a1c8c0a305460e443674523884e148a2c0c57f2046029407785808797109c70c8653025604a405280ef06de38b428c8603079519162bf86438c7a0102320c0ef0c7f02941fa44cda04613342bf4581884e0dbc7168193079513966a08581012719cc3598093011e1374272843c8c7b029468a463981ba0dba1facf3f07e918de06b80048c6b2c0c38786b10ea9133607780a5099918c6052836e8c5733ec6ba81e11b2d157e271855e8c5302ac0ec455f8412157a313ca8f008e2a42310ce630a5a0dba30fc1e31ae912be70d84ae865b0a9c11e82c9177a01f407c832d1f15185615182fe8c2310a469d8452838705fc21381c3094a2e2c2f844af9c3a12ba0cac51b032915162f08f188a4b10a42a244d3884e070c7f681ba88af3cfc213836f0dfe38b426941bf8a4a06fa10cc21908ad183600085208c17041c65d41d380fa074a300ccbb1bf635d48008ddc8bf30a9c16741bf857a06fa1adc2bd06b517de78383c101de0f3405745f1885218141e545e98bb617a22f7c5b5050917a620a8f2480eb168428c80748ba711cc7e945cf8852070a2e5c49f0d45133679f83f50999172678385af0b6e05b21c5c56f09660e2c0ec45c388522ca42a2c1a11bd215221c5c28f035e09ac2d78026866b0e2c19a43f5884e1bfc1b78e2d07960fd42db84d2899b109c1b78e2d1d920f2a1a4c42706de0db435183490b850cd62d7833487f70fec266850d0c2e15122a4c1a10a9206622e2c1a1033211e477d45c389463b022dfcfdd03b116ee23d85868b5313dc58f459f9b2616246fb85511bf916262a685571bf1161e63e81d6830305245bb8e3082ff3eb4780817f0302305a269c4d30a8915d646988c708d6233a2b9c1d908fe074a2b8c0f700fa09822b5c49f0679159e27b8b2482c3105c0b045658b6a09b22a4c479097914c611584b70aed14a670c86530ef22fa47d44187851e061a293c41f0c71148e71683ca87eb10a41fa451781f203dc00e44f78a1213dc013432d8b6e16bc19643159f82083418a8da88093052c024451587161622108c24304210cde1ed83368a1f074c0eb847318f114160aa8f911edd13ee0a48e3103ae17bc5bb44f597a21b32278c40b080e229a26dc50709ea009a26bc1cf04a1097612e85871e5513562218e32898722cc023886c89831a5c24cced70dad10f624c843c897710242198e4f1f4112be32786308957137c27089ba870f177c73b41cd8bbe0e1a002c1cd000910f60e6843c8937073435c4499839a189a24bcdeb1bda11cc1f244938b16179201ec21500790bb617683dd20d5120e20588b4890305c418f80a5170511f61a18e9314e911a607785a109122772233cfd70d99118e24490750509113e1458250802710240308013008110663278e1b0ce63a74359440f847a41621f6c055014e0e4e3278e1b05bf073415184111c4a048c58180d700523b2a16cc67303ef07dc35942d78b421222169c469144509de32c8717137e3d6c126c5a101de12220e6c44f049a103c0e6877483df0f6c10941cd85be07bc20582d905ae0b4c13b85d7022a39e420d824d0bba1d942fa876d07721d841f681cc85a707bc16f840b022a0b6416b844f07260b4c1dd84191cf10e4e207824d0ee909de126877084e716d4244424d85be107c0f7840b089e0934218827704e61b3c811864f0725113e1eb82de85a710541698617089e2fec1cd8c3c878b0f341e2440f85be10740f7840b05b20b5c2ec811507ae39e21adc537037d0b8e154814485bf0b7c41c876906b6208c1e982e286b707bc1ad8411081e20d440c84558bb60ee21adc1ef0ed20b7c41c82b7084a176408a82d905ae1a441ad871d01de1fec3f28c030911113e15486170be50b7e16f8835089b10ac1dd4447858216b4309443b871620ca046c52501190b7e2eb81ef082210ec41182df0ed110ee0f785f510620e142ee83b9103207341bc880b07b6396c2da87fa88470d0c6d141ef83de1d12040c385088a0d0c72f80811d250f161e2852e866f18042ff85190b420cda0f7c3d703dd0ffe1c283db1cb50fd62da83ca849b0b6416b8117083e39e20f7c74503de10243a585db080e1cec12683b90e810b5605c83f483df1d140f7841d0bb20b6416b83ff0e4507be12687410e8a0b6416a82d70e9e10a43918117083e07bc211874b0c2e307473c44238e9e09343a0842903de1d14391841f084507be3a28405081207bc3a544238bae0b6416b83ff822e39e2126c24d01ea1c8a126c745049a1c8a1ddc41503dd093616a82d908360eec361865f022e04a47ad8277049a101c204874f0e761d2c0f9c42b03e50fbe21581ee87db1da41bd85f50ed90fae0718304849b0b6416a824c87cb37a425e43cf8b361b6a1e4c021077314841fa80b70095073616982d70399))) (q (q (ReplayFast.packedGroup 6 0xf7c3678e1b080e19941b5c85912760ba449c40fb80d603ea1b3c3df0d9e386c32786cd0462005c20382b91a763d240a9827f053a0a9c2768259207a0b8e5e881050242224212cc4d7069101261eb804883c71924015c02b19ce078c671404984b2012400b838505c6252c30e860508520e141ef86cf1c36101c25882c885c7187430283df0d9e386c17184ed03860f7c3678e1b080e09b4077903d05910b8e15e82e286cb12945c542c991a2210c17488ce84b30b3400b861d0092173c4aa8259002e187415e84290c260e147dd8193077e385480e836b1e1a06e41a5859d1e8200720adc59d01d6056a12cc0170c3a01242e7894a80df046c7c0804480930e141ef86cf1c36005c30e84290042101c03784ed0592157428c860509621514483838f0b160a9c1c285f104620af4214825906ce02dc06280c1009614942e1840306ca15c41ca804884b30af411883850be214f421486ff06da0d2c12c83fb0b863b7c06580ed03ae34441d6438f9a82212212cc0f901ee02ac12c801c866f151420382b30afe0f7c369862f0d9e193c1e5855f0a0e0cdc4cc42c984620e14164425980ee034a037c385002e187415e842900420a94037855d0a6e17c412c8073018a01dc79f836d06960074170900d036901be0378231070a005c30e82c9857a10a42a8819282270524055845b0b760602037c0170c3a0af4152838507be1b4432584290042125c2ae85370be203bc12c806f00e6031403b81131e7e0db4071834b003a0b8416481b484b3157415e8231054a10a429285c301be01ac07b856106ce02cc025801d071e09622b0c36d01a60d2c0558f808abb0af411884290b9e3eec36f8d530a49125e1188385002e187415e84291b1e125c2a8c6050781125e21485cf1bde27bc2a68551092d15161ef86d30c5e1b3c327834d0abe235a283c4df09c626ba27cc877156a2632276c87513c60ba44f0432d857a16d42e782e38bde3e2c29e8b8a8327363c21485cf0c2637bc32f81e30c7635b20aecab5131500c620382b5008214641968d971f76078c7318d74802f057430d82a90bb6005c1e684151ca617cc26c84ed09f216441718237003e3c9406e85cb0af5005e0ae861b0062082c0c983770a0e08dc30d801714a2054c5154017846e186c203841d056a10c402086cf0a32193c2bc857b0a0213b417184a1002e02942bf88db156a2132283c54713f2279c0a989d88327064c0ae820b07be1b3c327861b0552101c11b84151c96394c2f984ed09f21644013850706920acc29380a508ad141e20382b500820cb628c857b1f76365c2598c0b0c3d064e0ae820b0c3608dc33183df0d9a3a8c0a788e882bb0f5c01884070326107421886cd1c3205741bb837b1a1e246c36a8f5b0b42293c0778489145105762038193083a10c4366832d029e05721e5c899156a26b20aec407083a10c4367864f05520d34488815d12090cb6203846b02b2078615484d711d623a40aec2b91eb2166c11e8ac904a213640ae81ce82b3101c1e5407d8156136c0ec81d7035e01f40ac80268327082c018819307be1b3c32785db0a0e07844608ab5148e274c5368f590b360c1411682b90659141e2ed89f30ce20ae411689e51eb2166c182832d89b2141c07480eb003e0cb2258c2b30bed07f644e8ab51361078610580310326105415481e11866394c2f985e90a8a11ec2c881fd0a2208b46cb84b11c0a0d9c72e862a896315440f18dfb094235d20f0c20b00620b340c983df0da618bc20a84070aba146470f8efb0abe12c4159857f03c212b44dc896f145613ec06583628963387c77d819307be1b4c3178415123a12c425680b703c233da2aec4071f7612c415986310afd12c61ef86cf0c9e0e1420a834903f217a4484834b0b3640e4074846181d6007219bc4ad0ac607942ae41e18a32387c2b08efb03c230946b785451cb9064e1bb837b14f905be1ef86cd0ca6386447a89ef1eb626fc12689e080630aa40b7861b066e0f3411b8415070a394c72d84ed032600c4258857a866f101c105816f1c9615ac20e84310d9a1b3c0a7864f066e0ad42304337883a10c43668653066d15ae11b861b0cc6101c30d82a90b021af4484446191aa2ad4423434991ce2ad442c414f8ca63864213814f1eb60d244df43cb883a10cc3668e19084e053c4648f5b06930fe4230416f869205bc2b5841d080e10cc36683cb09ae08b4332c66511d6054c474466588d624440a9890482df0d240b7856b87ae0dec20e840708621b3432983cb11ea141615a833682df0b341eb8349083a101c21986cd079605bc26bc407083a10cc367864f069a11ac46a82d3108d0d364718ab510a905be20e84330d9a0f2c154816f11d623a415c823d07b63d642cd8c2109ad05be20e84330d9a0f2c15482b508d613ac0b785a10a3224446d18fbb120a0ae47c580f7069608f400e80ab0a090d2610582a9080e0d241a6837b1272285c1eb8580869b30cc31983cd069a10541c28545018a396c2b582e28c670f6c6fa4581856616042bf80a50dfd0d26105840706920dec49c8a1707ae19921a4c20b069208b43344349884e101c338866f079a0d2470080a501de18cc3364671942e23e44cb8885083e0b4a337c4070cca19b642c88e7033a24e2334c20b080e0e1417283db1cb603bc1a48d4d014a02dc31981f911f2) (ReplayFast.packedGroup 6 0xa8c31a401b8036005c0098231001a1d543678e1b0591006e1eb800d0026006c00b80df057a0e141ed8e5b032618146fa40df8c3a0e52024c90701be2c0c482403194323e844cb400d87ae00c4203841f08661b3c70d8017009208b400689f11f422632006c049001a0b3469d400d802e004c024822d00620032024c031080e107c21986cf1c36004c00b804901b327c44f782e910ed01260188407083e10cc3678e1b0026006c00b80490852173c69d80d901de03e407b8fbd014a3cfc1b6834b003a01e406982cb01563cec69f84ec81b316d424484ec8093107c30e802302a60122018c0d90035004e00d8017025a0f5c018801307be1b3c70d823711ee23e44748fa108521ea40df88d5108e055c5d040318026101c20e843300621b3a096c3d7002e006c009812d02fe18cc1ef86cf046e1864152864f05a105fe00981e2825b04b400d415d818a001a096c41d07be1b34329850480270f5c06c841f046e004c01186191a7604b2011c40708661b3c50c84bb132e0a9c0bf401381b20914203841f08661b3432989bf0b4238647ad80ef0ef2029415b80d90d9e08dc244864f10ea278c151867302ba2e84009808b0046034a0b7c3cd18250366203841f08661b3470c82b30c0604a2015c1530c8e00aa024c407083e10cc3678e1b02de278c1748874806308dc327884711ee2ad4474826311a9006e1eb801b0092005c06c803111d604b609682a5046e27c41078e8b0cc504b60c3812d11d1061e43a818702b904b60f289f28063036400d8049046e005c096803103d20a94745891483d304b401881e387be1b3c70d8909030e241c7d088d6830f08dc1538e8a806308dc018412d880e0acc29380a5207a08dc318862b1852182a06cc3df0d9e386c327801b009208dc2a38017080e0ec40a9812d11d221d408b841f156a278c0ae86b31c4a19cc6a08ba10bae0d3c1ab8d110d1e03646c1412d846e054c69d8407025a241c48480df056a0104030851909b215e2096cd3b057208dc0a983df0d9e04b42fc82e2825b0f7c36681e91b2d006e1eb801b0092005c09688eb002e012400d8187025a08dc0f182a507be1b3c327861905a1078e30c8908830f04b420382b5008214640c38237000e3eec062862103c5061e4838407056a010428c84eb0b420f7c3678e1b046e3e84165838f01be235c2c5806100263eec26c89550a6212cc0b68e63048e14540c381e2825b186409689f3025a09164f8820f87be1b3470c8f5b0ef2015420382b700821b5424886cf1c36193c07887c509ca21da0f2c3df0d9a38647ad877900aa101c15b80410daa12443678e1b0c9e21d43e180f109ca278a096c3df0d9e186411b803b05962884537889d0c9e12bc0fe403b880e0acc321852680370f5c10783df0d9e193c0248619046e005c00d803b025a0a94168814b880e0ad402085191aa6001a096c3df0d9e386c30c8407120e3e8446b890901be0a9c11b84eb056a01042d085191f76004c2b785bf1816188a06fc2a3109100ee00d820f00921864203903d01de00ac4ae803987be053c366402b857208f4707803b00ca001a00dc20f07be1b3c70d82b90092186411b8017080e006c01c89071f420e3c2c588d7054e242401084eb056a01042d081e501f203dc0fc80ab0056037c2b88515177a01dc0a5812d034500ae31181d90ade00ac06281a083cb09ac136828f048609140bb817503c900e63278619046e0a9401c82d186922164257893a80730ae420384eb056a01042d08519050a3e2c0ba80f7084e001c03b80c51d1a007200dc0170092083c203903d01de006c1ef86cf0c3208dc01c842705c61724162814d09fa0b42171ce1b0c9e03244618fa110e5032655a89a480730b2c00b8049041e101c81e80ef00360acc29383df0d9a045c32986b10d9e0ae411b85d91f522f4422e851903ce08e4121824502ee05d413d80390a620324055838b0aed00e670d864f0072223c7d0886680732ad415189a280370ae411b8547054a08f470780070072032c01a824f04a20e7c1d18cd71b1e006c6db420f8092186411b82e281b3083c2c180d90d121a0a171c3df0d9e005c19b82e305390cde1ef86cf02fe0a944f242e3883e0f7c367864f0d9a194c15c8017056e26fc5e8845d0b4208f406f88751e0e05741f883e713c61b9c5d08e250b1634447f8429d908e23a424688f683cb0324314415d87be1b3c327815c82ff386c50c88851f42265c25789e480930f5c14e81e5098a01240bf842908a60b8c068860085c705fc15e80490852352428c829d066d05fe1ef86cf0c9e0a74024840702fe08b412c82e309f105fe14e81e50092005c203839506ce0acc29380a502fe18aa1b3c3df0d9e386c32786cd0ca638641ca89f30ef226fc7d48f5b0f8a27c443b80550922168c0788092853b012400b84071a760f5c1ef86cf0c9e0a741168259001a0b8e81e80d10c1500361ef86cf1c36193c36682b904b213b40068670853b101c0248d3b07ae0f7c3678e1b002e054c1ca84ed207a054c1ef86cf0c9e1b3415c82cf04fe0a7417141e587ae079421480491a92146411882bd06ce0cde00b82cf07be1b3c70d82a5054e0cdc27641e5802e0124118839506ce101c1e582b3207a149c07780a51b2e07947028c570a450f2e1ef86cf1c36193c27682a509f221dc25789f0872b)) (q (ReplayFast.packedGroup 6 0x1be20f8113000e000c110840703ce07a4037811b07ae10c4367864f08ca07f208dc41f135e0b4c535406f883e101c03785db055215b41eb84310d9e193c55a80c9047a091c12d811b1f02011407c8e64848f08f42b681b1036625244a1805d01f203dc2db824587ee0072037c41f080e0f5c21886cf0c9e2ad44ea89a30bba173c13985ef054a08f403581f500de09820f4c00303d20914308803d1441091600181e91f0e29ba0f4c03d03d2083e05c800a83d302fc52441e784420aec0f286cd0d9e38643298fe90c9e3d6c4df81ab156a03bc2d081e7091205644d641e7934205661bd815883cb107c0d441e38c363e7a0e5c22108cd06fe55a88d68353101c1e14193956a03244ea81878c36054a0bfc6cd0785052e1108fd6800f000c089814b04420f5c7c3816502fe2154422837b000d05fe2ee82bb01461b3c70d8fa110e221a443384df1a76173c11e82a5003e3bd20b2c3d705fa0574471837b03960ba20aec2a305fa107c05182ff0d9e268424689ac8297178c089861d000608840ef83b107ae052c36686cf0c9e386c0ae8fa102ca023c42241658ce60ba401c85cc82bb0a9c37a802b1092054c425414b880e10c41ef841d02b9044e00180af817214d41b7408f81461b343678e1b1f42023c439403985fa028c01c86cd0d9e26943d08e190ca6193c70d8f5b1f5226fc07980f109221392047cfd710d100e615182fd022a0f5c2eb8407083e028c36686cf0c9e386c33981211a821acc047834f01c603942c5858d09ba39e43458383060a06a411d89b1056e1a32015c1ab05763fa401e889080270aec0d58d76801b059414240078396011a001c0070026000c477800d00563b642cb83d700710036003800311de107c0098a01001a28141eb843113d21b3c2b68e1b1406011c4c789db054e08b42f7832d04e605d40a48c0f02250036003800311de004c15b8ed913ea165c1ea86b7015e1684077800d13d1000e0038193000600ae202802b07de40ba001c193084e001c0a5892700060eec49240038296001c0c98927002605fc0df82e51dbe23fc213838507b6061c1e080b3000616ac2d881e30b3a06ec70a802683c70f6c1c2906b07560bac178835a837f178c21385cf0a6e0b9407b80f911fe0a94196823d046201ec08985611636012c69f417f800e004c2d4817f0ea9052e1eb814a830f109c1c283c10b560dbc37f81bb05e216741d2414b800e004c0c9814b202e40f405281870326109c00381bf14b60eec52c41bf81de004c1fa4187883e10c4367903d202e02a40538e1b008e193c00381870fea0b7c44941879c36011c32780ef0326001c0c385b509121f6c16f888682972a3c1eb903d14ae03bc2da814a8327001c0c9840b109e064c2058013000e06fc238871d0d62078c1ef83d50305078e1be8182837f102c4554193856a004c0038193025a248a0c9c013000e0ad409682b507ae1b5481e8a570b4203bc0a5c489146104b628d82fa8027001c2fa814b140a1074009812d0c36280a0a5c5f5000e052c00b83d7124e107c11b8a5b08621b3c0c3801b02a628d20c3ca35054a08f44d988ae8297052c0038187046e064c205902f05523d2444941938c3640ba0c3c237030e249430d890b02a623fa0c3c3d7056a405c36a8041204602942d0851901de0fa40c382a90c36115c2f9418794b21224519414b800e052a0c1ced9113d052e204841d02960f5c218817f92161b3c47f816f854a08f44d9884e829710241e28117056a10742ec83b107ae0bec05190170daa408c28c81e70d6202942d085a301de03c429783410d1e0e0c11d827b0546224c2448886825b08dc4f4815313b5005e20280170057102c457401b8c361864548401783b640ba009c4090bc60f5c21886cd0d9e27a470c8653053a3d6c4df80ef0b42003624489da800f001c006837b002e004c00d8a151f421c3c47a86b10145006e00b8013001a0dec203817f025a004e00680170026060c00d8013800e00341bb8017002617d4203802b080e0bf47d087050e1e38643588859083e0acc095812908620294077816e8027001c00b840700260a8427483d700c1001e006837b002e001c0a58a1511ea028c36783a71101052e003800d002e052c0c1c5f5143223e405186cf074e22120a5c0070037005c203801b083a0f5c21888eb053a1b3a00dc2b70035001e003800d06f6005c203814b02ff05fc552893707ae0acc2668d3b14d505fe1bd837702ba05fc48d838507b6396c2da891082ff0acc1eb841f06f6101c21884cd0d9e34ec1d3889882bb0dec49c83911181052e003812d801a0dec00b8407056a04b400d8936825b0ad420e837b080e0f5c21886cf074e191442a4007801a005c1bb8407000e004c015c2370bea29fc49d83d714de40f4077802b1491019630c8d3a80370f5c322401387ae0ad402085190026244c1b7812d120d001e00d80650bea239c1eb800680cb006c1eb83770bea001c48e89090c72019448a812d846e05740a94065870a0f6c72d836f01ba16bc48a40078bea08dc1bb8407083e0acc81e857f086203bc05286cf074e229444e889106de08d40a980070a5a019403d818280370f5c20e840708621b3c1d38407046e004c42588490296054a009c41d08621b3470c82b5008214643188778801b006c0068013002e23d447b884701bf) (ReplayFast.packedGroup 6 0x193c55a82a7028a23e44f2816f02b311b4138812101c6166c7894145880e030c1bd907f07a210c43678e1b017e24241b5823d1cde15d2061c939017e285a054d07f080e24bc54d88b714460b4c36789cb1c360ba45318a3d153a0ae401e823d141a0acc1eb902301de08d413584a70b72164c564897e80b7001c001841d080e030c1e8803108621b3c327805b0152244455a837b08d623640ac88ea80b7101c018814510aa0dec235805b108d051615c8407083a0f4421886cf1c36193c366865300620514174817f0442046c0a581bf08421aec05c82a904e214647f981210402038c0d980431e2505fe203841d07a210c43678e1b00621b34329814505d20dec23581e111ed0516327834d120a00f466088f4818710742038145116621441bd8a2308d61b3443e8e190ca60884061889502e221720a2c41d02fe0f5c0a2417f883a05fc0c18a2305a6072c46f803d1201060e20e84071256072c1e1417f883a101c0bf837b144611ac36688f11c3223242348f5a82ff101c4958a0907ae40f427580ef0b42122451c416f9492286401e89d4828b243420384310d9a194c15b857f1f52297c44a80a50a320dec23582d313d61c7c4d4408f94c2297c30a889480732a6445982fd138d00ae1748912802718f47d44007800e000c01c8225080e004c45b88590056023c0b788c2805713bc36682250055004e83f8225080e004c0a283d1006210c442286cf1c363e840b78856828b0aec2038851011e0adc1eb88b5112a0bec2bf82a90c36146405281ff040205f40d981448073001c01c83af02fe05bc367864f156a004c06489d5091a00b20bfc3af0d9e193c55a8225080e00c400988d9037e08f415281531366186c4724039800600e40b7c2a903c500e683f81df080e004c1eb84310d9e193c55a88df00722722054c84b00630adc2364007880e000c00380a9004600c2054c0070006101c83f816f07ae10c436686cf0c9e02a44f98a63017e392c1a440a98ca602a47518a1c82df41fc20383d708621b3c3278ab502de178c11b8e4b032505be83f83d708621b34329817f1d5233040b788e882ff392c751899c82df08dc0c34023857208dc30d9004800f101c0018007004600c683f83d708621b34329889d10ee330444a40238006001c018822f080e41fc01183d7086227cc3678a63017e2424131893a8047101c1eb84310d9a1b3c329802301533aa401dccc111d5008e4f58a61121a0e9c01d4007880e000c00380230063101c83f80a907ae10c436686cf1c32193c70d8349156a00c480389ca8153101c1eb84310d9a1b3c329864f1c362ad40548ea919822352054cab507ae101c46f89c913221ec415b857f204626fc05480f10b4a1392003c22f080e000c0038023804622dc44280bf10b1008e0118851108e044e1e985a709d5008e15b846d10fa0f5c275903d0b4203bc2448888800f000c83f8407000e008c49d83d708620a9c48480f9895e1b3a011c00320fe001c203802307ae10c436783a7153a286405fc2b308d9008e001907f000e101c83f84330d9e0a9c01182b308da28f4049c4af1539001e203800707861b343678653002e330447b826311d1005e49682631201001e20382b708da0f5c17d84310daa408c24886cf0b42168c07780f101e6193c70d848914761f7c0494003800605bc003801703ce249a00bc16f000602e411083d7000e005c20f84310d9e386c089800302fe02fc4498a5b0202185c2178a590d2e269a05fc0bf030603e4457417f87ae005c20f84310d9e05fc52b421f8146393c02340f9807a054c327801701f2185c12289c281f300f40a982a50c9e187410f85cf04e6421c18c80f90116011469f4183910e386c51a856d14661a5c596899a82ff2a3c4558a310ada0a9411e89b3151905be20e80030442001c0bf8183109e23fc19f840b07ae146429d85410862242c02086cf02de09c432780ad07d604820c1c113000e060c52b837d1db2292a0c1c11307ae1074003800304de0df41238007030509be1eb841d1156091e2058467086105fe1108247109e23fc3aa840b0d9e242c0bf864f02de098646e8245853e0912123c1df056e09841eb83df11261fd4367840b0c9e0ea4811857f134e421c078824684c308841eb846707bd091e0488004848b0484107c0e30b360c120bfc41d041e05fa10fc9c110d6122c4cd416f8d9e1b347eb816f1249083e01e8bc911fd082e03d80d283fb04fc1ae412782e23edc13480ef024e0a1a0f4c2bf1d71079e2a1833e83cb0dec3aa40758172087a037cab5134500b6367864f03f9001e0038003022601bc016885510ae016c7b3885880b70f5c1bd8221080e1074216884b0d9a194c05c884302e2016c0ff80750c4500b6110802d03ca079c0f4837b0eaa1b3c3278465069107a67b3893883cf24dc472837b04de2ad20f2c02d03ca184401e890883cb00b47c3893a805b1074016815912220b4c46c4159807a23ea016c41d0442101c08d83d708621b3436786530c9e2ad40df88c502e201742d085fb0a3200b20a5c93705a6239208dc03d041e241a037c113000e000c037811b0296226c105889c829708840a5856d10c605c41ac828f036206cc3118ed30b6e224407c80f70489052e20f82bb118622fc69d8a230d9a38642408860823701bc089800303ca1b340a581591131)))) (q (q (q (ReplayFast.packedGroup 6 0x69c28d8bd50c8201420d4c183047a0ae4154818f142608240d38e85117a0a7c0ce8a8b035206f633b859b1eb206b612884d91f6106a65098e1903d61bc40528445152d060e0c7818314863a644ad41838352063c5218455030506a651789df033a222a0c1c1930a362f5407a8a36816f02cc05b8097030600720c9cea9140d063e7338350830f0b8420b859b01d60bd45b3418385ea0d7a0c0c0a5088905fe21580b91e9505be1a28026826704cc44b416591e607a4481403f851e090401f415d835e2fca0acc1bb0c25052e1608e731f160d94309412f842e06ac16182af0016030405a804b1c6a15cc1c384db025e05f41024145837210ea09ac1ad1f2904ce4d5819d13d9049e09981350d19006628d80188207052471881810516040a08dc2171c6903fe11e825681ab06ac15f821080b734fc0e381028037097c0c74007800e035408040078006001c00d805b14a6004407f902f09de1b3c70d864f14b2242c44986b3017e19cc26c89e90116088404389a7043e06f452b86191a39040602d8007143503fe07a890a8193168413a405b80b6032406ace670035032600388870816016c00d80070006185c51688ff017e04044ed408f8bea006a02dd02f0006001c00d80c909de1b3c70d805b047a035404788ad109e011c05f886b007a21ea047c23d054a13bc36786cd1c32106c00d80071366249405f8a03011e25da06ac2a5205e13bc36780d5136622ac42786191f3e02fc43d40d5951a249430c8f9f017e280a02dd02f0006001c00d80c909de1b3c70d864f0d9a386447f846d017e2b3413889db014a016c51880d5024628cc04580470bd60bdc4cd40d5800e221a02dc22300b5032654188a7123e28b4152823d136602a636780a28037001c0548a5b0152001c001801b124e2a14457840b075e11b436782710c9e04841078a348037000c00380a9150a006c548840909de1b3c70d86271386249c153840909de1b3c05f8a05042a1bd445740c3882a166c75740a9800e000c0548a53000e3aa448540a98186006c00380a901fe035420580c881ab035401884ef0d9a1b3c329864f08e223fc477803d04c103fe49188ab01bf102c01840a9800e000c27880a8818740bc00d80070186035401884ef124624943678e1b11fe1a5c48588dd0556122a061d02f000e000c4538a83123e2a0415180c3081a036620e864d0c9e195432986cf0e223ea47e8843281870a8c0ee80610a3612ac7ea89fc8037030c003801b081622bc064cea9109d006e00d80c3000e032430d802b01b1006e0618007205e006c06cca5b0062242a00dc007205e032406a802b047a13bc36782a51366006c018892481ab22bc018884e819313bc3668e1911fe0dfc51a40c38006001c54284f10006001c054c91f056e0f5c36a902314a60934516408d8442125200bc237011a0cac280835301fe005c067405b86d20c5a01cc6510cf60712015c23702a5005e23a857c800f001c01580170072399c02d408f857a086c2408b8e80b7001c054840707a2106c21886cf1c361b3470c805b159a02941cb840708da09c405f83d1083610c4367864f01860574047405b80b605940a5408f956a265201cc02b002e001c7338007000617d401c885102ca24b201cc03906f6107c04784bb05a622d2047c86d02ba2722037c0b9043a05c4101402b802e001c226802a809308c47a4402b880e000c00385f500560f4420d84310d9e386c327804908da09c4037888d05fe223a037c06f01aa1aca015c44d120200e420f8a230d9e193c70d802b05d2130a02dc8451f42215a015c06f1169005e00b805b000e3e1c0038e67011e101c1e8841b08621b3c70d80a901922444015884a815317d4003408f800e000c2fa8e67011e24ac42880a91259012620383d1083610c43678e1b0091032620383d1083610c43678e1b017e0362047c41f011d005e02d803d002d02a61bd80de802f016c00b840707a2106c21886cf1c3608f4003822d08ca04c405480c910aa215c26f85e5174a210a064c40707a2106c21886cf1c36193c11e82ab05920524564824f0b3a038c29985868153101c1e8841b08621b3c23680bf04e202a4061c88305fe2202054c64f047a0aac257812101c6093c0a48950802f016c0038003045a119409880170352107c0544017880e000c3678e1b01860f5c064903d002e2142064c0030d9e386c11e8407020a032445988b510ba137c2498ac88193193c15584af023e25f40458149159216ec22d40c3941221f41748a0a80b7016c7c3800680b7016c203841b07a210c43678e1b000e18441538407045a3a2c27680bf0091016e003800300b502a60f2892a80b7240420f86110bea28e451d8615111100b62448285001201ac7688f10800f001c02d8407000641fc05483d108621b3470c802d1182216423680bf159a22741588271110a029417f822111860aa400588631e9205c4093835903fe353c0d98f0b088614447ab402d880e41fc05483d10862030c0648a21007a00b2064c407015227cc05f89148187101c83f80a907a210c4367864f156a386c06181df028a0ba40b782a9023603240ac83488237101c1e884310d9a386400583e302350516523803d13a5030e203907f01520f4421886cf0c9e030c1bd81450ce202fc12c4145880e41fc05483d108621b3c70d80c305d2) (ReplayFast.packedGroup 6 0x21b445a80f3009e022c0decf0f114106ce1598417116621b40d3820907de22dc28d8471112a06fc5ea4165800e24ac0d9892d037a237c050885102ca232a0dec2a510a206cc49682a3034e082434b84e10e1a1c3c33d84350382389409f80e31e8e24320d9c3d7082e2144205819507de24ba0d6c0d902410106150804080ff01fc42a40f187ae03c2001c065000504062ee83b881e7069c1048499008d03c649b81951275036e3278e1b05b103360458f0e8083069c2eb82b3083e045c21890230daa010403086cd0b4a168c28e84e70d1a126c06d8624814f10242058856811f1024241407f908a011c42b401989c20a8400c405b8142075a02ac40b0566107c811857f0862015405386cf1c36016a032c08105320ee202dc6970725014627f808e807300e4474805100b6277475481ac80b700e4474810100a213fc4f180a30d9a386420489d700ca279415b82fb17721de2028c039020223a44f0805113ba016c4f184090146087c23686cf131609c470d80cd0bd5016e01c88e91d5227940f9810080a300e44f0810111d201444f180a3043e1b3c4c5822d01420a0c43a860d1741014601c83d7020223a420b81db13ca0adc43a840b00a100e601c83d7000e13fc15285f500b6102c0d9841f08621b343678e190ca6193c70d807f057208f44d98bd1143101fe4f989f10f8a1de47ad8fa9137e19cc7128d410d6601fc07980f10996168c2d280290b1e10f20d9c40b07ae0a9447b88f9083a10c420788ea80b7211c43b8883110a0ae411e84f5014501460ee8bb90afd00e600383d7037a107c02d80390c3a014415c823d02a608b40d988831432102c5e881c880a3107c1eb8877038a102c21889f100a21b3a01cc007082e00e42ed841f07ae166c7ac84d909e6071415c823d060a030c0718231003e096c58d80830416071c20584310d9a1b3c5e8864f20d2265a0e3c881110a21e45e8837d091d071620f83d710ee102c218898d0f8a27cc367829f056e193c0908123204615fc07280e70009016e00381bd054a1774733805b01461b3c0d9822d014212bc0e283b910f9071605186cf1c36102423682710bd6136422d885a80a3386c02888768367028c36782a5036608f40e2405b800e399c20985dd054a27c40e3822d01420a0c805834308560b7402d41c787ae001c0de841f1cce220c20584310d9e193c4f8823d142a104c1528995053e421c090808b01c60c1476285951e1e39ac09c89fb098e0e6c1be84ad1bd507164d98881043e21920dec3d711ea211c0de88f7038a235411681c70c3a054c47541c787ae23d442381bd11ee071446a80a1045a0a0c2ee81c70df6148447841c787ae23d442381bd11ee071446a822d054a03e20e2c4e10d2e19ac387834301161ac474983df06fa23b20dec84708160f5c20b83ef11f2107421888eb0d9e193c1e7859b11aa0c1414f8438836727c44c6821f13dd06b62fa89e483570d0c58f41a9856a04b20c1c4130c9e386c71286731a821acc071808b0b1613641b083f90305064e0758f46831f0544818418388260bb41d640818a42008404082e48303084c53b417988e222620b2c229020504be2b3802681ab1024205888e813f2e745e8407d8686104c73a8ecf1cd5014670e900a80470b3411b8e16802f32d481283111949002e00586bd0046005c005896300fa08fc028407d845a13ec0a48ac9013e164c2cc81af004e032c7248f5480a33d642cd822909f62b24055824100e6136c0bc8f54802f008c005823d045a0ae4157859b1eb2094426c801f039d002e50f80170576008c0d581df045a0abc2ed800b025e02d40fc80d5070e01f40be81651836290a00bca1f0046392c00b89df147e290c4818ea90a3628dc5ea80511f51005e0118617002e385a0b0c0b9026e07fa08ec16d01ba1a4a01cc0a10a163baa011c0231d4600e2064c2ad17e102ee0588fca815b09fc05d4023943e008c01cc03914ca02b401c818f154227342ed88b9126209dc754864f15262ad41dc8a86815b00e451f4095847a411425f8959093e0a1201cc18f007223844cf89d1135608f408e8ea9138a264c28d8fab17aa014638e80ef0cba18fc3bc403980a2243c02880c9015a214c04a80391199025614f82211242138c55a80950172194433d890f0267007c15485db03d208f47f981a50366064a064c0ad031e014449a88f30a363a141048fff10a6243c14f81a705520ae411e81bd0bb2194c33e868d019217f2056c90300a30144056818102c2295444b8ab51d5219340a78a5c80a302b40c08133084a27b47548209034e146c0288a5c8303063c0568a6882c3176c75482d514b904ce0998a54815b060c11e8181015a047674c80c2815b060c0c0818f117a06a45458985007308f44a1829f04420aa42ed80b906b23fcc0d281b3015a0584182825109b2038c09f82d51562034c0458039023906a615c8221117a0a7c11e82a90bb6138c55a8095003e194412d8efd017219ec0d28ff3032707140568bec8303060c0d481ad057208f42ed82770cf23aa40c082090772064a0c0c2a90bb6060414f859b1eb2030c26c8231003e3ad20c0c42510fe22c40d3851b00a3060402841bf81de1c6c11a867f1fcd06b60c181a9047a0aa475482770c9e19e40df829f156a27fc2cd8f590412069c0d641bf90fe0824212887f1162)) (q (ReplayFast.packedGroup 6 0x3b641e440c38186102c159800f000e01940968a3881bf0354061800f01af001c03280551479035606a800701ae037c03288b481bf003c2ed80070772222206bd0070cba1c7466040d580aa003c448405580aa05fc00340c3881602fa02ac05503e6001a02ac007001e00e406a8055109202fc080888881830f341ea82131449015600385f50182030c06b810112021f7c1eb805481af030c0808a3881870ec41d781830d9d030606a8907017e040451d40bd868607342e0847e816f1284136406380c603f205ac51904e902c605c8280815f028428582af0235028e2fa83d10836028c20484310d9e006c00383b10306026a051c01b00a2241c44780df1491026e4248ea91121004e009877881330afc7da4095854a0252027c4c9009d025e2218144811f00e44ef408d813204d2027c28f04b900ee2158343082600ec02780f28113107c051843080d322443f68055148d012e20f840b086206543668e191eb61b3c327840b053e01fc843809101ae012a033c3f107fa0502025ce19022e00162ec82b7024e001201dc119071200ea01fc0cf1f1500167ad80050ef1006e007803d003602bc007402d88120a8c0d6401b800e003c00d82bb0119006e776800f007e01a400d83d700cd006e11e822105760a94016817100ba383c18f818f0036011605a804a805b08f411082bb054a022482f802d0c0a16b42d98f1d012e011400e815b033d019e007803f00d208f411082bb054a187483f8f590b3609e406184d91e2605c402e8e0f01c6019c55881a103fe168426380ef04161464045808f17ae026c1f0840b116e21cc1de86f70d7e09c433c8132813710c481186cf04e2193c33c8121026621ca047d07f011e026c1f0840b077a216436087190d75026e21886cd0d9e194c32785fb023e2162047d07f10a2237c205829f011d01a611e822105760a9404480c10b9e09cc05e853900d2145a044c1b101620d1c04d8088807f003c15282bb044202dc0bf8eed0c3a16f413c803f1aa203c406140c19dda18747ac859b09b2007c01f8f6f04a60a6c07481b1003a02d4222403f9eb2136400f8279051e00fc05880b50182061a078c161026e05cc0b7402d847a0a9401640c980123c4205ec53f0b6205aa05bc00f01721112053c23d03d2000412840a39f4a1b3a049c30f1bbd023e21886cd0d9e194c32785fb05e5020e6a8802680ff0a7c205812080d33dbc0ad828c809f104c1a180b6808312d4640400f8082003c01c403b8bba10ac1b9400f87a20a9400782b301ea02fc1f0840908161bdc2d0803b057208f40278ec51e26166c2ca81391d52230a01dc3d1001e0acc07a80bf07c21bdc2d08409000e0ec4008803b09fe01a415282bd0c322dc469782db0c1e0f7429583f3163e3a4c05e8083167d00ee05f840b0812226c35e861705661bc432e871d017e102c0bc889c801f00ec11e8007001e13fc152807f014e13bc04786cf1366044c42c407f8c3200aa01dc3b1000e003c27f85f5014e13bc04786cd0d9e060c329803b10b1003e00380930146003c1e7861d045a054a007c0a30126001c1d8800f014e13bc07886cf0306386c03f400f847a104c15285db0d7a3d642cd82791d5e1364279830504a2032411a8ed1001e06d412d82cd003d032615c82a502ea062c0bb8189004e005459f80831636034a051c09312220f4448a81950816212a049c3b10126102427780a3047a0a9436789b31cce386c03f80c908c60c1476285950271032600385b30b5a13dc80540a3800e0ec420484ef0d9e060c42540939cce0af400382a50762244c11e8093045a02841418bbd0146118c7a3814911a1028e2d985ad025d024e733893708260a9447281a70412215c05383af053e1b3c3278679210e048404580e31e8e04fc72c408f822624ea027c2b3076202fc07a83e10dee16847c590751ce501060018039009e01042fa907f00a2023c00380a101f2140c45a88b71782028c29486cc811f0144047892d10a2024c00340418072000c02780c900a217d4020800701f30acc20f808f07ae024c81180ef153a1b5416b8a60808300e4001804f00a203242fa808f10da1cfc45a88b707ae0102064c051011e21440288007125a08dc098907f01270f5c0c186fc809f00e4001804f019205940498a9911660f5c204822d083e0a9407c8430812703241168165083e0a9400380a1011e06cc0de8093030211c4235871706fa12bc23e4181879a2a741ea8180812710c40ca80930d9d06f645b819507aa06f20d9c08f045a0acc0d983d70afe408c05280ef083e023c21886cf057a08b415284af059e0d0c2158a6106e2181424441b3868610ac1eb857f20460294077889506e21224302815281930dd4003404f8072000c0b28007009e03240d989c70f62272402a83cd07aa084c4da41b387ae102c20f84310d9e193c70d81b3210e07dc54c41b388160acc0ca81b31056015454e41b38816107c218857f0d9e0294327908701160d0c21580f380fa0dc2064c04f0816105c06489c707ae06541f789ca8193105c027840b0566107c14f80c907ae10c43668a5f057208f41f78bd101e5032620b83ef04120a7c0d382b3083e045c079847106aa1c5c11c86790d7a03247ac40f38816107c1eb843120461b3c0778a630c9e0ae411e82670912048425382e707d5013e20f81b31166) (ReplayFast.packedGroup 6 0x54c0f24047810204c2021c11f05fa06a200bc33d002e009a01cc3390256009e01c8027008600ac0ca4039804e035c30d806d008600e43278e1b1c4a3504071858b060a065201cc02700861864025809902c1009e0ca806f01ae011c0b0800b00da000401c801900960acc02182a5047a26cc32c86f1004e061204cc2770329024e2fa80d881130a947a34019882200640fb40878016062a037c087001604b41528137011201bc02480ae80df000404c823d054a071430e89b30cb2401c0b980278bde16d42e78385038612946a88537004d005e00b8193012607cc6534045808a04ca000c00101fa0004003806f00023a6409040a99b3a152c6cf40a78c3a079202ec11917aa0142022c12309c204b201bc0df01e602fc17e80b0802b048c09980c305fa04c2000c03d054a002c00080e3002a0a1402e8037002a0a140be80bb0911005600a8265040a00540b8800101c6002c152803d006f07d401b858b041500de0b8817b047a094422c80a6802b0004005822102a608f4152803d057e383c00a80450c0a00dc7858ab10012094430e86050ad216e40d0844302bd00de30282bf1c1e002c11e85af077e187406385690152031401b81fb0362145a054c0a9090a41f2022c221047a000405d8015894616dc78e8ed080030a9401e8221057e005400084a3094e07fc062849f019100061528221047a005412985851d8a000415f819f0336080c0228fe2819308f42db84a71c1e06840644015854a3d1c0008221050a12240bd817d002a096c0fa80bb847a088478e82a5040608f41108f1d057e02ec76880eb81d6145a105c0df172a02fa054c33b0151081611e82211e3a0a9415f80bb046a05f41018f0d08c1080e11e82bf00023d1c1298ec5002a16540cf4027831e009a100c065037d043608686b283ef146c7d58bd519ba0fb438b4029884a176401441f383260c3465e4193802e024c191830b1951024e1938325012505a60678268802f005c81283290626375207fc2ab01fd04ae0958315041a05a20a1c2ab02aa064a095c31502560c6c1818ca8825732741878dac822b08240794029822a137c01441298016046a048c47b04a1001634b866b05f21c1404880e50009049e21f8ee0821f043c683810b1905043e083810518ed01060208111021e31c2000c2930002093a054c143034202a2014c2a305d20be433587050052386409381290c6e04aa0f7c5890b3e154c2ad8e0883d701fc0ad813705d205120f4c70706dd008e13f8d308007000c011400b8006002a0f3c00316e907960018e1683c7000c7ff41e1800626f20efc0031e9907760018e8483b7000c52e41cf80061fe20e6c0030f65072e00189928393000c47941c7800628420e2c003153d06fe0018a88837b000c45d41b5800627b20d9c003112d06b60018a1e8353000c52a4195800629320c5c00314cd06260018a68830f000c4e24185800629ca0c0c003125105e600188b082e7000c549416f80062a520b2c003152d0586001891882b7000c4294145800624820a0c003121d04de0018930826b000c3f041338006267a098c003145d04be0018a36825b000c51f412380062902090c0031485047e00189aa8237000c4e7411980062382089c0030f1d0406001897a81fb000c4ad40f98006253a079c003128903c600188cc81cf000c4b140df8006260a06dc00310dd036600188bc81af000c45140d5800622a2061c003111503060018984817f000c42f40b1800625ca057c003130102a600189688147000c4ff409b800621fa04cc003141d022600188b8810f000c532407f800624ca036c00314f101a6001893480cf000c545406180062a8a02ac0031425014600189d08097000c53d404780062022021c003144d00e600189f68063177c2f08026805b1524262401b84fa3d72007c49d0131001e48180038036003c00380030162014401680030146240400380db015100b60078007000613fc05180b11475000e0288007001e015420e802d120a000c48382a3006201b4030837d079a084c47e403189b2138401c88d6800700b40018051001e001c05788d7053e0aa4110840b12020ebc47d86cf0c9e01fc09180e3011609e405c8042805b0154028840b000e003c018804b1faa00b40328a38805b014420e82a308160454003800f03be00b406c80e301ce0394339800501161b343828431008e0f341ea8fa71331012e0018051081601540188007001e28ec51c80af133a0f5c025405580a2001c02a8a471212019c03486cf075e02fa034c051001e01543278e1b0ce6011c359808b05ee2692033c00300a201540078007149202bc4d2829f055208842058a3d07a20ebc07a80890d9e3ef451080e30c9e029409182790116010e20b85db06863fcc7758f0f00ce13cc1ee80430309014606a80550135001670c800480730284043400f807201a400780070182014420480c301460f440ca890480a30304034800f1092241c205805103522412061c06512010306034800f00aa2422034c039001e030c03480d7081200c420f800700ca036c36780c10861035e03480c3001e102401880d5800e01944444069801e01a405180d6817f019451e40698186003c06a8409017e001c02a8a3d00d207bc1ea8a2a81ab030c20480bf000e015403288b68187003c06a80df0186028c00380511476))) (q (q (ReplayFast.packedGroup 6 0x34ec00440358026000c005861d009500b60018013001600b430e82cf054a0792016c1ad0016062c040800303320524009806f005a138408f402d801a004c040800303320524005866b011600d428981271e0600b42678e92806b004c00682f901c6020400181990292043c0088429006a3cd402140818026059407e406d802601bc00581290412071a015c01300163b8a009c5f5002600ac0c440138056004c0a040698d0e136401c4013801a00ac0d682a5084a0adc08b808700063aa40ed806503520bf408f80690e2e1964009406988220a8c2eb864f1c3638943398d410d660394045834f0b1a136434781d90706069411d86748057002c01585f500da0034034807f00c204a413b8ea90c9e05bc55a820080d301b400682a5047a000401589b30e2e01a413b81190392330417e818100ca0512034c06d047a0a9400685f513661964000802b026e019403440738016048a036c00b0bea00ac0038121002a3aa4032812e805717d403682ab000600ac15c814301020cbc0a480e9012e02c4810807302ea17141b7408180da0034001808104c6030413b80f08103002c06f406d8002023c0ee806d0242002c003800d084a048c5ca8d410e0a3864190406d8b1604840058007001a000c0918ea9025e0cd4036851901ba3ea438b8ba1029a03f2036c007001a000c03680fd0a62031c0b6856f02ee16dc254406d8af21364359814f0e09017e02380b70979011e2628021098d00e61138184806b0f9401084c480530adc014402f805e020200bc039073a005a019c57700ee01ba010c033040e11e40108475096e1edc0f240338042026c6cb8197013611dc01084b90185008625b80030042026c23b847308ea00cc2e98085013a032c1d580ed00d900ce019800b1e52077a019cdff0ba237b2010c021032e00cc069861708f212dc037847308ea12e401a8255008a048c15381d509be0f7414a8046806b065c23b8473096e0e6479381df0196174a010c479013611dc04984b908ea020c23c809b006a3e4c333869f059a11e404d80350066034c30b84b700de10ac25c802108ee11cc22f805f09be02fc052808517c604c43ae89b680bf02d4091403388f2026c01a847708e611d425c8dbb1bfe00cc7c986611d3e017c65b81111bad017e0c88d711eda017c6eb40d388e611d425b861d05523d5a061c17d1b8502d623c8475096e110421f87b7054a02d40c540bf896e01bc23c8475088210fc27081330f6e0a9408f80b580ea1872052c03302cd027e0b98b8e80bf017c177409b896e01bc23b84731e52026c25c809908f211cc23a84b70006003404f81e1054e07545bb8130813f0be407182550261026e25c80990136002c0df409b88ee11cc7944097800601ec7bf40838106376c65c81111b7d024e01a848700663262041c0831b66047465040838256042203ac23d031e020a035ce19038e401c0b7400d8366002c00680010135003605f80c30126036c1538049000601d40a4861d001a069469f904f086d003604980db054e01240ad81bd00ea08f4564861d0b160acc037800d00d616842da817901ea401c1e986590cb61bdc70d862d07c217542ab85e480d7052419782a705723e2c142846301ee01ac0a180b0801b024c06d82a700920ae40ad80750c3a0cbc00182b3011a10ac00680970d02181432e8f8b050a118c07780f700d6049400e80ab014a034a006c2a702b60acc15c842b012e1464302800d03d9025e11e8ac9065e173c309844702f20e7c2d983d3178a063c05d409382b60acc0de807500de175c0f182b9054208240d380c3054a08f40498e190cfa2f4434686f101b205e42da80b50b9d024e27086770e0a0a5c76685e680eb17d406c80c3017e002c11e8075037a024c04d815b03ba3aa413b80db02f2386c5648149012e162c12580ef071a12242f285b70b5e13640b6845b01960b1204bc1690c3203647548179084a3d6c32e871d0bfe168404680c3065e03ac2444093812e03540ad80931d5201940bc40978002026c0d3800b037a0a840ad82b30572175c2fa80d91f42027c382405b820a06cc005818b03ce000c17c84d909be13840d4811f01420924141852080370be4270811f0006136426f81a90142006c02d8b950b16073c155838102ae07640da81af003206242148097037205620c2c1f1020503ee60780fa82fb32ec0888ddc82f7069c10484c082e709f47994169854e08ca084ccaf021232e20b2c09501cd000e118800282c301940c34003846e000a068c017073600e2001c0e7000608b4152816100060254068803882c308f45538f431e8d057e15182a101b504de02882fd00cd04b618e81cd00a207dc08c406982ca01a480380548107033c04140b1845a02c2038c30100e1009e1ec802682570c6c013411d861e009a088c309004d04261818026820f12b401340bd885602f206bc2c102d1013e148804e80b708b402d409788a2025a064c22d03f1027e08b809e818f08ac08e40bb80620c1a054c15b00de046403f8697000e0a94386867b000208f40e48297027e113c044402f805e0ed41d98d1a8103345c01783b71b1501de0f7859f0152167c2a785551b4101060408040803b01dc039801c816302ac0e9406d80da044482340af9a3234942a98d2a81330de40134081820a04240838c7480db32cc0848c7e8097) (ReplayFast.packedGroup 6 0x1941ff81230262003c08380990219004600181ac801f004c03784df00ca002609880038012004c001800b001e18740a9400f8012021c007800d00360044009806f0016196432e8e1b0e3a0ba40f580a31f56019a007c0090022021c0068005002601bc02d800f00720062007c01b000a004c03784d909be00d40a24009802a039c00b801500060af4008800f02a600742e78009006608f400d80050556004c001800b09b2020c00f850d00ae024200ec6090c0a052a00bc01500060af4009806f000a003c00e80cb01ce054c7c5860500ee034400b81d101fd007600180050506005415e801d02aa008402b823d01cd0086002801d02ae005400182bd055607640d7803f01cd007600d80050556004c001800b03ae008c0488586802b005400282ab001e007200dc015000a0aac007801b003b05241b1801d181e3c3200dc0e700060014050828300220aac007801300de002c0a9823d057218745de842b02961814067850900ed00560468004802300f4002c00f002601bc001801109b2002c0ef80770a320014000817f00b6017427080148023003c009806f0006002c008861d0036144c6d28e0d0ab6380a00dc0130016001405c801b00fa0dba00dc08b001a00043358086802b01fc5ea80608023001400780130006002c2a1817f0a2600ca002c01300de002c008800d002a07240e3800509c219ac17e8055011600ec0514015802601bc0088209002a006c010801300de0034066817a8043004c037800f0006008200dc015002601bc0088209001e000c00580df0036008608380271b3201941ee401b802601bc005807f0022003410481a7053e003c001807b0342068c09f81ab09b2135402681c1084601ac33b4015802601bc0088209001a003c001800b03be144c01b8d9d020e01ec00a819d037d005600180130016077c03780110412144c6d2800d001e07f418e40058542004c03784e1022e0012008c1cb02320acc0e6800b0236004c037800d02be10440fb80510022077c2f58705026638643788187002a173c08f4015854a0af40078013000614dc29e80f3059e01d47558ec902a235440dd401182320d0c00886590de20582008c00b02361064006400f801e00540d6400f802a0204001800f001a021c081806901161002007c011001a0054009806f0016003c07181410036062a007c00f0102063400a82a501f60644250801304aa01041ed8f968023003c040818d002a0a9407d81910006079c0088059004234040858c7a8043003c0408191002601bc00585530ab2043c1448c8502163422008c00d002a002c07180110b160082008c00f0102063400a82a501f6038c0068251002a079c007804f004a00442e385d11a59009600a800b00432e540c540118026003c25080110bda00540f380810322009401085c7190d0096007801503ce02040c685c71a2500862378025028e199c773869f00e2147c0298d1e802b003c040818d0006002c0b88175002a08f41528089001a0944071858b172a01fc015806d00423b441cf807902dd0086005801501020034009800f031a0224071823d054a09442c58b9502e2071c037802b025206740df84a1004200c41dc402b8102003c00a818d047a0a9412884a1057205d401080c90b2a02ea00ac081001e05d4250801300de002c006801100e6005415380c90092187401582f9017a137c098402b802a004c040800b000e003c0b8808f031a000c00680731742196404682b3054e012430e81750192128400880e3017a143c378809d015604bc28b80e0802b01cc040800f02e2002c04780130942004400680a9056600541ed8045025e195c35940158026003c2508011001a002c10980148023131401084bc801f00ac001802d0196174c062800f002607a2007c02d00f600840098003001612f424e80110c3a02140078153011e031410c40118042004c016807b097a1274224804702d60f741d0801100be018c06b4011802601bc00181e7002202ba015c02d002601bc00580430056008403d84bd008e1274093802f010a05ac0f3801107ba0e84694854d1a550216009800300161874062809f043206d2017c01300de000c005802f02d618746d28da70a96365a017c01107ba00ba015c02d00261314198802b0efe002c01b4043805a004c021805f098a0ccc009806f0006002c0008235011e0454003807902020f1c2da80a680f303d41e98d1880bf004c010807b00bd010e01680130016010c30e82c100f2008403d8efb008e05ac04240798026010c005861d005a131404a807906620ccc225809315620eaa049c4290b6a145c1e080b31c59003e01680130006008403d84bd008e003a017c003005e076a042c26900c7090c031404b802601bc003812102c6023a021c0030026012a01acf5b2016019a00cc01300de03c408980f900320302016c013000600b415d82bd05720b1c04380e7033204fc01a8f5503c900d6006801300de04b40da402d80060204010802d006a3fb402185ef050a054c6a78085019d020e26c84d1003e34fa021c02d0006020401a8fed0042010c1538083027204ec0ae825f09b2007c5de40838006010c15382cf005a020401a8fed0042024a021c02d000602040cc80351fda00847d98043059e020c049c26704da159409e8d4f010b181c70a408389a60022021c2cb015a)) (q (ReplayFast.packedGroup 2 0x28a007c00b001e000c091400f801a003c0048003000a06dc009806f026a07dc0904001802200040078003002a03d409740158012000c025400f8006001a004c0110006004c037800d0002023c0078007002a04bc80386591c360ba40c18008802b000c039400f8022173c28c85b5001a000c009806f0016) (ReplayFast.packedGroup 1 0x1a000c00380030016048c0008009000600147ea812080030004004801300de002c00781c900aa071c006802900ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28401 : (runProg 6 (evenMask 217) (s28401,get4 s28401 0) p28401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4508 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1198,Z5555,Z1198,Z1198⟩,⟨(R u109 Z2326 109),(R (R Z6572 u99 99) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7810 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z5111 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),Z5803,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2556 113),Z6772,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3542⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5241 u26 26) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨Z2775,Z7176,Z2775,Z2775⟩,Z3866⟩,⟨⟨Z984,(R (R Z5408 u20 20) u112 112),Z984,Z984⟩,⟨(R (R Z2055 u8 8) u39 39),Z6376,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),Z7646,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4262 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u72 Z1235 72) 96),(R (R Z5597 u26 26) u27 27),(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨(R u45 Z2394 45),(R Z6602 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨(R u72 Z289 72),(R Z5151 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1509 29),(R Z5865 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2605 113),Z6845,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩,⟨⟨(R Z694 u16 16),(R (R Z5280 u79 79) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1834,(R Z6136 u99 99),Z1834,Z1834⟩,⟨Z2809,(R Z7354 u104 104),Z2809,Z2809⟩,(R Z3923 u26 26)⟩,⟨⟨(R Z1040 u92 92),(R Z5439 u26 26),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u106 Z2180 106),Z6422,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2999,Z7678,Z2999,Z2999⟩,(R Z4317 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),(R (R Z5645 u26 26) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2507 113),Z6654,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5189 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1592 93),(R Z5994 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2677,Z6876,Z2677,Z2677⟩,Z3719⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5317 u20 20),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1871,(R Z6200 u99 99),Z1871,Z1871⟩,⟨(R u103 Z2832 103),(R (R Z7531 u99 99) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4167 u78 78)⟩,⟨⟨Z1117,Z5479,Z1117,Z1117⟩,⟨(R Z2236 u99 99),(R Z6462 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3050 u124 124),(R Z7746 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5086 u20 20) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1403,(R Z5696 u27 27),Z1403,Z1403⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨Z455,(R (R Z5217 u79 79) u112 112),Z455,Z455⟩,⟨Z1712,(R Z6028 u64 64),Z1712,Z1712⟩,⟨Z2749,(R Z7087 u104 104),Z2749,Z2749⟩,Z3793⟩,⟨⟨Z933,(R (R Z5357 u20 20) u27 27),Z933,Z933⟩,⟨(R Z1974 u104 104),(R Z6264 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2865 u64 64),Z7590,(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4219 u79 79)⟩,⟨⟨Z1154,(R Z5517 u26 26),Z1154,Z1154⟩,⟨(R u45 Z2298 45),(R Z6536 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7781 u64 64) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4449 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4569 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z5573,Z1205,Z1205⟩,⟨(R u45 Z2332 45),(R Z6580 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3245,Z7833,Z3245,Z3245⟩⟩,⟨⟨Z244,(R (R Z5121 u26 26) u78 78),Z244,Z244⟩,⟨(R u93 Z1490 93),(R Z5809 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2575,(R Z6797 u99 99),Z2575,Z2575⟩,Z3559⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5246 u26 26) u79 79),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨Z2779,Z7184,Z2779,Z2779⟩,Z3875⟩,⟨⟨Z1016,(R Z5417 u20 20),Z1016,Z1016⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6384,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2942,(R Z7654 u99 99),Z2942,Z2942⟩,(R Z4278 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1239 72),(R Z5613 u26 26),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2420 109),(R Z6610 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3328⟩,⟨⟨Z317,(R (R Z5160 u78 78) u112 112),Z317,Z317⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5956,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R Z2626 u99 99),(R Z6850 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3649⟩,⟨⟨(R Z747 u16 16),(R (R Z5298 u79 79) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,Z6150,Z1838,Z1838⟩,⟨Z2817,Z7378,Z2817,Z2817⟩,(R (R Z4128 u20 20) u78 78)⟩,⟨⟨Z1065,(R Z5448 u27 27),Z1065,Z1065⟩,⟨(R u106 Z2185 106),Z6430,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3025 u27 27),(R (R Z7733 u99 99) u104 104),(R Z3025 u27 27),(R Z3025 u27 27)⟩,Z4330⟩⟩,⟨⟨⟨Z87,(R (R (R Z5060 u26 26) u78 78) u79 79),Z87,Z87⟩,⟨Z1304,(R Z5652 u26 26),Z1304,Z1304⟩,⟨(R u113 Z2511 113),Z6662,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R Z5196 u20 20) u27 27) u79 79),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6002,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2681,(R Z6992 u99 99),Z2681,Z2681⟩,Z3741⟩,⟨⟨Z920,(R Z5326 u20 20),Z920,Z920⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6212,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2841,(R Z7539 u104 104),Z2841,Z2841⟩,(R Z4176 u78 78)⟩,⟨⟨Z1131,Z5497,Z1131,Z1131⟩,⟨(R Z2240 u99 99),Z6470,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7750,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5090 u27 27) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1408 u92 92),(R (R Z5701 u27 27) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2528 49),Z6721,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨(R u106 Z495 106),(R (R Z5222 u26 26) u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1736 u42 42),Z6046,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2754,(R Z7117 u64 64),Z2754,Z2754⟩,Z3810⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5377 u20 20) u112 112),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u103 Z2023 103),Z6278,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2871,(R Z7599 u99 99),Z2871,Z2871⟩,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z1167,(R Z5523 u27 27),Z1167,Z1167⟩,⟨(R u109 Z2314 109),Z6546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z7789 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4456 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5579 u112 112),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2339 45),(R Z6588 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,Z7846,Z3261,Z3261⟩⟩,⟨⟨Z264,(R (R Z5126 u26 26) u78 78),Z264,Z264⟩,⟨(R u93 Z1494 93),Z5816,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2586 49),(R Z6820 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5254 u27 27) u79 79),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1826,Z6092,Z1826,Z1826⟩,⟨Z2783,(R Z7312 u104 104),Z2783,Z2783⟩,Z3879⟩,⟨⟨Z1025,Z5425,Z1025,Z1025⟩,⟨(R u106 Z2166 106),(R Z6400 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2978 106),(R Z7661 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R (R Z4294 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4695 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u72 Z1244 72) 96),(R Z5621 u26 26),(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6624 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R u72 Z329 72),(R (R Z5178 u78 78) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨Z2660,(R (R Z6855 u64 64) u99 99),Z2660,Z2660⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5303 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,Z6172,Z1860,Z1860⟩,⟨(R u103 Z2821 103),Z7390,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4138 u26 26) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5453 u27 27),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z3042,(R Z7737 u99 99),Z3042,Z3042⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5067 u78 78) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),(R Z5671 u27 27),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5206 u20 20) u79 79),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1659,Z6010,Z1659,Z1659⟩,⟨(R u113 Z2714 113),(R Z7002 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩,⟨⟨Z924,(R Z5338 u20 20),Z924,Z924⟩,⟨Z1936,Z6224,Z1936,Z1936⟩,⟨Z2847,(R Z7543 u104 104),Z2847,Z2847⟩,(R Z4188 u78 78)⟩,⟨⟨Z1140,(R Z5502 u112 112),Z1140,Z1140⟩,⟨(R u12 Z2249 12),Z6478,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7762 u64 64),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩,Z4416⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5098 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1468 29),Z5757,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),Z6748,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩,⟨⟨(R u12 Z513 12),(R Z5229 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u106 Z1752 106),Z6054,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2764,(R Z7139 u99 99),Z2764,Z2764⟩,Z3823⟩,⟨⟨Z967,(R Z5384 u20 20),Z967,Z967⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6290 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2879,(R Z7607 u104 104),Z2879,Z2879⟩,(R Z4247 u79 79)⟩,⟨⟨Z1181,(R Z5530 u27 27),Z1181,Z1181⟩,⟨(R u109 Z2318 109),Z6554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,(R Z7800 u104 104),Z3206,Z3206⟩,(R Z4468 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4603 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1231,Z5586,Z1231,Z1231⟩,⟨Z2382,(R Z6596 u99 99),Z2382,Z2382⟩,(R u96 Z3299 96)⟩,⟨⟨(R u72 Z276 72),(R (R Z5134 u27 27) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1498 93),Z5858,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2590 49),(R Z6840 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5272 u79 79) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1830,Z6118,Z1830,Z1830⟩,⟨Z2787,Z7336,Z2787,Z2787⟩,Z3883⟩,⟨⟨(R Z1036 u92 92),(R Z5433 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u106 Z2175 106),(R Z6414 u99 99),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2990,Z7667,Z2990,Z2990⟩,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4707 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z5639 u26 26),Z1254,Z1254⟩,⟨(R u49 Z2490 49),Z6644,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5183 u78 78) u112 112),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5982,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2670,(R Z6860 u104 104),Z2670,Z2670⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5309 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6188,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2828,(R Z7522 u99 99),Z2828,Z2828⟩,(R Z4152 u78 78)⟩,⟨⟨Z1107,Z5472,Z1107,Z1107⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨(R Z3046 u124 124),(R Z7742 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5072 u78 78) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1359 u92 92),(R Z5678 u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩,⟨⟨(R u1 Z415 1),(R (R Z5210 u27 27) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R Z7010 u104 104),Z2734,Z2734⟩,Z3765⟩,⟨⟨Z928,(R (R Z5343 u20 20) u26 26),Z928,Z928⟩,⟨Z1945,Z6246,Z1945,Z1945⟩,⟨Z2856,(R Z7570 u104 104),Z2856,Z2856⟩,(R Z4200 u79 79)⟩,⟨⟨Z1145,(R Z5511 u26 26),Z1145,Z1145⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6488,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7772 u99 99) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4432 u26 26)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5105 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1477 29),(R Z5781 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2552 113),Z6766,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨Z558,(R Z5234 u79 79),Z558,Z558⟩,⟨(R Z1787 u39 39),(R Z6066 u99 99),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R Z7148 u104 104),Z2771,Z2771⟩,Z3854⟩,⟨⟨Z972,(R Z5389 u20 20),Z972,Z972⟩,⟨Z2042,Z6356,Z2042,Z2042⟩,⟨(R Z2890 u104 104),(R Z7629 u64 64),(R Z2890 u104 104),(R Z2890 u104 104)⟩,(R Z4254 u20 20)⟩,⟨⟨Z1193,Z5547,Z1193,Z1193⟩,⟨(R u109 Z2322 109),(R Z6566 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z7804 u104 104),Z3211,Z3211⟩,(R (R Z4493 u27 27) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4512 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1199,Z5557,Z1199,Z1199⟩,⟨(R u109 Z2328 109),(R Z6574 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R (R Z7811 u64 64) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z226 65),(R Z5113 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1487 93),Z5805,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2557 113),Z6774,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3545⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5242 u26 26) u79 79) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨Z2776,(R Z7180 u104 104),Z2776,Z2776⟩,Z3868⟩,⟨⟨Z985,(R (R Z5410 u20 20) u112 112),Z985,Z985⟩,⟨(R Z2107 u42 42),Z6378,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2901 49),(R Z7651 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z4274 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4675 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1236 96),(R Z5608 u26 26),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u45 Z2395 45),(R Z6604 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R Z298 u78 78),(R (R Z5152 u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1510 29),(R Z5868 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2612 113),(R Z6847 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3642⟩,⟨⟨(R Z695 u16 16),(R Z5281 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1835,(R Z6140 u104 104),Z1835,Z1835⟩,⟨(R Z2810 u39 39),(R Z7361 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨(R Z1041 u92 92),(R Z5441 u26 26),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u106 Z2182 106),Z6424,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3000 60),Z7680,(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R Z4318 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R (R Z5646 u26 26) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨(R u72 Z382 72),(R Z5192 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1594 93),(R Z5996 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2678 u124 124),(R Z6951 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3724⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5318 u20 20),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6202 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2833 103),(R Z7532 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4168 u78 78)⟩,⟨⟨Z1119,Z5480,Z1119,Z1119⟩,⟨(R Z2237 u99 99),(R Z6464 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3051,(R (R Z7747 u64 64) u104 104),Z3051,Z3051⟩,(R Z4369 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5087 u20 20) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1404,(R Z5697 u27 27),Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z6704,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨Z459,(R Z5218 u79 79),Z459,Z459⟩,⟨(R Z1733 u42 42),Z6034,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2750,(R Z7099 u104 104),Z2750,Z2750⟩,Z3794⟩,⟨⟨Z934,(R (R (R Z5358 u20 20) u27 27) u112 112),Z934,Z934⟩,⟨Z1975,Z6270,Z1975,Z1975⟩,⟨(R Z2866 u64 64),(R Z7596 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1155,(R Z5519 u26 26),Z1155,Z1155⟩,⟨(R u45 Z2303 45),(R Z6538 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z7782 u99 99),Z3158,Z3158⟩,(R (R Z4450 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4571 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),Z5575,(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2333 45),(R Z6582 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3258,Z7835,Z3258,Z3258⟩⟩,⟨⟨Z247,(R (R (R Z5122 u26 26) u78 78) u112 112),Z247,Z247⟩,⟨(R u93 Z1491 93),(R Z5810 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2576 49),(R Z6798 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3561⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5249 u27 27) u79 79),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1823,Z6086,Z1823,Z1823⟩,⟨Z2780,(R Z7207 u104 104),Z2780,Z2780⟩,Z3876⟩,⟨⟨Z1018,(R Z5418 u26 26),Z1018,Z1018⟩,⟨(R u109 Z2121 109),Z6386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7658 u99 99),Z2946,Z2946⟩,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1240,(R Z5616 u26 26),Z1240,Z1240⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3331⟩,⟨⟨(R Z321 u8 8),(R Z5161 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,(R Z6851 u99 99),Z2628,Z2628⟩,Z3651⟩,⟨⟨(R Z748 u16 16),(R Z5299 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1844,Z6154,Z1844,Z1844⟩,⟨Z2818,Z7379,Z2818,Z2818⟩,(R Z4130 u78 78)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5449 u27 27) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2186 106),Z6432,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3037,(R Z7734 u99 99),Z3037,Z3037⟩,Z4332⟩⟩,⟨⟨⟨Z88,(R (R (R Z5061 u27 27) u78 78) u79 79),Z88,Z88⟩,⟨Z1341,(R Z5663 u27 27),Z1341,Z1341⟩,⟨(R u113 Z2512 113),Z6664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5202 u20 20) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z6004,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u49 Z2682 49),(R Z6993 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨Z921,(R (R Z5328 u20 20) u27 27),Z921,Z921⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6214,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2843,(R Z7540 u104 104),Z2843,Z2843⟩,(R Z4183 u78 78)⟩,⟨⟨Z1133,Z5498,Z1133,Z1133⟩,⟨(R Z2241 u99 99),Z6472,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7753 u64 64),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5093 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1409 u92 92),(R Z5703 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2529 49),(R Z6722 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨(R u106 Z505 106),(R (R Z5223 u27 27) u79 79),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1737 u42 42),Z6048,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2757,(R Z7128 u99 99),Z2757,Z2757⟩,Z3813⟩,⟨⟨(R Z959 u20 20),(R Z5378 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6280,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2873,(R (R Z7604 u64 64) u99 99),Z2873,Z2873⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1169,(R Z5526 u27 27),Z1169,Z1169⟩,⟨(R u109 Z2315 109),Z6548,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R Z7797 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4462 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5580 u112 112),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6590 u99 99),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3263,(R Z7848 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z265,(R (R Z5129 u27 27) u78 78),Z265,Z265⟩,⟨(R u93 Z1495 93),(R Z5853 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2587 49),(R Z6821 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3596⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5256 u27 27) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1827,Z6094,Z1827,Z1827⟩,⟨Z2784,Z7318,Z2784,Z2784⟩,Z3880⟩,⟨⟨Z1028,(R Z5426 u112 112),Z1028,Z1028⟩,⟨(R u106 Z2171 106),Z6402,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2979,(R Z7662 u104 104),Z2979,Z2979⟩,(R (R Z4296 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4696 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1245 96),(R Z5623 u26 26),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6626 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5179 u78 78),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1567 29),Z5976,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2661,(R Z6856 u104 104),Z2661,Z2661⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5305 u79 79) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1864,Z6178,Z1864,Z1864⟩,⟨Z2822,(R Z7493 u104 104),Z2822,Z2822⟩,(R (R Z4140 u26 26) u78 78)⟩,⟨⟨(R u93 Z1083 93),Z5464,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2197,Z6442,Z2197,Z2197⟩,⟨Z3043,(R Z7738 u99 99),Z3043,Z3043⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u92 92),(R Z5674 u27 27),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z5207 u20 20) u79 79),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),(R Z7003 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨Z925,(R Z5339 u20 20),Z925,Z925⟩,⟨Z1937,Z6228,Z1937,Z1937⟩,⟨Z2850,(R Z7544 u104 104),Z2850,Z2850⟩,(R (R Z4190 u20 20) u79 79)⟩,⟨⟨Z1142,Z5505,Z1142,Z1142⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6480,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R (R Z7769 u99 99) u104 104),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩,Z4420⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5101 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1472 29),(R Z5774 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2549 113),(R Z6756 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨(R u12 Z517 12),(R (R Z5230 u79 79) u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u106 Z1753 106),Z6056,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2768,(R (R Z7144 u64 64) u99 99),Z2768,Z2768⟩,Z3825⟩,⟨⟨Z969,(R (R Z5385 u20 20) u112 112),Z969,Z969⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6292 u64 64),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2881,(R Z7608 u104 104),Z2881,Z2881⟩,(R Z4248 u79 79)⟩,⟨⟨Z1184,(R Z5531 u27 27),Z1184,Z1184⟩,⟨(R u109 Z2319 109),Z6558,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,(R Z7801 u104 104),Z3207,Z3207⟩,(R Z4476 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4604 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1232 96),(R (R Z5589 u26 26) u27 27),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u45 Z2383 45),(R (R Z6598 u64 64) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u72 Z277 72),(R (R Z5136 u27 27) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1499 93),Z5859,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2591 49),Z6841,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5273 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,⟨Z2796,Z7341,Z2796,Z2796⟩,Z3884⟩,⟨⟨(R Z1037 u92 92),(R Z5434 u26 26),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u106 Z2176 106),(R Z6416 u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2991 106),Z7671,(R u106 Z2991 106),(R u106 Z2991 106)⟩,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4708 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5641 u26 26),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u49 Z2494 49),Z6648,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3357⟩,⟨⟨(R u103 Z342 103),(R (R Z5185 u78 78) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5984,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2673,(R (R Z6862 u64 64) u104 104),Z2673,Z2673⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5312 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1868 u99 99),Z6194,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u103 Z2829 103),(R Z7523 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4155 u78 78)⟩,⟨⟨Z1108,Z5475,Z1108,Z1108⟩,⟨Z2211,Z6456,Z2211,Z2211⟩,⟨(R Z3047 u124 124),(R Z7743 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5074 u20 20) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1400,(R Z5679 u27 27),Z1400,Z1400⟩,⟨(R u113 Z2520 113),(R Z6688 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3463⟩,⟨⟨(R u1 Z420 1),(R Z5212 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2736,(R (R Z7015 u64 64) u104 104),Z2736,Z2736⟩,Z3767⟩,⟨⟨Z929,(R (R (R Z5347 u20 20) u26 26) u112 112),Z929,Z929⟩,⟨Z1969,Z6248,Z1969,Z1969⟩,⟨Z2859,(R Z7577 u64 64),Z2859,Z2859⟩,(R (R Z4202 u26 26) u79 79)⟩,⟨⟨Z1146,(R Z5512 u26 26),Z1146,Z1146⟩,⟨(R u106 Z2270 106),(R Z6490 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7773 u99 99) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4433 u26 26)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5106 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1483 29),(R Z5782 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2553 113),Z6767,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z5235 u26 26) u27 27) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R Z1788 u39 39),(R Z6068 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2772,(R (R Z7151 u64 64) u104 104),Z2772,Z2772⟩,Z3856⟩,⟨⟨Z979,(R (R Z5403 u20 20) u112 112),Z979,Z979⟩,⟨Z2044,Z6362,Z2044,Z2044⟩,⟨(R Z2891 u104 104),(R Z7643 u99 99),(R Z2891 u104 104),(R Z2891 u104 104)⟩,(R Z4256 u20 20)⟩,⟨⟨Z1195,Z5549,Z1195,Z1195⟩,⟨(R u109 Z2323 109),(R Z6567 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R (R Z7807 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4495 u27 27) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4556,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,Z5558,Z1200,Z1200⟩,⟨Z2329,(R Z6576 u99 99),Z2329,Z2329⟩,⟨Z3242,(R (R Z7814 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z232 65),(R Z5114 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),Z5806,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2558 113),Z6775,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3546⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5243 u26 26) u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨Z2777,Z7181,Z2777,Z2777⟩,Z3873⟩,⟨⟨Z986,(R (R Z5411 u20 20) u112 112),Z986,Z986⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6380,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7652 u99 99) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4676 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z1237 72),(R Z5611 u26 26),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u45 Z2398 45),(R Z6606 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3321⟩,⟨⟨Z300,(R Z5156 u78 78),Z300,Z300⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5871,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2614 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩,⟨⟨(R Z745 u16 16),(R Z5283 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1836,Z6146,Z1836,Z1836⟩,⟨Z2815,(R Z7370 u104 104),Z2815,Z2815⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z1042,(R Z5442 u26 26),Z1042,Z1042⟩,⟨(R u106 Z2183 106),Z6426,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3004 60),(R Z7681 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R Z4319 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5058 u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R Z5648 u26 26),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2509 113),Z6658,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5193 u20 20) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5998 u104 104),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2679 u124 124),(R Z6958 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3735⟩,⟨⟨(R Z906 u20 20),(R (R Z5322 u20 20) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1905 109),(R Z6204 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2835,(R Z7533 u99 99),Z2835,Z2835⟩,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1120,(R Z5494 u112 112),Z1120,Z1120⟩,⟨Z2238,Z6466,Z2238,Z2238⟩,⟨(R u60 Z3054 60),Z7748,(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4373 u27 27)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5088 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,(R (R Z5698 u27 27) u112 112),Z1406,Z1406⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩,⟨⟨(R u12 Z460 12),(R Z5220 u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1734 u42 42),Z6036,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2751,(R Z7106 u64 64),Z2751,Z2751⟩,Z3799⟩,⟨⟨Z936,(R (R Z5362 u20 20) u27 27),Z936,Z936⟩,⟨(R Z1976 u104 104),Z6272,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,(R (R Z7597 u99 99) u104 104),Z2867,Z2867⟩,(R Z4231 u79 79)⟩,⟨⟨Z1158,(R Z5520 u26 26),Z1158,Z1158⟩,⟨(R u45 Z2312 45),(R Z6540 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),(R Z7783 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4451 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4572 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5576,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2337 45),(R Z6584 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,(R Z7836 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z255,(R (R Z5123 u26 26) u78 78),Z255,Z255⟩,⟨(R u93 Z1492 93),Z5812,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2578 49),(R Z6809 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589⟩,⟨⟨(R u12 Z580 12),(R (R Z5252 u27 27) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1824,Z6088,Z1824,Z1824⟩,⟨Z2781,(R Z7249 u104 104),Z2781,Z2781⟩,Z3877⟩,⟨⟨Z1019,(R Z5419 u27 27),Z1019,Z1019⟩,⟨(R u109 Z2128 109),Z6390,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2947 60),(R (R Z7659 u64 64) u99 99),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u72 Z1241 72) 96),(R Z5619 u26 26),(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨(R Z2456 u64 64),(R Z6616 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3333⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5163 u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),Z5964,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2645 60),(R Z6852 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3654⟩,⟨⟨Z830,(R Z5301 u79 79),Z830,Z830⟩,⟨Z1858,Z6156,Z1858,Z1858⟩,⟨(R u103 Z2819 103),Z7381,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R Z4132 u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z5450 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2187 106),Z6434,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3038,(R Z7735 u99 99),Z3038,Z3038⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5063 u78 78) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,(R (R Z5667 u27 27) u112 112),Z1353,Z1353⟩,⟨(R u113 Z2513 113),Z6666,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩,⟨⟨(R u72 Z391 72),(R (R (R Z5203 u20 20) u79 79) u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6006,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u113 Z2708 113),(R Z7000 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩,⟨⟨Z922,(R Z5330 u20 20),Z922,Z922⟩,⟨Z1924,Z6216,Z1924,Z1924⟩,⟨Z2844,(R Z7541 u104 104),Z2844,Z2844⟩,(R Z4184 u78 78)⟩,⟨⟨Z1134,(R Z5499 u112 112),Z1134,Z1134⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R Z7758 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z5096 u78 78),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1410 u92 92),(R Z5704 u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2530 49),(R Z6723 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5225 u79 79),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u106 Z1749 106),Z6050,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2762,(R Z7136 u64 64),Z2762,Z2762⟩,Z3816⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5380 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6284,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2875,(R Z7605 u104 104),Z2875,Z2875⟩,(R Z4239 u79 79)⟩,⟨⟨Z1170,(R (R Z5527 u27 27) u112 112),Z1170,Z1170⟩,⟨(R u109 Z2316 109),Z6550,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7798 u104 104),Z3183,Z3183⟩,(R Z4465 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4600,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1229 96),Z5582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6592 u99 99),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3292⟩,⟨⟨Z267,(R (R Z5132 u27 27) u78 78),Z267,Z267⟩,⟨(R u93 Z1496 93),(R Z5855 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5257 u27 27) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨Z2785,(R Z7323 u99 99),Z2785,Z2785⟩,Z3881⟩,⟨⟨Z1031,Z5429,Z1031,Z1031⟩,⟨(R u106 Z2173 106),Z6410,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2982 106),(R Z7663 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4298 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4703 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1246 72),(R Z5624 u26 26),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6628 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R u72 Z332 72),(R Z5181 u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1568 29),Z5978,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2666,(R Z6857 u104 104),Z2666,Z2666⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5306 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6184,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7504 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z1091,Z5467,Z1091,Z1091⟩,⟨Z2198,Z6444,Z2198,Z2198⟩,⟨Z3044,(R (R Z7740 u64 64) u99 99),Z3044,Z3044⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5069 u78 78) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1357 u92 92),(R (R Z5675 u27 27) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩,⟨⟨Z406,(R Z5208 u79 79),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7008 u64 64) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩,⟨⟨Z926,(R (R (R Z5340 u20 20) u26 26) u27 27),Z926,Z926⟩,⟨Z1940,Z6242,Z1940,Z1940⟩,⟨Z2852,(R (R Z7545 u64 64) u104 104),Z2852,Z2852⟩,(R (R Z4192 u20 20) u79 79)⟩,⟨⟨Z1143,Z5508,Z1143,Z1143⟩,⟨(R u12 Z2260 12),Z6482,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7770 u99 99) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R (R Z4422 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5102 u26 26) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1473 29),Z5777,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2550 113),Z6757,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨(R u12 Z519 12),(R Z5231 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u106 Z1756 106),Z6062,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2769,(R Z7145 u104 104),Z2769,Z2769⟩,Z3829⟩,⟨⟨Z970,(R Z5386 u20 20),Z970,Z970⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6350,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2884,(R (R Z7611 u64 64) u104 104),Z2884,Z2884⟩,(R Z4251 u79 79)⟩,⟨⟨Z1187,Z5542,Z1187,Z1187⟩,⟨(R u109 Z2320 109),Z6560,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,(R (R Z7802 u64 64) u104 104),Z3208,Z3208⟩,(R Z4477 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4608,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u72 Z1233 72),(R (R Z5592 u26 26) u27 27),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u45 Z2385 45),(R (R Z6599 u64 64) u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u72 Z285 72),(R (R Z5137 u27 27) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1500,Z5862,Z1500,Z1500⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3635⟩,⟨⟨(R Z692 u16 16),(R Z5276 u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1832,Z6132,Z1832,Z1832⟩,⟨Z2802,(R Z7342 u64 64),Z2802,Z2802⟩,Z3885⟩,⟨⟨Z1038,(R Z5437 u26 26),Z1038,Z1038⟩,⟨(R u106 Z2177 106),(R Z6418 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2992 106),Z7673,(R u106 Z2992 106),(R u106 Z2992 106)⟩,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),(R Z5642 u26 26),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2505 49),(R Z6651 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u103 Z345 103),(R (R Z5186 u78 78) u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5990,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R Z2675 u124 124),Z6863,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1869 u99 99) u104 104),Z6196,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u103 Z2830 103),Z7524,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4156 u78 78)⟩,⟨⟨Z1111,(R Z5476 u112 112),Z1111,Z1111⟩,⟨Z2212,(R Z6458 u99 99),Z2212,Z2212⟩,⟨(R Z3048 u124 124),(R Z7744 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5082 u20 20) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1401,(R (R Z5693 u27 27) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2521 113),Z6692,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨(R u65 Z434 65),(R Z5213 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6024,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2742,Z7029,Z2742,Z2742⟩,Z3771⟩,⟨⟨Z931,(R (R Z5351 u20 20) u26 26),Z931,Z931⟩,⟨(R Z1971 u104 104),(R Z6258 u99 99),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2861 u64 64),(R Z7588 u99 99),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4208 u27 27) u79 79)⟩,⟨⟨Z1147,(R Z5515 u26 26),Z1147,Z1147⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6492 u64 64),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4436 u26 26)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5109 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1484 93),Z5785,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2554 113),(R Z6770 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5237 u26 26) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1789,(R Z6070 u104 104),Z1789,Z1789⟩,⟨Z2773,Z7165,Z2773,Z2773⟩,Z3860⟩,⟨⟨Z980,(R Z5406 u20 20),Z980,Z980⟩,⟨Z2047,(R Z6366 u99 99),Z2047,Z2047⟩,⟨(R Z2892 u104 104),(R Z7644 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩,(R Z4258 u20 20)⟩,⟨⟨Z1196,Z5553,Z1196,Z1196⟩,⟨(R u109 Z2324 109),(R Z6568 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),(R Z7808 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4496 u27 27) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z5572 u112 112),Z1201,Z1201⟩,⟨(R u45 Z2331 45),(R Z6578 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3243,Z7825,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5118 u26 26) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),(R Z5807 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2574,Z6777,Z2574,Z2574⟩,Z3547⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5245 u26 26) u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1821,Z6082,Z1821,Z1821⟩,⟨Z2778,Z7183,Z2778,Z2778⟩,Z3874⟩,⟨⟨Z988,(R Z5414 u20 20),Z988,Z988⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6382,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7653 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4277 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),(R (R Z5612 u26 26) u112 112),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6608 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3325⟩,⟨⟨Z314,(R Z5159 u78 78),Z314,Z314⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5954,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2616 113),(R Z6849 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩,⟨⟨(R Z746 u16 16),(R Z5284 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨(R u103 Z2816 103),(R (R Z7376 u64 64) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z5445 u27 27),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2184 106),Z6428,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3005 60),(R Z7684 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4320 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5059 u78 78) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),(R Z5649 u26 26),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩,⟨⟨(R u72 Z385 72),(R (R Z5194 u20 20) u79 79),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z6000 u104 104),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R Z2680 u124 124),(R Z6981 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3739⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5323 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 Z1906 109),Z6208,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,(R (R Z7538 u64 64) u99 99),Z2840,Z2840⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1128,Z5495,Z1128,Z1128⟩,⟨(R Z2239 u99 99),Z6468,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7749,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5089 u26 26) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1407 u92 92),(R (R Z5700 u27 27) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2526 49),(R Z6712 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨(R u12 Z470 12),(R Z5221 u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨Z2752,(R Z7110 u104 104),Z2752,Z2752⟩,Z3800⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5373 u20 20),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u103 Z2019 103),Z6274,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,(R Z7598 u99 99),Z2868,Z2868⟩,(R Z4232 u79 79)⟩,⟨⟨Z1164,(R Z5522 u27 27),Z1164,Z1164⟩,⟨(R u109 Z2313 109),Z6544,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R (R Z7786 u64 64) u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4452 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4576,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5577 u112 112),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u45 Z2338 45),(R Z6586 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,Z7844,Z3260,Z3260⟩⟩,⟨⟨Z256,(R (R Z5125 u26 26) u78 78),Z256,Z256⟩,⟨(R u93 Z1493 93),Z5813,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2579 49),Z6819,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R (R Z5253 u27 27) u79 79) u112 112),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1825,Z6090,Z1825,Z1825⟩,⟨Z2782,Z7285,Z2782,Z2782⟩,Z3878⟩,⟨⟨Z1022,Z5422,Z1022,Z1022⟩,⟨(R u106 Z2165 106),(R Z6398 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z2957 60),(R Z7660 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z4293 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4694 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1243 72),(R (R Z5620 u26 26) u112 112),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2457 u16 16),(R Z6620 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3335⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5164 u78 78),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1535 93),Z5968,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2651 u20 20),(R Z6853 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5302 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,(R Z6168 u64 64),Z1859,Z1859⟩,⟨Z2820,(R Z7382 u64 64),Z2820,Z2820⟩,(R Z4136 u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z5452 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2188 106),Z6436,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3041,(R Z7736 u99 99),Z3041,Z3041⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5064 u78 78) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1354 u92 92),(R Z5668 u27 27),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2514 113),Z6668,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3452⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5204 u20 20) u79 79),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z6008,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R u113 Z2713 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩,⟨⟨Z923,(R (R Z5335 u20 20) u112 112),Z923,Z923⟩,⟨Z1934,Z6218,Z1934,Z1934⟩,⟨Z2846,(R Z7542 u104 104),Z2846,Z2846⟩,(R Z4187 u78 78)⟩,⟨⟨Z1139,(R Z5501 u112 112),Z1139,Z1139⟩,⟨(R u60 Z2248 60),Z6476,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7761,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩,Z4408⟩⟩,⟨⟨⟨Z141,(R (R Z5097 u78 78) u112 112),Z141,Z141⟩,⟨(R Z1411 u92 92),(R Z5707 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2531 49),(R Z6739 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨Z512,(R Z5226 u79 79),Z512,Z512⟩,⟨Z1751,Z6052,Z1751,Z1751⟩,⟨Z2763,(R Z7138 u99 99),Z2763,Z2763⟩,Z3818⟩,⟨⟨(R Z962 u27 27),(R Z5381 u20 20),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6288,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2877,(R Z7606 u104 104),Z2877,Z2877⟩,(R Z4240 u79 79)⟩,⟨⟨Z1172,(R Z5528 u27 27),Z1172,Z1172⟩,⟨(R u109 Z2317 109),Z6552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7799 u104 104),Z3195,Z3195⟩,(R Z4466 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4602 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z1230 72),Z5583,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2363 109),(R Z6594 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5133 u27 27) u78 78) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),(R Z5856 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2589 49),(R Z6839 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5268 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨Z2786,(R Z7334 u99 99),Z2786,Z2786⟩,Z3882⟩,⟨⟨Z1034,Z5430,Z1034,Z1034⟩,⟨(R u106 Z2174 106),Z6412,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2989 106),(R (R Z7666 u64 64) u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩,(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4704 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u72 Z1247 72) 96),(R (R Z5638 u26 26) u112 112),(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6632,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5182 u78 78),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1569 29),Z5980,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2667,(R Z6858 u104 104),Z2667,Z2667⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5308 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6186,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7511 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z4144 u27 27) u78 78)⟩,⟨⟨Z1095,Z5469,Z1095,Z1095⟩,⟨Z2199,(R Z6448 u64 64),Z2199,Z2199⟩,⟨Z3045,(R Z7741 u104 104),Z3045,Z3045⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5071 u78 78) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,(R Z5676 u27 27),Z1358,Z1358⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩,⟨⟨(R u1 Z408 1),(R (R Z5209 u26 26) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,(R Z7009 u104 104),Z2731,Z2731⟩,Z3763⟩,⟨⟨Z927,(R (R Z5342 u20 20) u26 26),Z927,Z927⟩,⟨Z1943,Z6244,Z1943,Z1943⟩,⟨Z2853,Z7559,Z2853,Z2853⟩,(R Z4196 u79 79)⟩,⟨⟨Z1144,(R (R Z5509 u26 26) u27 27),Z1144,Z1144⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6486,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7771 u99 99) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4430 u26 26)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5103 u27 27) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1476 29),Z5778,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2551 113),Z6759,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨Z554,(R Z5233 u79 79),Z554,Z554⟩,⟨Z1761,Z6064,Z1761,Z1761⟩,⟨Z2770,(R Z7146 u104 104),Z2770,Z2770⟩,Z3830⟩,⟨⟨Z971,(R Z5388 u20 20),Z971,Z971⟩,⟨Z2041,Z6354,Z2041,Z2041⟩,⟨(R Z2889 u104 104),Z7625,(R Z2889 u104 104),(R Z2889 u104 104)⟩,(R Z4252 u79 79)⟩,⟨⟨Z1190,(R Z5546 u112 112),Z1190,Z1190⟩,⟨(R u109 Z2321 109),Z6564,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R Z7803 u104 104),Z3209,Z3209⟩,(R Z4492 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4616,Z35,Z35⟩,⟨Z1234,(R (R (R Z5593 u26 26) u27 27) u112 112),Z1234,Z1234⟩,⟨(R u45 Z2386 45),(R (R Z6600 u64 64) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u72 Z286 72),(R Z5148 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1508 29),(R Z5864 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2603 113),Z6843,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩,⟨⟨(R Z693 u16 16),(R Z5279 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1833,(R Z6134 u99 99),Z1833,Z1833⟩,⟨Z2805,(R Z7353 u99 99),Z2805,Z2805⟩,Z3886⟩,⟨⟨(R Z1039 u92 92),(R (R Z5438 u26 26) u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u106 Z2178 106),(R Z6420 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2994 u124 124),Z7674,(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4312 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4720,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),(R (R Z5643 u26 26) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2506 113),(R Z6652 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨(R u72 Z380 72),(R Z5188 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1590 93),Z5992,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2676 u124 124),(R Z6873 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3718⟩,⟨⟨Z883,(R (R Z5314 u20 20) u26 26),Z883,Z883⟩,⟨(R Z1870 u104 104),(R Z6198 u99 99),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2831,Z7525,Z2831,Z2831⟩,(R Z4165 u78 78)⟩,⟨⟨Z1114,Z5477,Z1114,Z1114⟩,⟨Z2225,(R Z6460 u99 99),Z2225,Z2225⟩,⟨(R Z3049 u124 124),(R Z7745 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1402,(R Z5694 u27 27),Z1402,Z1402⟩,⟨Z2522,Z6694,Z2522,Z2522⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R Z5216 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2748,(R Z7030 u64 64),Z2748,Z2748⟩,Z3773⟩,⟨⟨Z932,(R (R Z5353 u20 20) u27 27),Z932,Z932⟩,⟨(R Z1972 u104 104),(R Z6260 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2864 u64 64),(R Z7589 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4216 u79 79)⟩,⟨⟨Z1148,(R (R Z5516 u26 26) u112 112),Z1148,Z1148⟩,⟨(R u45 Z2297 45),(R Z6534 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7776 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4445 u26 26)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5110 u78 78) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),Z5788,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),(R Z6771 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5238 u26 26) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1791 u39 39),(R Z6072 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2774,(R Z7169 u64 64),Z2774,Z2774⟩,Z3861⟩,⟨⟨Z983,(R Z5407 u20 20),Z983,Z983⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6368 u99 99),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2893,Z7645,Z2893,Z2893⟩,(R Z4260 u20 20)⟩,⟨⟨Z1197,(R Z5554 u112 112),Z1197,Z1197⟩,⟨(R u109 Z2325 109),(R (R Z6570 u99 99) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7809 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4506 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28401 ok28401)
