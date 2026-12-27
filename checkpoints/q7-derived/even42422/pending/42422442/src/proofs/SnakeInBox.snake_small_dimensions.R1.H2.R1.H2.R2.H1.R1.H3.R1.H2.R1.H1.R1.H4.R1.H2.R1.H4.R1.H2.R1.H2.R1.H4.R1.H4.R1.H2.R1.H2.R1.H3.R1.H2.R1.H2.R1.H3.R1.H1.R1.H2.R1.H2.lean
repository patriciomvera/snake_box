import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23695 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008905279020367907) (lf 155653) (lf 155653)) (node (lf 135252212596902) (lf 8265006131814288850990) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990885) (lf 1044926383417786406) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 1153055660595642472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 9371909858729212428340) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803303) (lf 140754334613612) (lf 136905372803303) (lf 136905372803303)) (lf 3195157)) (node (node (lf 6641602578041397330052) (lf 109962437656616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 91268860657676) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3244363)) (node (node (lf 129753983303844) (lf 7896026213243641315372) (lf 129753983303844) (lf 129753983303844)) (node (lf 1761481) (lf 9372081032898448162936) (lf 1761481) (lf 1761481)) (node (lf 9298276040563618382004) (lf 17181229094) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 783718705078321192))) (node (node (node (lf 1089541) (lf 1008913531129298998) (lf 1089541) (lf 1089541)) (node (lf 499763) (lf 117659421818926) (lf 499763) (lf 499763)) (node (lf 7047258181) (lf 15570526312) (lf 7047258181) (lf 7047258181)) (lf 9445881521099733975230)) (node (node (lf 1543675923) (lf 1117015863829921888) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 7896125297933001785398) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052579047833768) (lf 108856348950536) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522847)) (node (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707800064226900869260) (lf 8855401037858544992332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363565) (lf 1153035863212032012) (lf 141303419363565) (lf 141303419363565)) (lf 3408225)) (node (node (lf 1071961176664260750) (lf 7896107278036934131756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810635) (lf 138005219033096) (lf 1810635) (lf 1810635)) (node (lf 140204444672231) (lf 114362497499206) (lf 140204444672231) (lf 140204444672231)) (lf 819749693805658147))) (node (node (node (lf 1543626759) (lf 963880284506996808) (lf 1543626759) (lf 1543626759)) (node (lf 2056347) (lf 9298167915131978907694) (lf 2056347) (lf 2056347)) (node (lf 9003074085041038983332) (lf 138004682096696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224686305)) (node (node (lf 1269907) (lf 7822194198753371848744) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 8855446061760190873654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 107756703383560) (lf 139104396091627) (lf 139104396091627)) (lf 3359023)) (node (node (lf 31338833158153) (lf 9150593959243499175976) (lf 31338833158153) (lf 31338833158153)) (node (lf 123159329734856) (lf 131955757547606) (lf 123159329734856) (lf 123159329734856)) (node (lf 7718199347) (lf 936826793187803150) (lf 7718199347) (lf 7718199347)) (lf 3244399)) (node (node (lf 64324987412501) (lf 138550008840236) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353237) (lf 137999715434516) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957162926262) (lf 1044942872669356088) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1080971124496269356))) (node (node (node (lf 1155085) (lf 1117004870861127756) (lf 1155085) (lf 1155085)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 16040911047) (lf 1130531063107223622) (lf 16040911047) (lf 16040911047)) (lf 3326211)) (node (node (lf 417827) (lf 8264952085320225423400) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167116) (lf 140750776483848) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522875)) (node (node (lf 11745468587) (lf 9371729710346070769708) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1044949469739221014) (lf 139104933028083) (lf 139104933028083)) (lf 3391869)) (node (node (lf 31339772796951) (lf 9372080991117006307372) (lf 31339772796951) (lf 31339772796951)) (node (lf 23623114846) (lf 138004682096662) (lf 23623114846) (lf 23623114846)) (node (lf 141303956283625) (lf 9076843027138708570180) (lf 141303956283625) (lf 141303956283625)) (lf 954858789453594670)))) (node (node (node (node (lf 1204357) (lf 1116991674574110772) (lf 1204357) (lf 1204357)) (node (lf 31339772813353) (lf 7527172397661583638574) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (lf 1139548161054703836)) (node (node (lf 95667109314694) (lf 1008922875703066708) (lf 95667109314694) (lf 95667109314694)) (node (lf 17248559295) (lf 9371954894725486215220) (lf 17248559295) (lf 17248559295)) (node (lf 136904835915945) (lf 140754334679156) (lf 136904835915945) (lf 136904835915945)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 8855337967672552390696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 8855446071655795523656) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 114358605185036) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457357)) (node (node (lf 1433647) (lf 9297978762848117375020) (lf 1433647) (lf 1433647)) (node (lf 1843413) (lf 137999849668616) (lf 1843413) (lf 1843413)) (node (lf 2023543) (lf 13153894456) (lf 2023543) (lf 2023543)) (lf 918841537642201128))) (node (node (node (lf 4630585349) (lf 1116999922186387510) (lf 4630585349) (lf 4630585349)) (node (lf 1007679) (lf 138550143057966) (lf 1007679) (lf 1007679)) (node (lf 7852564549) (lf 15973179502) (lf 7852564549) (lf 7852564549)) (lf 141304359002353)) (node (node (lf 115460667555987) (lf 1144037463741677664) (lf 115460667555987) (lf 115460667555987)) (node (lf 97926681115943859833552900) (lf 9371864823832450269238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 90163711868936) (lf 16040960235) (lf 16040960235)) (lf 3309861)) (node (node (lf 127005338427527) (lf 139649252048936) (lf 127005338427527) (lf 127005338427527)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363537) (lf 9529638926) (lf 141303419363537) (lf 141303419363537)) (lf 3514795)) (node (node (lf 3691421747) (lf 9371846803936382615596) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 10403020812) (lf 1827019) (lf 1827019)) (node (lf 136905775308983) (lf 129756331606096) (lf 136905775308983) (lf 136905775308983)) (lf 878307491996762156))) (node (node (node (lf 11208351879) (lf 1135017065582231619) (lf 11208351879) (lf 11208351879)) (node (lf 532541) (lf 9298276001523035996206) (lf 532541) (lf 532541)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535)) (lf 141303419248833)) (node (node (lf 156134677839884) (lf 9371720700947792756776) (lf 156134677839884) (lf 156134677839884)) (node (lf 1035937878814244998) (lf 9150666024534118629430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639725) (lf 17180327944) (lf 139104127639725) (lf 139104127639725)) (lf 3195187)) (node (node (lf 128104447402149) (lf 9298239969427482083368) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 131956428636256) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1153035863346249742) (lf 16577880243) (lf 16577880243)) (lf 3457393)) (node (node (lf 64324987297813) (lf 8265105209906579554348) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338135) (lf 138001863180308) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393785) (lf 140751447654456) (lf 66528440393785) (lf 66528440393785)) (lf 1135001675037114412))) (node (node (node (lf 368653) (lf 14228676692) (lf 368653) (lf 368653)) (node (lf 516143) (lf 7896125296833490157620) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 140754334302278) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 1466531) (lf 7379517376979811090472) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077006856) (lf 9298167925027583557696) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1957999) (lf 140751447654408) (lf 1957999) (lf 1957999)) (lf 3506497)) (node (node (lf 15772016811) (lf 98967589650476) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672278) (lf 8855446079352376918102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706483601589) (lf 11006312484) (lf 134706483601589) (lf 134706483601589)) (lf 3506557)) (node (node (lf 30239992635415) (lf 9150395804158429397038) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321425) (lf 1130494776941264932) (lf 15101321425) (lf 15101321425)) (node (lf 1153058410315284712) (lf 9002947965552190685254) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204359) (lf 900827140072210486) (lf 1204359) (lf 1204359)) (node (lf 66524279136297) (lf 9298059828740921819182) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925315) (lf 1007672) (lf 1925315) (lf 1925315)) (lf 14093884496544902398014)) (node (node (lf 95667109314694) (lf 1117009268907638868) (lf 95667109314694) (lf 95667109314694)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 136905372803273) (lf 882782497342062600) (lf 136905372803273) (lf 136905372803273)) (lf 3473693)) (node (node (lf 56628540203047) (lf 7822338313941447966760) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 117661435084876) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 135249326424076) (lf 62129856946257) (lf 62129856946257)) (lf 3424599)) (node (node (lf 11142328842320922066958) (lf 7822284272944942678060) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1843401) (lf 16844783624) (lf 1843401) (lf 1843401)) (node (lf 66528440148023) (lf 15838576696) (lf 66528440148023) (lf 66528440148023)) (lf 1008913530189774888))) (node (node (node (lf 11074117765) (lf 918841539252813888) (lf 11074117765) (lf 11074117765)) (node (lf 1564843) (lf 9298113871936450363438) (lf 1564843) (lf 1564843)) (node (lf 15638241477) (lf 16510050422) (lf 15638241477) (lf 15638241477)) (lf 141304358969569)) (node (node (lf 5704687637) (lf 1135039060579942512) (lf 5704687637) (lf 5704687637)) (node (lf 8412670172896167502018) (lf 136351656640566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 140748628738056) (lf 1941613) (lf 1941613)) (lf 3260711)) (node (node (lf 8486322021408760414342) (lf 9298113868637915480104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965261) (lf 9298239989218691383372) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314385) (lf 107761669537806) (lf 141303419314385) (lf 141303419314385)) (lf 3309923)) (node (node (lf 16308936883) (lf 9150503889449974857772) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 936833944040112140) (lf 2056403) (lf 2056403)) (node (lf 140204310323415) (lf 135255500439656) (lf 140204310323415) (lf 140204310323415)) (lf 11543273516))) (node (node (node (lf 9740205152082650513412) (lf 13691805772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663)) (lf 3162371)) (node (node (lf 157236471513102) (lf 8264925063722461151272) (lf 157236471513102) (lf 157236471513102)) (node (lf 44535120453701) (lf 9372080996614564446262) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 1062957271447273480) (lf 132507057823917) (lf 132507057823917)) (lf 3178809)) (node (node (lf 127554691580068) (lf 9372080988917983051816) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430134419) (lf 136355548954736) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 11140382742) (lf 68727597867123) (lf 68727597867123)) (lf 3252619)) (node (node (lf 134702322573477) (lf 8855446056262632734764) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 17181925396) (lf 778327) (lf 778327)) (node (lf 13872496543863466164280) (lf 7674737355146901635140) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1144021519279570988))) (node (node (node (lf 112711552835723) (lf 15033172035) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953575599) (lf 131953475846196) (lf 12953575599) (lf 12953575599)) (node (lf 62129453998121) (lf 140751448268880) (lf 62129453998121) (lf 62129453998121)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 7896026211044618059816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 7822338331533634011208) (lf 15638012101) (lf 15638012101)) (node (lf 13503521126143666995246) (lf 140753863868424) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3195205)) (node (node (lf 11068316684945203691532) (lf 9150395803058917769260) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1108007568553951430) (lf 9372026971011221946454) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205941) (lf 17181212708) (lf 136905641205941) (lf 136905641205941)) (lf 3408255)) (node (node (lf 93696104730989123407855654) (lf 7896026214343152943150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248821457) (lf 1130537657895387172) (lf 17248821457) (lf 17248821457)) (node (lf 2089211) (lf 9076843028238220197958) (lf 2089211) (lf 2089211)) (lf 1135002774548742190)))) (node (node (node (node (lf 1335435) (lf 954870335600754742) (lf 1335435) (lf 1335435)) (node (lf 66524816023593) (lf 8265060175009817395246) (lf 66524816023593) (lf 66524816023593)) (node (lf 8929278100447367282850) (lf 13288824902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304358887647)) (node (node (lf 5435924489) (lf 1008923977362178134) (lf 5435924489) (lf 5435924489)) (node (lf 1663171) (lf 9371810780636921724982) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 140747017928712) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408159)) (node (node (lf 100617059377319) (lf 9298077839840896450600) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323533) (lf 7896161338824648720460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171728) (lf 1107962482066391052) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3473755)) (node (node (lf 131403384938639) (lf 9298023798844391161900) (lf 131403384938639) (lf 131403384938639)) (node (lf 1007711) (lf 127553751547912) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 2097208) (lf 69826975031351) (lf 69826975031351)) (lf 1144006675268616232))) (node (node (node (lf 1105927) (lf 1135014321366990912) (lf 1105927) (lf 1105927)) (node (lf 1466523) (lf 9150548926545760272430) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 138001863180344) (lf 15906676901) (lf 15906676901)) (lf 141304358772929)) (node (node (lf 3691175943) (lf 1144052856904466556) (lf 3691175943) (lf 3691175943)) (node (lf 8412670172895966150788) (lf 9298113876334496874550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727060930605) (lf 13959299080) (lf 68727060930605) (lf 68727060930605)) (lf 3375405)) (node (node (lf 57727112241189) (lf 9150548923247225389096) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096337) (lf 117661971955796) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837136) (lf 130851414065166) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3309929)) (node (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363734) (lf 134156391448686) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 963864884028997667))) (node (node (node (lf 13624254603) (lf 1008918477656555596) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375)) (lf 3227907)) (node (node (lf 1335331) (lf 7084360464600666636328) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 123158187999296) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 936857579513495560) (lf 139104127590605) (lf 139104127590605)) (lf 3359035)) (node (node (lf 3154485291) (lf 7822203208151649861676) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 139654620758136) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 15570108438) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)) (node (node (lf 134152566751396) (lf 9150666019036560490540) (lf 134152566751396) (lf 134152566751396)) (node (lf 139653010940118) (lf 16844783638) (lf 139653010940118) (lf 139653010940118)) (node (lf 16712130805) (lf 8560226106682844512324) (lf 16712130805) (lf 16712130805)) (lf 900815587818102830))) (node (node (node (lf 918828891447050372) (lf 16643981379) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325167) (lf 8265096207105371308084) (lf 17114325167) (lf 17114325167)) (node (lf 108807456308923179341512744) (lf 1130537662458789992) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375377)) (node (node (lf 99517145063557) (lf 9297978760649094119464) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175328511995280900106) (lf 117661166649416) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192058031) (lf 738667307118788620) (lf 132507192058031) (lf 132507192058031)) (lf 3211591)) (node (node (lf 11068532865973856010252) (lf 7379517379178834346028) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761493) (lf 9298276029010826690656) (lf 1761493) (lf 1761493)) (node (lf 139104664330421) (lf 114360350015526) (lf 139104664330421) (lf 139104664330421)) (lf 3539327)) (node (node (lf 135802505322663) (lf 9297978763947629002798) (lf 135802505322663) (lf 135802505322663)) (node (lf 843877) (lf 137999849816102) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 9076843033735778336848) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 918833290969448500))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905283517022260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135252682399910) (lf 9150449847353957941294) (lf 135252682399910) (lf 135252682399910)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 1153056760107286632) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122891) (lf 17046683715) (lf 122891) (lf 122891)) (node (lf 175926223028284) (lf 8855446060660679245876) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789404873) (lf 1130537662861443182) (lf 132506789404873) (lf 132506789404873)) (lf 3277077)) (node (node (lf 8412526040113757855906) (lf 7822320299542938452008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551710789) (lf 139651399532616) (lf 59928551710789) (lf 59928551710789)) (node (lf 9372026984762366017710) (lf 7674593209172499939340) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293515)) (node (node (lf 129753983303820) (lf 8264961094718503436332) (lf 129753983303820) (lf 129753983303820)) (node (lf 2040023) (lf 16844488712) (lf 2040023) (lf 2040023)) (node (lf 9150688575524852891828) (lf 140748628885542) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 810740302842593320))) (node (node (node (lf 872488965) (lf 1080963977066709046) (lf 872488965) (lf 872488965)) (node (lf 499755) (lf 123156980039726) (lf 499755) (lf 499755)) (node (lf 7047258149) (lf 16846225512) (lf 7047258149) (lf 7047258149)) (lf 9445881521099197104318)) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 46734412128261) (lf 8265060179407863906358) (lf 46734412128261) (lf 46734412128261)) (node (lf 9150666052578913616040) (lf 114354578178056) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178789)) (node (node (lf 127004935774343) (lf 131952670539816) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854107422429315212) (lf 9150548943038434689100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 9076842996352382992396) (lf 132507192107217) (lf 132507192107217)) (lf 3440993)) (node (node (lf 1071961176664227982) (lf 8265042159511796252716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056413) (lf 17180876808) (lf 2056413) (lf 2056413)) (node (lf 140204444672215) (lf 127556637229126) (lf 140204444672215) (lf 140204444672215)) (lf 819749701120606252))) (node (node (node (lf 2617434119) (lf 1080973869248479267) (lf 2617434119) (lf 2617434119)) (node (lf 1126004372394033306) (lf 9371954891426951331886) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1892455) (lf 138005084799032) (lf 1892455) (lf 1892455)) (lf 141304224686273)) (node (node (lf 1269899) (lf 8264916056523206393896) (lf 1269899) (lf 1269899)) (node (lf 12027736550504384708614) (lf 9150593966940080570422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873101) (lf 108856349229064) (lf 132507057873101) (lf 132507057873101)) (lf 3408175)) (node (node (lf 57728185999397) (lf 9298167911833444024360) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429430988) (lf 136353804124246) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577896691) (lf 1107963581578018830) (lf 16577896691) (lf 16577896691)) (lf 3285391)) (node (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353229) (lf 1269780) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 140750642249784) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1116987273641295907))) (node (node (node (lf 106507) (lf 1135019269370642508) (lf 106507) (lf 106507)) (node (lf 4228309039) (lf 8265042163909842763828) (lf 4228309039) (lf 4228309039)) (node (lf 16040911015) (lf 1130537660177088582) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1351843) (lf 8855247895680004816936) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167084) (lf 1044949469739221000) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935)) (node (node (lf 11611234443) (lf 6715425585324827770924) (lf 11611234443) (lf 11611234443)) (node (lf 65426781003799) (lf 9298167936022699835476) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320629) (lf 140751447654422) (lf 136905641320629) (lf 136905641320629)) (lf 3416479)) (node (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556818512) (lf 138005084798998) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249018101) (lf 1153049061109858372) (lf 17249018101) (lf 17249018101)) (lf 954870335063883822)))) (node (node (node (node (lf 1335429) (lf 1116991671687995444) (lf 1335429) (lf 1335429)) (node (lf 66524279136309) (lf 109962840309806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547)) (lf 2089087)) (node (node (lf 9597698182) (lf 1008922877850550356) (lf 9597698182) (lf 9597698182)) (node (lf 17181450430) (lf 9298276004821570879540) (lf 17181450430) (lf 17181450430)) (node (lf 132506789388457) (lf 140754334695542) (lf 132506789388457) (lf 132506789388457)) (lf 3375389)) (node (node (lf 1368103) (lf 9150485872852442087464) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 9150593976835685220424) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 127552744914956) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375445)) (node (node (lf 61026049777679) (lf 9371765739143089799212) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711852233) (lf 1269768) (lf 16711852233) (lf 16711852233)) (node (lf 69827109511283) (lf 13288128568) (lf 69827109511283) (lf 69827109511283)) (lf 11275624488))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 417835) (lf 139649654702126) (lf 417835) (lf 417835)) (node (lf 6778560549) (lf 16846274670) (lf 6778560549) (lf 6778560549)) (lf 141304359002337)) (node (node (lf 3556941843) (lf 1117024657037197347) (lf 3556941843) (lf 3556941843)) (node (lf 117111747322053) (lf 117659958689846) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 140748494503944) (lf 15906726059) (lf 15906726059)) (lf 3326245)) (node (node (lf 6715398561535624495238) (lf 7896161319033439420456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448841) (lf 9298167931624653324364) (lf 5436448841) (lf 5436448841)) (node (lf 141303419347177) (lf 90169483231246) (lf 141303419347177) (lf 141303419347177)) (lf 3539297)) (node (node (lf 92487031301390908245950482) (lf 112161729380396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056415) (lf 16845471756) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 134154378182736) (lf 140204310421719) (lf 140204310421719)) (lf 900814494413422636))) (node (node (node (lf 13355835527) (lf 1144024264971190339) (lf 13355835527) (lf 13355835527)) (node (lf 8389140541) (lf 9372062977818008420398) (lf 8389140541) (lf 8389140541)) (node (lf 7986864231) (lf 936856485035114564) (lf 7986864231) (lf 7986864231)) (lf 9482770506747171700960)) (node (node (lf 157234323701774) (lf 6641611585233067819048) (lf 157234323701774) (lf 157234323701774)) (node (lf 8486466154191170060422) (lf 9298239977124063477814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 891820483057057800) (lf 130307900154029) (lf 130307900154029)) (lf 3277107)) (node (node (lf 11342758052) (lf 9372026945722454507560) (lf 11342758052) (lf 11342758052)) (node (lf 14430150867) (lf 136354475212896) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 1153049057485979662) (lf 16309182643) (lf 16309182643)) (lf 3482023)) (node (node (lf 93091568025198314593337380) (lf 8855401020266358947884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523620447) (lf 138004279394324) (lf 8523620447) (lf 8523620447)) (node (lf 66528440295481) (lf 140753058463800) (lf 66528440295481) (lf 66528440295481)) (lf 1135014320024813612))) (node (node (node (lf 630797) (lf 14362632278) (lf 630797) (lf 630797)) (node (lf 8523341871) (lf 8265060178308352278580) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1130531063778312272) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 1351717) (lf 7527091329569755938856) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 9298276011418640646208) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 1099005860212703240) (lf 69826572574827) (lf 69826572574827)) (lf 3522881)) (node (node (lf 1417261) (lf 7896017206044386557996) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 9150593984532266614870) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 114360215797796) (lf 139104933028069) (lf 139104933028069)) (lf 3539325)) (node (node (lf 65424633258007) (lf 9371756733043346669614) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305041) (lf 11007123492) (lf 15101305041) (lf 15101305041)) (node (lf 1024123) (lf 9076734941847163109446) (lf 1024123) (lf 1024123)) (lf 1008913530592428078)))) (node (node (node (node (lf 1335431) (lf 918834390481076278) (lf 1335431) (lf 1335431)) (node (lf 35737953542185) (lf 9371846805035894243374) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925283) (lf 2056248) (lf 1925283) (lf 1925283)) (lf 14093884496544365527102)) (node (node (lf 1006739465) (lf 1135023665269669972) (lf 1006739465) (lf 1006739465)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 936825693675814920) (lf 136905372803241) (lf 136905372803241)) (lf 3490077)) (node (node (lf 88858040197222780681601030) (lf 8265060171711282511912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871693) (lf 123158993305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 17181016076) (lf 62129856913489) (lf 62129856913489)) (lf 3490135)) (node (node (lf 11142328850567594852366) (lf 7896071249239915102252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040033) (lf 138001863180296) (lf 2040033) (lf 2040033)) (node (lf 69826975260759) (lf 15972810808) (lf 69826975260759) (lf 69826975260759)) (lf 1080956280485314600))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (node (lf 1564827) (lf 9371900848231422787630) (lf 1564827) (lf 1564827)) (node (lf 15638241445) (lf 16846340214) (lf 15638241445) (lf 15638241445)) (lf 141304358969537)) (node (node (lf 10182981059645083369476) (lf 1135043456478969976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7822338331541218279556) (lf 138550679928886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930667) (lf 458760) (lf 68727060930667) (lf 68727060930667)) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 9371900844932887904296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 9372026965513663807564) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014928) (lf 114358739402766) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3178857)) (node (node (lf 12282388627) (lf 9298077842039919706156) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 1130517865075179532) (lf 1728667) (lf 1728667)) (node (lf 140204310323383) (lf 17181769832) (lf 140204310323383) (lf 140204310323383)) (lf 13087637548))) (node (node (node (lf 1006739467) (lf 954875282128011340) (lf 1006739467) (lf 1006739467)) (node (lf 499757) (lf 9297978767246163886132) (lf 499757) (lf 499757)) (node (lf 7986798631) (lf 1130534361507938372) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 1288081174635397134) (lf 9150368779262130241576) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091597) (lf 1098986069003108360) (lf 139104396091597) (lf 139104396091597)) (lf 3211577)) (node (node (lf 15570641062) (lf 6715398563727063498796) (lf 15570641062) (lf 15570641062)) (node (lf 8929188018558074372242) (lf 138554572243056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 891803990382395414) (lf 68727329415221) (lf 68727329415221)) (lf 3342711)) (node (node (lf 12148162724) (lf 9150593961442522431532) (lf 12148162724) (lf 12148162724)) (node (lf 1040479) (lf 137999849668630) (lf 1040479) (lf 1040479)) (node (lf 1693419988264484920) (lf 8560181070686570725444) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 810743601377476654))) (node (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114341567) (lf 136351522422836) (lf 17114341567) (lf 17114341567)) (node (lf 66527500509225) (lf 140754334384208) (lf 66527500509225) (lf 66527500509225)) (lf 3211529)) (node (node (lf 99517413531813) (lf 8264961092519480180776) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 8855355999663247949896) (lf 15638077641) (lf 15638077641)) (node (lf 140203907735787) (lf 140753998102536) (lf 140203907735787) (lf 140203907735787)) (lf 3293509)) (node (node (lf 11068532865973856059428) (lf 9297969755648862617644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101255893) (lf 9150666047623862812768) (lf 15101255893) (lf 15101255893)) (node (lf 136905641074869) (lf 140748494667812) (lf 136905641074869) (lf 136905641074869)) (lf 3441023)) (node (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843409) (lf 11141341222) (lf 1843409) (lf 1843409)) (node (lf 2056435) (lf 1153049061244076102) (lf 2056435) (lf 2056435)) (lf 1144009973803499566)))) (node (node (node (node (lf 1597579) (lf 963870386754863158) (lf 1597579) (lf 1597579)) (node (lf 11511056563710617616424) (lf 9150503890549486485550) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1876069) (lf 16845946950) (lf 1876069) (lf 1876069)) (lf 141304358887615)) (node (node (lf 149534520999944) (lf 1117010366271782998) (lf 149534520999944) (lf 149534520999944)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 91262015422472) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440927)) (node (node (lf 96218610196615) (lf 9371864816135868874792) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 140746884055052) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539291)) (node (node (lf 855780147877691534) (lf 9371810775139363586092) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1558312547588390986) (lf 138004279394312) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 113038991888536552793096246) (lf 108864805060676) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 783720904101576748))) (node (node (node (lf 1543577607) (lf 13422362691) (lf 1543577607) (lf 1543577607)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 138001997414456) (lf 16443547845) (lf 16443547845)) (lf 141304224751857)) (node (node (lf 5838659591) (lf 6641602578033813061672) (lf 5838659591) (lf 5838659591)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 15570108424) (lf 62129722466349) (lf 62129722466349)) (lf 3391789)) (node (node (lf 31338833174537) (lf 9298122875837170237480) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178579145) (lf 123159530176596) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731804368) (lf 134149948997646) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3178861)) (node (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 140754333827084) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363702) (lf 135255903092846) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1008900885470511148))) (node (node (node (lf 11476787339) (lf 1008918479804039244) (lf 11476787339) (lf 11476787339)) (node (lf 4362592311) (lf 9150449850652492824628) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 140750642962500) (lf 15638257863) (lf 15638257863)) (lf 3260675)) (node (node (lf 303139) (lf 7379508369780556333096) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 138551351017536) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 1044943972181000200) (lf 139104127590573) (lf 139104127590573)) (lf 3391803)) (node (node (lf 3154468875) (lf 7895990184446622285868) (lf 3154468875) (lf 3154468875)) (node (lf 1531287650685304900) (lf 139654889193596) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727329300533) (lf 16509747222) (lf 68727329300533) (lf 68727329300533)) (lf 3187075)) (node (node (lf 16376045732) (lf 9372026947921477763116) (lf 16376045732) (lf 16376045732)) (node (lf 1843297) (lf 138001863180310) (lf 1843297) (lf 1843297)) (node (lf 141303956300009) (lf 9002947964452679057476) (lf 141303956300009) (lf 141303956300009)) (lf 918829992434565166))) (node (node (node (lf 112161729912970) (lf 16644595832) (lf 112161729912970) (lf 112161729912970)) (node (lf 1581121) (lf 8265105214304626065460) (lf 1581121) (lf 1581121)) (node (lf 108807751456828358694338600) (lf 1130538761970434152) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408145)) (node (node (lf 125906229469349) (lf 9371765736944066543656) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735727) (lf 9395404812) (lf 140203907735727) (lf 140203907735727)) (lf 3293511)) (node (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950551) (lf 9372063005305799114848) (lf 16711950551) (lf 16711950551)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493)) (lf 94568939282476)) (node (node (lf 104465887019174) (lf 9371765740242601426990) (lf 104465887019174) (lf 104465887019174)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065756220) (lf 1153049061915164752) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 1008913530995081268) (lf 1106053) (lf 1106053)) (node (lf 1107989974220161190) (lf 9298023799943902789678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975708) (lf 1153056760912593012) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122887) (lf 17047249022) (lf 122887) (lf 122887)) (node (lf 175926223028280) (lf 9150593965840568942644) (lf 175926223028280) (lf 175926223028280)) (node (lf 132506789404841) (lf 1130538762373087342) (lf 132506789404841) (lf 132506789404841)) (lf 3162391)) (node (node (lf 8412490009117514285188) (lf 7896107275837910876200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162629) (lf 8265105225299742343240) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 9395699724) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3342667)) (node (node (lf 1062944631225090188) (lf 8855256905078282829868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101239497) (lf 16844505096) (lf 15101239497) (lf 15101239497)) (node (lf 9298262528114529304756) (lf 1153035864956862502) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 819747502097350696))) (node (node (node (lf 1409359877) (lf 1116992774085738550) (lf 1409359877) (lf 1409359877)) (node (lf 1007677) (lf 131953073193006) (lf 1007677) (lf 1007677)) (node (lf 7852630117) (lf 15838961772) (lf 7852630117) (lf 7852630117)) (lf 9408965512754617893054)) (node (node (lf 5570207763) (lf 1135030262339436640) (lf 5570207763) (lf 5570207763)) (node (lf 97926681079912863791333380) (lf 8855355989767643299894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 127550328324104) (lf 7449976939) (lf 7449976939)) (lf 3195173)) (node (node (lf 100617059360903) (lf 136350717116456) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898083468) (lf 9371909871923351961676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363561) (lf 1153049057351761932) (lf 141303419363561) (lf 141303419363561)) (lf 3473761)) (node (node (lf 8781505959233624260750) (lf 9150485875051465343020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810587) (lf 17181925384) (lf 1810587) (lf 1810587)) (node (lf 140204444672183) (lf 17181491270) (lf 140204444672183) (lf 140204444672183)) (lf 878301994438541356))) (node (node (node (lf 4764917767) (lf 1080973869248479299) (lf 4764917767) (lf 4764917767)) (node (lf 4362575925) (lf 9150666020136072118318) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 138005219033144) (lf 7449944167) (lf 7449944167)) (lf 141304224555201)) (node (node (lf 19059408916) (lf 9150359772062875484200) (lf 19059408916) (lf 19059408916)) (node (lf 1035945575462789314) (lf 9298167919530025418806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507057873069) (lf 114354578456584) (lf 132507057873069) (lf 132507057873069)) (lf 3457327)) (node (node (lf 57727112224777) (lf 9371954888128416448552) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429430984) (lf 138552827412566) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443662547) (lf 140747018272782) (lf 16443662547) (lf 16443662547)) (lf 3375473)) (node (node (lf 64325255864357) (lf 8265096202707324796972) (lf 64325255864357) (lf 64325255864357)) (node (lf 1135030266232471756) (lf 2056212) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2039929) (lf 140750776483896) (lf 2039929) (lf 2039929)) (lf 1116987276527599660))) (node (node (node (lf 3020005387) (lf 1144026466477916236) (lf 3020005387) (lf 3020005387)) (node (lf 516151) (lf 8855337974269622157364) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 1368227) (lf 9297969753449839362088) (lf 1368227) (lf 1368227)) (node (lf 12101532530700077023300) (lf 9150548936441364922432) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8855504637150434525356) (lf 1098992666072973320) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425)) (node (node (lf 15772000427) (lf 7379508371979579588652) (lf 15772000427) (lf 15772000427)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 140753058463766) (lf 139104664576213) (lf 139104664576213)) (lf 3441021)) (node (node (lf 65424767508519) (lf 7896017207143898185774) (lf 65424767508519) (lf 65424767508519)) (node (lf 23623114832) (lf 135250333057046) (lf 23623114832) (lf 23623114832)) (node (lf 16712114409) (lf 1153055658179723332) (lf 16712114409) (lf 16712114409)) (lf 963865983540641827)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 35737953558569) (lf 7896107279136445759534) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892515) (lf 140754334040102) (lf 1892515) (lf 1892515)) (lf 14093884496544902529118)) (node (node (lf 11678113930) (lf 1117009266760155220) (lf 11678113930) (lf 11678113930)) (node (lf 565315) (lf 9372080995515052818484) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 9395339272) (lf 136904835899561) (lf 136904835899561)) (lf 3391773)) (node (node (lf 30239724216359) (lf 9298059825442386935848) (lf 30239724216359) (lf 30239724216359)) (node (lf 12248998395249496195084) (lf 9371954905720602493000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385)) (lf 3391829)) (node (node (lf 11142112669538808283150) (lf 7527136367765052981292) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1745097) (lf 2056200) (lf 1745097) (lf 1745097)) (node (lf 69827109511255) (lf 13959299128) (lf 69827109511255) (lf 69827109511255)) (lf 954870334661230632))) (node (node (node (lf 4630618117) (lf 1144014371850010678) (lf 4630618117) (lf 4630618117)) (node (lf 11585104751533025017898) (lf 8265096203806836424750) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15906709733) (lf 16375832692) (lf 15906709733) (lf 15906709733)) (lf 141304359002305)) (node (node (lf 5704425491) (lf 1117024659922944112) (lf 5704425491) (lf 5704425491)) (node (lf 125907840344261) (lf 123157516910646) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 11140382728) (lf 16040943819) (lf 16040943819)) (lf 3162407)) (node (node (lf 8486322024707362447522) (lf 8265096200508301541416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192781) (lf 9371954907919625748556) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 91268994875406) (lf 132507057856721) (lf 132507057856721)) (lf 3162467)) (node (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 135253889826896) (lf 140204310421687) (lf 140204310421687)) (lf 900814488306475052))) (node (node (node (lf 13356032135) (lf 1144024269602144328) (lf 13356032135) (lf 13356032135)) (node (lf 4094074925) (lf 9372080992216517935150) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 1130517868833275972) (lf 7449927751) (lf 7449927751)) (lf 9482770504547611443392)) (node (node (lf 157236471185422) (lf 7379481348182792060968) (lf 157236471185422) (lf 157236471185422)) (node (lf 1035945575395639430) (lf 9372026953419035902006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 936856480001851400) (lf 139104396091621) (lf 139104396091621)) (lf 3424565)) (node (node (lf 127554691580068) (lf 9298275998224501112872) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309199059) (lf 138553498501216) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 458772) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178869)) (node (node (lf 93091568025198314593337364) (lf 9150548925446248644652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 138004547862548) (lf 794719) (lf 794719)) (node (lf 66528306077753) (lf 140753863868472) (lf 66528306077753) (lf 66528306077753)) (lf 1144008871808172067))) (node (node (node (lf 5167751181) (lf 14362001475) (lf 5167751181) (lf 5167751181)) (node (lf 1040447) (lf 117659824472116) (lf 1040447) (lf 1040447)) (node (lf 66528037642313) (lf 1130533262801600592) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 9372062987713613070400) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856929839) (lf 1108013059601661960) (lf 62129856929839) (lf 62129856929839)) (lf 3547567)) (node (node (lf 59926403964965) (lf 8264952087519248678956) (lf 59926403964965) (lf 59926403964965)) (node (lf 14967038151) (lf 9371954913417183887446) (lf 14967038151) (lf 14967038151)) (node (lf 139104933028053) (lf 127554355527716) (lf 139104933028053) (lf 139104933028053)) (lf 3359103)) (node (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821469) (lf 16845668388) (lf 17248821469) (lf 17248821469)) (node (lf 1040507) (lf 1153035867104346182) (lf 1040507) (lf 1040507)) (lf 1080971124630487086)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 66524816023605) (lf 112161863598126) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 13154607172) (lf 1990851) (lf 1990851)) (lf 115457101795695841518534718)) (node (node (lf 5435940877) (lf 1144030864524427348) (lf 5435940877) (lf 5435940877)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 9529573384) (lf 132506789159081) (lf 132506789159081)) (lf 3522845)) (node (node (lf 88859811084653856798556166) (lf 8855355982071061905448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 131955086458956) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 936825693676175372) (lf 62129722695761) (lf 62129722695761)) (lf 3359067)) (node (node (lf 11142328850567594819598) (lf 8265006130714777223212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040009) (lf 138001997414408) (lf 2040009) (lf 2040009)) (node (lf 69826975260727) (lf 16375513144) (lf 69826975260727) (lf 69826975260727)) (lf 1116985077504344104))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 2056383) (lf 8265105211006091182126) (lf 2056383) (lf 2056383)) (node (lf 16443613413) (lf 2097307) (lf 16443613413) (lf 16443613413)) (lf 141304358904033)) (node (node (lf 3691175955) (lf 1144050655733727352) (lf 3691175955) (lf 3691175955)) (node (lf 8412634141899923931268) (lf 139650191573046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930661) (lf 13153894408) (lf 68727060930661) (lf 68727060930661)) (lf 3326247)) (node (node (lf 1384489) (lf 8265105207707556298792) (lf 1384489) (lf 1384489)) (node (lf 6510223433) (lf 9298276018015710412876) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731837160) (lf 127552879132686) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625)) (node (node (lf 16308953267) (lf 9371864818334892130348) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 130857722298476) (lf 140204310192311) (lf 140204310192311)) (lf 954857689941966892))) (node (node (node (lf 5033287691) (lf 954875284275494988) (lf 5033287691) (lf 5033287691)) (node (lf 8389107757) (lf 105565196386356) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 1098986071620747332) (lf 6912794663) (lf 6912794663)) (lf 3195139)) (node (node (lf 1843393) (lf 9371729708147047514152) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091565) (lf 1107993268392067080) (lf 139104396091565) (lf 139104396091565)) (lf 3277113)) (node (node (lf 15570641060) (lf 7379481350381815316524) (lf 15570641060) (lf 15570641060)) (node (lf 1744981) (lf 139654083887216) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 458774) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)) (node (node (lf 134152566751396) (lf 9298167914032467279916) (lf 134152566751396) (lf 134152566751396)) (node (lf 17114603743) (lf 1269782) (lf 17114603743) (lf 17114603743)) (node (lf 141303956300021) (lf 9002902928456405270596) (lf 141303956300021) (lf 141303956300021)) (lf 819750793317302307))) (node (node (node (lf 94567463469188) (lf 16107724912) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819292335) (lf 138550545711156) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487820872) (lf 1130533264412213352) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293449)) (node (node (lf 95119098552453) (lf 8855256902879259574312) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747652) (lf 9298077857433082495048) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192090799) (lf 78074720927756) (lf 132507192090799) (lf 132507192090799)) (lf 3342661)) (node (node (lf 11068532857727317475340) (lf 9371756731943835041836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430150857) (lf 9298240000213807661152) (lf 14430150857) (lf 14430150857)) (node (lf 139104664461525) (lf 9076897052742051069988) (lf 139104664461525) (lf 139104664461525)) (lf 3473791)) (node (node (lf 93696104730988573316399126) (lf 8855256906177794457646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2105569) (lf 16845684774) (lf 2105569) (lf 2105569)) (node (lf 2056427) (lf 1153056757825585222) (lf 2056427) (lf 2056427)) (lf 1144021519413788718)))) (node (node (node (node (lf 1597587) (lf 963877534855512118) (lf 1597587) (lf 1597587)) (node (lf 11511308765289750364200) (lf 9371864819434403758126) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7315726437) (lf 13959913552) (lf 7315726437) (lf 7315726437)) (lf 9445881521099734106334)) (node (node (lf 149538950201356) (lf 1144031964036055126) (lf 149538950201356) (lf 149538950201356)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 180232) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473695)) (node (node (lf 127005338443943) (lf 116559507521576) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132676) (lf 8855392030659290234956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527921232) (lf 9002947933666353479692) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3318163)) (node (node (lf 1071961176664260774) (lf 7527172396562072010796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827037) (lf 138004682096648) (lf 1827037) (lf 1827037)) (node (lf 140204444672243) (lf 114362363281476) (lf 140204444672243) (lf 140204444672243)) (lf 878297596391964716))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 1400987) (lf 8855446057362144362542) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 127553751547960) (lf 16443547813) (lf 16443547813)) (lf 141304224751841)) (node (node (lf 5838921751) (lf 6715389554328785485864) (lf 5838921751) (lf 5838921751)) (node (lf 12027664485213765386246) (lf 8855401025763917086774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 16509747208) (lf 68726792233005) (lf 68726792233005)) (lf 3457325)) (node (node (lf 57728185999399) (lf 9371909852132142661672) (lf 57728185999399) (lf 57728185999399)) (node (lf 132506252353741) (lf 136353669906516) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153054011597586640) (lf 135249460641806) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3195245)) (node (node (lf 31339638579237) (lf 131952938975276) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980386013) (lf 10403037198) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968232630) (lf 17181818990) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1008913530458210348))) (node (node (node (lf 13624270987) (lf 1080976073842098252) (lf 13624270987) (lf 13624270987)) (node (lf 4362592303) (lf 9298023803242437673012) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831)) (lf 3293443)) (node (node (lf 319523) (lf 7527082322370501181480) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 139650862661696) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497500845) (lf 1098987168514752520) (lf 130307497500845) (lf 130307497500845)) (lf 3473723)) (node (node (lf 7181033515) (lf 8264925065921484406828) (lf 7181033515) (lf 7181033515)) (node (lf 16443416773) (lf 8265105231896812109908) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 936856480001851414) (lf 68727329169461) (lf 68727329169461)) (lf 3219847)) (node (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 138004279394326) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249018103) (lf 9076734940747651481668) (lf 17249018103) (lf 17249018103)) (lf 11678277678))) (node (node (node (lf 918828891447050372) (lf 16912769148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1441187619047702584) (lf 8855401024664405458996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487591464) (lf 140754334580840) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457297)) (node (node (lf 99517413499013) (lf 8265006128515753967656) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 131954818023496) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 936825693675880460) (lf 140203773485231) (lf 140203773485231)) (lf 3424585)) (node (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843415) (lf 9372081019704308629600) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513108) (lf 134151559610406) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 774711505823563816)) (node (node (lf 1107989974220161190) (lf 105564793733166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (node (lf 1711436586065690684) (lf 1153055658985029712) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 954862087988478004))))) (node (node (node (node (node (lf 1138821) (lf 1080962877555081268) (lf 1138821) (lf 1138821)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351)) (lf 1153060609606910172)) (node (node (lf 385039) (lf 963886874261880899) (lf 385039) (lf 385039)) (node (lf 175926223011896) (lf 9298167918430513791028) (lf 175926223011896) (lf 175926223011896)) (node (lf 136904835915977) (lf 1130538762775740532) (lf 136904835915977) (lf 136904835915977)) (lf 3211543)) (node (node (lf 8412526037914533249156) (lf 8265042157312772997160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 8855401035659521736776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 107761535320076) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3391821)) (node (node (lf 129753983254668) (lf 9150404810258172526636) (lf 129753983254668) (lf 129753983254668)) (node (lf 16711950549) (lf 91269867290632) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 1153049059096592422) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 918826688060915747))) (node (node (node (lf 2483101701) (lf 1116992771199623222) (lf 2483101701) (lf 2483101701)) (node (lf 516139) (lf 136351119769646) (lf 516139) (lf 516139)) (node (lf 7315693637) (lf 16846258284) (lf 7315693637) (lf 7315693637)) (lf 141304359002361)) (node (node (lf 3422740499) (lf 1144037461594194016) (lf 3422740499) (lf 3422740499)) (node (lf 97926681115941660810297348) (lf 9298077847537477845046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 11006148616) (lf 7315742795) (lf 7315742795)) (lf 3260709)) (node (node (lf 127005875364007) (lf 138549740404776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 9529622542) (lf 132507192074449) (lf 132507192074449)) (lf 3490145)) (node (node (lf 1466419) (lf 9298059827641410191404) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 76974068498444) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 127557308317776) (lf 136905775440055) (lf 136905775440055)) (lf 864785697394393132))) (node (node (node (lf 4765048839) (lf 1117002666804314179) (lf 4765048839) (lf 4765048839)) (node (lf 4362575917) (lf 9372026949020989390894) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 17181925432) (lf 7047274567) (lf 7047274567)) (lf 141303956250817)) (node (node (lf 19059408908) (lf 9297933724652820332584) (lf 19059408908) (lf 19059408908)) (node (lf 963880284776317062) (lf 9371954895824997842998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639757) (lf 127550328602632) (lf 139104127639757) (lf 139104127639757)) (lf 3506479)) (node (node (lf 57728185999369) (lf 9150666016837537234984) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898653896) (lf 139652339056726) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880275) (lf 9076680867865308987406) (lf 16577880275) (lf 16577880275)) (lf 3408241)) (node (node (lf 64325255864341) (lf 9371900847131911159852) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 16844783636) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 1044949469739221048) (lf 66528440393833) (lf 66528440393833)) (lf 1116999921515298860))) (node (node (node (lf 106501) (lf 14227767363) (lf 106501) (lf 106501)) (node (lf 8523341879) (lf 9298059832039456702516) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 140750777180230) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 1400995) (lf 9371756729744811786280) (lf 1400995) (lf 1400995)) (node (lf 12101424440460528091144) (lf 9150593972437638709312) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9298226494919463764140) (lf 1107999865461932040) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408193)) (node (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 12618104422856248672326) (lf 9372081013107238862932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576181) (lf 91270471270436) (lf 139104664576181) (lf 139104664576181)) (lf 3473789)) (node (node (lf 65424767508503) (lf 8264952088618760306734) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843423) (lf 138005219033110) (lf 1843423) (lf 1843423)) (node (lf 17249018089) (lf 8560226107782356140102) (lf 17249018089) (lf 17249018089)) (lf 1008901980485435427)))) (node (node (node (node (lf 1138823) (lf 1144013272338382900) (lf 1138823) (lf 1138823)) (node (lf 66524816023607) (lf 8265042160611307880494) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 1269816) (lf 1990891) (lf 1990891)) (lf 14093884496544902529086)) (node (node (lf 11678113926) (lf 1117009263874179139) (lf 11678113926) (lf 11678113926)) (node (lf 581699) (lf 7527136373262611120182) (lf 581699) (lf 581699)) (node (lf 128108474212521) (lf 76969572139016) (lf 128108474212521) (lf 128108474212521)) (lf 3440925)) (node (node (lf 30239724199943) (lf 9371846801737359360040) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124497688531337228) (lf 9298239987019668127816) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856946281) (lf 134149814779916) (lf 62129856946281) (lf 62129856946281)) (lf 3424597)) (node (node (lf 11142328850567594852390) (lf 105564659515436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040021) (lf 10402332680) (lf 2040021) (lf 2040021)) (node (lf 69827109511223) (lf 15570108472) (lf 69827109511223) (lf 69827109511223)) (lf 1008898686447255592))) (node (node (node (lf 4630683653) (lf 1144021519950659638) (lf 4630683653) (lf 4630683653)) (node (lf 1564851) (lf 9150539919346505515054) (lf 1564851) (lf 1564851)) (node (lf 16443580645) (lf 16846323828) (lf 16443580645) (lf 16443580645)) (lf 141304358969585)) (node (node (lf 3556941829) (lf 1135039058432458864) (lf 3556941829) (lf 3556941829)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234301610) (lf 891803990382395400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211559)) (node (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223437) (lf 9150666036628746534988) (lf 6510223437) (lf 6510223437)) (node (lf 141303419347153) (lf 9529917454) (lf 141303419347153) (lf 141303419347153)) (lf 3228003)) (node (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 17181573200) (lf 135805995245751) (lf 135805995245751)) (lf 918841537910636588))) (node (node (node (lf 4899282953) (lf 13690830915) (lf 4899282953) (lf 4899282953)) (node (lf 499765) (lf 7896026217641687826484) (lf 499765) (lf 499765)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719)) (lf 9482761497348356702400)) (node (node (lf 157236471513110) (lf 95668786282536) (lf 157236471513110) (lf 157236471513110)) (node (lf 1646665) (lf 9298276005921082507318) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 1044942872669356040) (lf 132507057823949) (lf 132507057823949)) (lf 3424567)) (node (node (lf 127554691580068) (lf 9372062974519473537064) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309215443) (lf 139653010145376) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 140751447654420) (lf 2007157) (lf 2007157)) (lf 3309941)) (node (node (lf 93091568025196665124454420) (lf 9371909854331165917228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8523604055) (lf 138005084798996) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264583272) (lf 140753998102584) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1144008874291871788))) (node (node (node (lf 5167751181) (lf 14362894422) (lf 5167751181) (lf 5167751181)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642281) (lf 1130537660848177232) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 7822239234749645635624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 112163608428616) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 140753058463752) (lf 69826572574767) (lf 69826572574767)) (lf 3178821)) (node (node (lf 59926403915789) (lf 8855247897879028072492) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650887) (lf 9150666042126304673878) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028021) (lf 134151425392676) (lf 139104933028021) (lf 139104933028021)) (lf 3383707)) (node (node (lf 93694038668630720082395158) (lf 7822239238048180518958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843421) (lf 137999715598372) (lf 1843421) (lf 1843421)) (node (lf 2072827) (lf 9003056051943247773766) (lf 2072827) (lf 2072827)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204363) (lf 954863187500105782) (lf 1204363) (lf 1204363)) (node (lf 66524279119913) (lf 7896125293534955274286) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 16845930564) (lf 1990819) (lf 1990819)) (lf 141304358953199)) (node (node (lf 5435940873) (lf 1144030866671910996) (lf 5435940873) (lf 5435940873)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 78069083783176) (lf 136904835670185) (lf 136904835670185)) (lf 3359007)) (node (node (lf 88859811120682653817520134) (lf 9150503887250951602216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 139651667968076) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 1044912086343680012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391835)) (node (node (lf 96218744414351) (lf 9150449846254446313516) (lf 96218744414351) (lf 96218744414351)) (node (lf 1117015867253227720) (lf 138002668584968) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69826975162455) (lf 16509747256) (lf 69826975162455) (lf 69826975162455)) (lf 1134999476013858856))) (node (node (node (lf 107763146522757) (lf 1080971125838446656) (lf 107763146522757) (lf 107763146522757)) (node (lf 1466539) (lf 8855401021365870575662) (lf 1466539) (lf 1466539)) (node (lf 15906676933) (lf 2097403) (lf 15906676933) (lf 15906676933)) (lf 141304358904001)) (node (node (lf 5838659603) (lf 1144052854756982908) (lf 5838659603) (lf 5838659603)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930637) (lf 13288128520) (lf 68727060930637) (lf 68727060930637)) (lf 3309867)) (node (node (lf 22542605918217) (lf 8855401018067335692328) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 9372081008709192351820) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367919587536) (lf 129751902421006) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3228009)) (node (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 135805189939383) (lf 135255768875116) (lf 135805189939383) (lf 135805189939383)) (lf 954870334929666092))) (node (node (node (lf 9597722763) (lf 963882483530252364) (lf 9597722763) (lf 9597722763)) (node (lf 1024061) (lf 7822284277342989189172) (lf 1024061) (lf 1024061)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 1835200) (lf 6715425583125804515368) (lf 1835200) (lf 1835200)) (node (lf 57729796874311) (lf 117660629778496) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057627309) (lf 140750642249736) (lf 132507057627309) (lf 132507057627309)) (lf 3309881)) (node (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 138555109113976) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 13959299094) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)) (node (node (lf 16376045746) (lf 9371954890327439704108) (lf 16376045746) (lf 16376045746)) (node (lf 17114587351) (lf 2056214) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554793) (lf 1153030369411907652) (lf 136905775554793) (lf 136905775554793)) (lf 819750800632234030))) (node (node (node (lf 112159649513604) (lf 16644333688) (lf 112159649513604) (lf 112159649513604)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 108807751488355205487820840) (lf 1130534363923857512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326217)) (node (node (lf 125905692598437) (lf 9150404808059149271080) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 639588116658765836) (lf 140203907735783) (lf 140203907735783)) (lf 3162439)) (node (node (lf 11068532865973856059404) (lf 7084369473998944649260) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711868629) (lf 9372026976508780085344) (lf 16711868629) (lf 16711868629)) (node (lf 139104664461493) (lf 11140530214) (lf 139104664461493) (lf 139104664461493)) (lf 3506559)) (node (node (lf 135801968418983) (lf 9150404811357684154414) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821457) (lf 91269867438118) (lf 17248821457) (lf 17248821457)) (node (lf 2072701) (lf 9003056057440805912656) (lf 2072701) (lf 2072701)) (lf 819754099167117364)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516157) (lf 116559910174766) (lf 516157) (lf 516157)) (node (lf 7852597349) (lf 16846028880) (lf 7852597349) (lf 7852597349)) (lf 9445881521099734106302)) (node (node (lf 149538950184968) (lf 1080987068958376032) (lf 149538950184968) (lf 149538950184968)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150634525732254580904) (lf 107756703105032) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490079)) (node (node (lf 100616656707719) (lf 117659019165736) (lf 100616656707719) (lf 100616656707719)) (node (lf 8117504253868195217548) (lf 8265105227498765598796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107241) (lf 9076734909961325903884) (lf 132507192107241) (lf 132507192107241)) (lf 3375457)) (node (node (lf 1071952929991475342) (lf 109962706092076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810643) (lf 138005084798984) (lf 1810643) (lf 1810643)) (node (lf 136905775538359) (lf 127556503011396) (lf 136905775538359) (lf 136905775538359)) (lf 810742501865848876))) (node (node (node (lf 4764803079) (lf 954873077803057219) (lf 4764803079) (lf 4764803079)) (node (lf 2056363) (lf 9150593962542034059310) (lf 2056363) (lf 2056363)) (node (lf 15369543845) (lf 138004279394360) (lf 15369543845) (lf 15369543845)) (lf 141304224751809)) (node (node (lf 10256777044238822162438) (lf 7379472340983537303592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736542807803314182) (lf 9371909859828724056118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016382146554406048989228) (lf 2097160) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506477)) (node (node (lf 57727112241161) (lf 8855446054063609479208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1080987069898653896) (lf 123159664394326) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986913395) (lf 17181032462) (lf 7986913395) (lf 7986913395)) (lf 3244397)) (node (node (lf 64324987412517) (lf 136350985551916) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804045) (lf 16845488142) (lf 14832804045) (lf 14832804045)) (node (lf 9150697582724241866934) (lf 936856480001851448) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080958479508570156))) (node (node (node (lf 7453250302387237781643) (lf 1117004868713644108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532543) (lf 7527172400960118521908) (lf 532543) (lf 532543)) (node (lf 16577847527) (lf 1130517868967493702) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 352291) (lf 7822230227550390878248) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 1107994367903711240) (lf 139104127393965) (lf 139104127393965)) (lf 3506491)) (node (node (lf 90068884478223274941366282) (lf 9150368781461153497132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364932) (lf 8855401042256591503444) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 1044942872669356054) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3375485)) (node (node (lf 31339772796967) (lf 9372062976718496792620) (lf 31339772796967) (lf 31339772796967)) (node (lf 193520556818512) (lf 138004547862550) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712130793) (lf 1153035866970128452) (lf 16712130793) (lf 16712130793)) (lf 13087653934))) (node (node (node (lf 112161729912964) (lf 16912449603) (lf 112161729912964) (lf 112161729912964)) (node (lf 1441187619047702584) (lf 9150548929844295155764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205353373736) (lf 1130537662727225452) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522833)) (node (node (lf 125906229502117) (lf 7527172394363048755240) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 136352864600136) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 90169349013516) (lf 140203773452463) (lf 140203773452463)) (lf 3457353)) (node (node (lf 95119165653132) (lf 7822239236948668891180) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711868617) (lf 9372063014101892137072) (lf 16711868617) (lf 16711868617)) (node (lf 9298276040563618513076) (lf 135251071254566) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878296496611885096)) (node (node (lf 135252682399922) (lf 7822284274044454305838) (lf 135252682399922) (lf 135252682399922)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 1153056758496673872) (lf 141304224719085) (lf 141304224719085)) (lf 954870335466537012))))))
set_option maxRecDepth 524288 in
private def p23695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c08b42c7852e0d841634f3588c23a322cec4370b3938ae13a8e2a8d271a4c11687290dbd3cae22f8f2a9e6704f42e58ed31d973b2c23d4ef188ca3bc2386c7630e193cc601480509e5f38e413e42a7851a0a9a796c0dd022d3cae30b85b8804b00940284f299d020802152c28d08420a92793c05907713c9625486170a013c8e72f8eec8d63010c358459b827600f422985c90b353aa61e58ea89e43071c2e4821c8e7b1d7439e4e6f88520d642af421d8276079410e8ed28e831d443a046d98ede1b6411646f38a8616e235ac0e51cdd166e769853f0b361bcc35a42b7852a0ada78fc3ff0a091a163ad86848b3b0a54019859c9da703747694f1d894a12fa32ac75d0caa018c0014f1b8816103400f4f07851e07b47808f0d1e0e1bea78cc03f00a10bb614b842d00660bb42cec31b056907e62ce841883ef07dc0fc82428ea7147c78946f38dc61d4a098c0e50261197e32f86f29e2f116c1768431093d3b4e2298ed29e2b0a3401482a69e2712a42824f118d1a1a62787c16904853c3606e8455022d3c2e002801508760d7415b4f098de21be2783c71d0d650a9601482a49e0b107423d4f0388f60afc37b87329d0301347404509852a1422000c03b017e00040284ef583da3bd2780c45106ca0b0277fceed007e3bf639c867580a2080e38e86748403080411782029df710bc2f2849e9df315f40d885809deb037477a4ef78a0a142c31786209deb11240218116858b0a5c16246b181ba02840f18117017e1ac4344c7430d110b2602582c881f303e40ed4ef39c3a033a737c04d1cdd3bc61b782c49ddf0e8c1ce82770c41040607180310201161e12f83cd1d5d16062c384010b011af63a586bc95c7155c2ac8ae29ddb111c23d4eeb887e0422774c05700e93b9e13a81fa96270ce41988b129dcb150c76e4ee380ae02222e0c05700f116f62de84090b8139e61388e789dc31de4370c22d0dda1b8276fc7730d9f1d643674edd88be185c2dd41638302061c0b180768c37186c13885029db7015c03b4ed9818601da1a6c34d0a993b5e02b808a9b5736ac6d34ed581ce058c00f4ed383ca045a768c01308310afe14782be9d9f06b41214ecd81ca118c20c4ecb8a0e1cca74ac0111d293b2617182d7172936b60b0819a979f310c0e18bce8e1f0d6c3b287590e1d36ae6d585c71b59151e20c85f30a8e0ee23b0c457093519963b086651d8f1c841f0475784920a02333c6670ead3b1614682a48def1d6c37b4ec3874a0edc18f4ec183ca23a2077c0db01dd17e62f585f89d7f17ac12885f88a8b17cc2a24ebd851a108416e82a48d5b38a428245458a8a0ee210ec21d0d5a1d6c368405b82c2016c044407f8af2181203dc07b000e01fa75dc32f01393abe75783e09d730efc155831e9c5b08a410f8e2c9d6f124419d853c9cd309747344eb58aea159420c4eb384aa12f42fe4eb187c63abe14186e98e4e1ca43744ead84e6188a1b4c3690e231c4434d46078786181a755c5ef0c0a181c2a184350831195e00186570ca912b625682fe874f17c42ce8621074e1532754c3e30c263a9e70d871e9d4b09e43124ea388620ac2750c4330292127274fc42301dd3a7613b861e9d33118474c4e9b8bfe399274cc2ef1d193a5e1ed80d6832f016c0cb80889d2b005c0454e93836a090a748c1ad03f939a612582828c4b17c4312474f84f6035a36ac7430da91a063ae86808cbf197c3a746ab887e00d415a46a58eba1a92331c6630d55017e061805e80bb017404546979cd21a5a747c297058d3a3614b82c89d1711a40ce4e81852e3a02744ce5d17793a1e07a801e9d0b0f344dd4e7b9cf61a5a741c4e9034119be3378696826717c4099846308ce1892740c469059139fe07281329cfb155433287610bf539ee3b7871e9cf305840d042cd852e0b3273bce6b07c539d60728469026539ce31886330c4e2ba21a5c34b06bd39862108e608d071d0c341473f8ea21cfa738c5ef0c0d1bc63ae86f09cdf11a40984e6d8d1a1c8235dc7630d7519be337871f07c539ae71387209cd31dbc3af47138e521c4a388c6670e21399e379871d0d5139961e183229cc71b343ac868e9cc3109c28e461f8be2187a72fc6f10eba1cd272ec0c30115396e36687590ec939660b0819c9caf116424c44a382c2137407b8180894312841fe84a29cab102420785009ca70ff41ff85009ca305fc12180eb034e072a727c66b0ed13936030876d8962390a3a4c45f0b751d163b6876f0e8919a633487489c97094c7164e499c4e38f61278e3c9c8f081411b81a49c8b039c07482429c8705840c14e418bde137c3044e3f88de146a2fdc5eb0bf538f62f585570bf538ee334867d013938e6373868d8ec61a3271bc72d04fd38d6079817e9c670a6414d83b89c630d241b44e2f897205da716c4b90bf938ae0d68e2982c2090a396ce270dcd142621d82b68a0f1d6c356408f8a0e101c284408d811a003c04746eb84fe19b633686ea8ca7194c39683fa8d8b1d2c36246c18ede1b02713c7630ec1389612f828301a2388e3728e218ede1a5a70fc0d11c3b1ddc34fc7290d3d386e3b7876c9c330a0c70bc76d0ede1b9270ac25d1c27092414180691c231ba4063866b8cd61a4a707c069018e383604e82878d1a1d8c33d4285850e087c1424e0b84920312704c3cd04be033a703c2fb0639) (q (ReplayFast.packedGroup 6 0xec5ea500b885e179424c500981160682803c3cd044540161b781fe9897097c1404bad98960c241828bac98972ec41858c4a80ff0f0403f500380de031a267c11902a5130e26184cf0831400607380e503353ffe0b381a09ffb0a5414c831c9ff7133426084189ff3159c2bb84189fef0f2c7b58ff59d4e0f827f9c40907fa160a7f8c4d306453dae1338f6a9fdf379c7f6ce6d07c13fae6f38fe99cda0f8a7f3c0d11cf60f9233fc3e5013a19fc395422381a205e673d83e082eb05e411181749bcf094c03480c69bb30d141904ce39bb2338c16a8de69fcb0b7c16e8cee9fc7377c66b82e31bc536d62778db4821310f408445a384f2068e2d183d70c41067e0d18231033d3f8673b87089fbf134c18e4fdd823208027edc6351fb313ec7e94fd78b6a07fa7eac1191d973b2c0ce4fd384f2188a7e8ce170c2102a61a880a89f9f01240954fcd84da0f4c3094fcb8d9a072a7e4c5ed0b1e06a477086109d07020474141038872040a7e3c5a50c411b1e34f86c69cb7396c0e54f6b87963daa7e2c63d1f8715bc30242058b1208127e0c1251dcd3efe32e83fa898b134426284189f370f3c7cd4fbd8a9e3cda7ddc2610c213ee6128855d0bf509fe109827e9f6f03cc0e94fb589de184a7d9c0f302953ec60d681d69f5f11bc6c74fad9c6e17ea7d5c3d31ed93ea613f872d8e5a17f2718c3d1017a16447184fa7821607c27d2c6cf0d353e761de8f9c9ee7118c09645d18b1e18447b985d09f47023469d4fa19c36184a7cfc1371af53e763208f8a9f3716343084f9982fe3e5e21c81069f2b11bc28e4f93896217f27c8c5ff03013b7e2c781a9021a184476f81f09f1f153c0eb4f8d8092007a7c5c4d51ce1387e1368e1f0c213e2623282c49f0f0184075817e9f0b12c40c14f838b1e16645b74f819c921dc27bfc1d91efb08dc0c04f7b89d227d40408e789ef308c40c04f778aaa17ea7bac5551e6d3dce33387729ee309c40d04f6f8b3218427b6c2671ed7163c3084707837e1b62186c70706190326126806f016203227b4c45d02591c1e38386908e271c4c3bb4ebb887a040a6a9c40f09c132be2c481fe994304640cd4c9b8866040a036c06d010e034475d867d0d39010e6a98043008e011464d40439aa632bc0218ca09aa700ec01e803f1aa53d962178f649e5701247954f678d86064a7b2c4570a4a178424d4f3580963cd2293c52709390b361c082cc8baf0d642eb474380921d0a7b1c03102093d8637282829eab10fc7aa4f5f800a041a7aec149020d3d6e01982b29eb310fc01a82b8895b01642564f57881e0ffc2c14f55806a0ada2e0c42b1d8a03bc180816b0b813cf60a48f3c9ea710bc2f084989ea310ac7624f4f85f612ba7a6c1ad03fd3d2e1f983449e9311a409740f1805e070c0784f2d8086078c7964f47887a041a7a2c1ad04ea07fa7a1c3fd1d193d061fe81049e7f10cc082447f88ae11fa79ec45d08663cee098812f020e38ac0824f33887e041a791c23103050c9621f810486430c841d083248e971084791874a9e5706642318e7e8e8706643a14f218dee0afa783c71f07c13c0e137828a9e030f8436e87209dff06b40e94eb382d2106274fc44708423c0a725c457085a147c24d4e47860a3af2717c5430baa3caa707c3bb06391dbe20f85cd08f51d2e016874a8baf10a4153447f8a4a126223ec4590bae1bca1fcc47f07f211f202fc2fd00bd1d8e13a8e468ebb17941af475b8eb2108401787350de20a9a3acc42108f11d4623082ca8e970c1c75e474388c604ba341c68300051cc623482ca8e5f116c165472985b63bfa393c2531c1d1c762248f32843b00f410e413381ca04ca38dc2551c5d166e0f2859a8e3300f47904717808e3c1a38ac28f1e01036e06d8e9e8e1317ac759407f8bde01fa078c0db01e10aa614682a88227037408942c1851e0b0208ac0dd0229183e2f6860e8c2b17b430a46118bda1842306c5ed0c191bb62f58e4a857b0a3c15e42c3851e0b0a2fec5eb0bf9184e2f686128d431bb435046958dda1a5233fc6ed0cfd1b8e39487268cc31b8c33046778dc619da365c71d0d95197638e865c8df71c7437d47078e961c2237fc74b0dfd19f63a5867c8dfb1d6437e46cd8eb21b3236ec7630db91ade3b186b68e0b1d8c38346df8ede1b7a32dc7430cb51b6e3a886da83571d740d546518eb619421fdc73107f51c0e39783fa87371c6c1cd47018e320e6a36fc71507351b7638b839a85f31c1417c46db8e020be2365c70305f108b636f822c8d931b7411646b78db608b20d5c6c90355196e36581aa82bf1adc0af40038cb6000a32cc6590005194632880028cbb197400146618cc2000a79cc46105893c360238f0c85930a5c1644eeb81c63baa1a6c5f3069912b614c84ac8c0f17bc3034ead8be23ab2751c2951d453a8622e8ea0832f01240cb40a9818202a22a6c5f30a9918762f8861c8c4317c431046238be2188a097c0e5025d04b6072812c85ff0a6417f410981c60422083c0e3020d040e0718102820b038c082412b81ca04aa159c29505650ae614a82b8895f17d425746058bde1812301c5ef0c0518062f7860085970a5c16541b981d206e21a9c29b06a518262f786089e6f095c2fd42b5852a0ad2158c295056139d60268e748d570a543554e4187863902765c237046207f208bc44901ba) (ReplayFast.packedGroup 6 0x21c0685039817a032a81bc31b16353c960438a3e83b33c940ec5035810e288a819c31b122540c6373902d8d1a30d2815c3431b5d409e6f389d0a04b13fc20c50178b5a106280ac1651e9d40460308c34a01f0f44068500d84be03427f8c4fd1e9d3f5e33682829f6b147c0e94fa9817a0f440674f8d835a2f0a7b7c4b70bf93d763468de68883379c4eb42ad855a11027a8c6ed1c9e379a7a4ce270bf93c9611b81848b3f167c2d384189e4303cc0aa4f1b81fe3bc60b081809dd713d427c841880db09a403645d184ce1742754c5ed1d510bb62f182ec889311247a44ed184963ea23a5c2d70e953a7e1698e9e9d1709ac7da4e89807e409a733c2771fad387e1e18ff099430f4c70f465b81c2196a0d5c0e10355057e06f815e8db70a4436d42f985220be2365c2910d9530f6129900297e70f4c5f94ba984ce2ea261ac257018d175e01785d6985b10cc7ae4c29852e3bc238ac0450e290c9601a83248e6301343984c1d806a3baa60cc32d07c53056355859d02fd2fce136861097d7389c7c78f3697ab15e40eb4bc382323b9a5d4c3cf1edd2e2e1d7835e8ea70f5413b86208df30f4c7108e1b019e079c30846a987960f82352c11d09f23962351c6371d5919d61e483e086d30da4067445580a600ac22a466387c2170675386108b4309d465045238ade180a28fc237093b03cc0c0444d833a068402b8f8c8857092c7bb44298462108e26b8182867f137c303431b80d6031a18cc27909f6187a0fcc5a103f1077e0ef818c81b7030406180da862b0dbc2de42ed8bfe0afe1f8864a822f078c08b42338ada181208ac31509c1008e0118b8a81e3135c03b409180920222013c0151da1008e6128091085a008c61484570636147c24c84a9075a08cc28085df0bce1882011cc2500460c6c18c8c1d01e2045460c82ed007e2e3c061844d01320afc5d480970df2167403a8bbd0de21a9460a817d0b822faa011c023004e2ea218dc319183a3094078811518320bb40488b8f0636116419f8f1a863700e404882f1182a00a461280f1022a3064176823d04660c6c211842b177a0124214819d011910a60098015184a10b45c783a50952147c79284191d56150c27084e3185a0c040b5817d08522fac7628e6701dd10ae18c80971839108e01c83190cc6307218dc319183a3094078811518320bb45c7831b067f30c404b8bbd00922fcc38b8bd4863302441798c25067e0c6401c433f984a024429683f3067d0bb616782d505b2404208ac11501e202446128039059e0a5c81280c305da305416f8c1d0a5a0c6424e807d02fa052a08ac42300962ef4807842304660a5c0789025047a012c0cd8bf3007a024422d8c25171e009c02886710a0e04543a98c2888470a5c078902517e600f4048845b171e309406080c32032007c815802705da038c60a8beb0856108c02886730de21a947a880ef060240c2211c42d059e0b7c60e852d06323a2c27040f18122309400290190066305407882d505be306460e845b186a4052078c00520322f0c0188beb006630540108b8f181e403407886750d5103c621580f08123309401c8091059e167480b40918122308206dc0e30062007a048c0db007230940488005205a3072048c6a301b6108c0488c25047a08cc60e85231cba066a048c6a301b6108c01c8b8f047a08cc0ce8bf3183a30a47448031029e0bbc0488c3d11993a268168c248d47108c01c804d01b61a8c74c8c1c8d47013414b9025006208f41198e5d0342055434140db8072036c0028663812e3b5c5de431b812e3a2206dc66300721a8c61280c300ea036c733831a8d473b6401c46638072009c61244238072108c60c431b86020c6418d8c1d1d7a305206dcb8f184a05ac0be80db17d5009e0618026884700fc61280c3004e2e3c61280c3084601dc816807506020c6c60e816b02fa305475e8beb0dea198c06d4423888e2e3c0188beb0d4600cc60a8423088e0c047628f210ddd1a8e03d816b01b63c84351503182d601f2013c0210052009c60a8beb063605f403e502f88423b1280bcc2105c2305208ac44f022a30f60c58bbc85d70bac61e4523895211842918504a01f024c5d44e6f9cee17f261ec3150d552e3e5c78c2497ef2e2c80b8c20971f04d45c78039173300c48174b8f9716403c5f54b8797ee2e645c3813d171d197e32f8e6e98030e541a24bf7980230f409f8bf69803051c09d8c00a05f10e40be8104a05b0c6476c502b8182030c2088413003d40a611e80c300ee01ec0188180a04f0b5415f50258182030c072804d003d0ede1db83a5018601ec03a80330639408e1c68f58a0430e441be82c4a03f0f4c0684f49883a04fc23c4f2d84ae17f25f2c0bd0b322f92341c04d1e91195634a876b0bf9115634180b2807340645d48039177a024c5c540398072012c0248b8b18322fcc5ea845501ba0a3c0118bc3181e028409d8f2d0caa1aba805c6270c093a2e7458498893b10b41d2849d0942101c2f285e70c0a1382745c3a520150b2622b8500812308f411980c301223a2c164501d8a42117c792501b89523b32808cc15183a10dc80844238842108c60a803517d540665c58ba90186024c0458bbca02f051c6075011862a0ad2805d00b20213c6e06080c31e354056216852d20270bcc24c50118bce1812807c141181d30d62f38c34a01b))) (q (ReplayFast.packedGroup 6 0x4ec65f45a9821a43ca2b8d11b203d13d63a78ad9169a42842d48e5d01ca13d409281270ae23c6c439910a8ae316a472e84f5024a15c414580e50c9617c44398bbca2172ef42f985f5083113d614584f5221618dc5a7510b8b520a2c49085711cba058432585f1221604c48208015224e43343b08bf6a21716a4145864b1cba2d3427f84671cf23a9404083c7221603441328aac89eb2d342d4828b124215c472e80e502c2182c325912b002a01240d0852517ee13d2895c13109f239e4040826d203e442e84e86988ae316a414586331cba03945a6912b024a15c42fa8411177915c60d681ff035a16242b8910b115144ae2d4828b0c6605845a69131034213a48958b4ea2630a2c3199131169d446e710911aa26302041c18aad167e16646504cd985a6336272ecfb30b520a2c0b0819b1cb22d3489890ed1cba005400991370c6e149427a8b87128944de2d48e5902c2066c8768e5d0c9617c427e84ff02c2005472c8921224e1d845c39048a24f001400780ff030205fc26e80769cbb44dc72e9126a26f05842f8808b1cba3b5c00d817f01fe4332876c26d21d944c61458633169e3964274912ba236386c7e6509d84ae4272893c64b1152229c27a4d2da06a34b284fc257213d17e63b585f881e303c40bf45a98e9e16a456c4d7b88ce07fa694cd7b028e32b22d4cb4d214234a42d48b4ca0bb325467a80991a652efe5df905d0319443e887849a8b530a2c89881ad03fe2484233812f0092005407285a9224e443c24d8531225640d40488c951a5e34cc1218141013234ac0bd8cf4a24f40d488ecc95224e34ba2d4c1ad0ae216a42ed909b17ee447289ac699019d44ce5c68c13028e308a898c10b025a3f3c22e91309a87290c2c790351a8544c6490912fa06a44a2896cc95191a025465c512b971a2efc04b8c1ea253325483d9127828e34d2694cfb31a51428607981d304ae08dc28f8e3509624282892c485083134a687c8d28a24732b469680931a0144866098bf502762e3288ed073210934a65a68d2913e62344145911d147e084488fd03521894476132863314860f4c88d8e211c361be40678bf303da35da88dc2570d161d7c61a8fbd0bfa01840eb84b1046e060a694cd2911e6021c0468ee2a2331d8424d911788b2189288ac269010e40ec65086990b924452694c087011a34a288ace271e6d3b8e6968c95027634ba02dc05b1dc6060a883c6470c66441a694cd2f1a52078c69651138b1e3282888c10d042235da887c0ff085e07522b8c1ad0ae144366238c7d028e2e926a5d0351932352c0a38d44a1a3434468d510b84da0f4c8805109a20e27ca1a9c35307710a1e61a828701353bce1e8826d175202f4779510795822b1c882c26921dd440e468893f11e6251413190ee8b3f100424d45718ae2167a880c61117d61dc287fc74f15b143f627486229f27095c7c950fb81fe126a849c087207613bc849869c977b38ac84080c3004600e400f84b100e640a2048c0c301222ef287cc1ad03f543b60b0819b1cb2020427490ed203d43de22e819ca1eb43bc5ba50f39b023f3c69f44f59e3613d427c8eeb0be64122878c22f03a543be277903b21db38747e650cd84f2433278dc4d11e3543ae18485fca16342c456250e9849617ea873c5b50c490d5e81d895c860717b455b8aa306ae0c0c1e9839aa1cb40ec51f50e39c362fca870c0691375437e2b78fb0a1bb135431d8522a1b73c4481d50d98492031a86bc68d018d43563458de6a1a7117c2e150d181263322867c0f3030d433627f84fd2091432e13b85a503fd432607d81daa18f0cc458f50c5811a34ba861c0871a7d4306710808703d20e6406850bf8492097485ed06d063538961e88e24a10b421446844ed82ba13b40c950bb8bfe076a85cc31b1bce26ba85bc4d30c0d42d626b8180a167092418d50b19286043452050af86362ca2856cf5116ed425e84b8982995f32bc5f950ab873e0ebc19150a9892614d2853c171214b03ac0ed50a382c209e427d83192082119c72c4e839f9a3a0c80f50a180c2427e2fe8e4f18694276713868d1c9b30d472685fca0cb419451e4f939c4e1a347c9509b8bea0594121457181fe15c40ea41e99c421b040f486d8a13340d480f50979f56274a81dc3d320751bae37c86eaa12b153c0ed50938d8a0652848c0871479423e83680c49c7738ec34e508da01e2cfa845cde712b942266f38982a10f0d0429c5085a01e24d2841c26901a1420606081af1c5141fe12b9079018907d60c6822b03e941f607e81daa0f734bc7e78d76a01f021c134900ea0f3393c79b507786362a8a83ac31b143141863469060a0e72fac34c50718afa075a837c237033941b671c8282a0d738847b05069895206027c9cf9320c1419e1fe8f1ea0cb3d444ae5061a0c2418e11b8beaa0c340440c1505f835a2faa82ec1570485416e086820d1aed41665b98f5113a5415e8209055846e075a829cf5d0d3141460d8854c8cbf197c2eb45638f761ef420c43a78362158c1d3504f8bfa3f5e7eb876aa09b03fc0c0504b885e076a824ce291c8a06c420c41e9831a07a4065465584aa19546f3504784aa12f42fe87690cd6400a80bc5b3202d41060ce904103413ace7228eb3048541160188f3ea087023481a8d3ea07f097481f5041809204c281fc25b13e540f60d88242a077) (q (ReplayFast.packedGroup 6 0x43268648eeaa07b17cc81e50c18062076a85dd0bb03413ffe7748075001e059c7ff90bb8336118c09850a780d2274a805c56f20154176034806b135d1c4e896905d0126025c68443678e260d9a84bc24705054246360818d021607ea83ec1d71f7e15162a2857ca0eb216442d801e9ec73efc7b181d29f7b09a47de5065a1ca2dea657ce1b195d3f1e13b8fc69f7f074c21e81d68d7f1a7c11643578d7e19ac6f3417781ae05dc1ab4c219a0a343c68485cd068e0bcc6854ae9821607f238dc49502a50d5e3a783568d8f0984141410f8222043c7df444180d205640b843578d8e02441ab8ae91402265412a8de700d2056434886bd214d0d5e04883570c0e1b1c1348f9104a605640eb8441035a430438d8ac48c0f419452043579a8630843038356888301a412986b9214d0d5e363809104d20d5c129815903ae069c0d6844102b2094c7d7c5ed0db243521abc0911f5e06b41ab46078c8e1b1c3034441a0ea1102610c09118411b1e36390fe832713bc0c9507988da14720efc5ed03bd1b1e36381779f22288c0bb862d04e6056404390d504d2388436080d103260f1c87e41779f22288c048826920f2021c0ac825300d241f45bb8de70e4e1a2c34886c10d7a064c2888176a0fb40ec34c868d220a409a83cc643051609bc134815904a6379c83ac68b1c42430481d8ac69f2302444dd4e858cd61dda363c54f01221b1c7c88e85169a41ce2a7904c8e3709542f58269010e05640348de70d161a440f486bd0e362b02742c09113aa024413480870a9e3a127cfcf9f04d205640348de70d161a4471086bd20761c6c5bb4e859e6e1d7c7108e8501a13ef687a8b7c9f3f275c88289d08d8f153c7cf8d4304d240d47de81ad04de3ebc0ac904d16fa43e481d810b0d8d413683c8de69f7b3e7c04882691a5a40d4826828b0c8e0d5c70e825502b243043af8fbc9c3b2df48898b7886af275c1ab8e1d212d41360469035051234fa7dac4930a79077e81d86990d3a1adc36281de9f5f02444ea89d720e60d5a7cfc54f01223de27c8ca4112ba28f48458257097217e634a85f89ef3290483c908a9c23325469781411a5535ee86d8de69a8709cc31b828a8d8f1b1c0c64c21948609b46104d3792ba422c03486910d7a05d264bc099192d34b68448ac71a4f1a2c1358e21207532b6348806902b21af40b84c21948641d48454bbf88ae445a3a4c2491c220a021b4c34907a20da239fc73f1ada3e7c65d473f8e9204fc0a28d668e6f1cfc39b489f846e07440c04091812243fa27ac0931965024627a8091113e0a2c5dec0f321762e1e0798fb4913f03cc87847eb8c8613543c8cf7905151e3e65f8d81026e35c23a4cca7027232b20cbc40b08221402048c92109ea02440b082710516190c31f85ef0f1e06b471580230962060407180ff0e92065c0928bbd1146227c2378c208f1f13d4048816104e20a2c5df862d0c8618fc2f7878f0f2206c43f58b8708c604c40078015224e406c721818100ee07447204b879cf202046938b4b170e32842c78aac9a4f2ab41088b4a977f03f47c8907c8fd7058422e87eb20811e460b08e590f221fac8768b7b170f3ebc5bb47eb8ec2392c8264791a1da2dec1088ac68f1f058412180230962060407f8749032e2fda3a4ce590ec22e1a048c4f5012215c6316830384e60a2a0cbc45d221d04be22e849a812315c4181809111a22514882893e812315c418184f50e9218fc1449109035a024452188a711522dec5bb808708de43e46bd812f0f1e01240ea90fb223902460d684f50bde09b487c810b0f22021c81d80910d3a090c3628197177d1e4607281ad0fd628f451f846f1af604bc3c7800f000a39040ea8077143203fc035849b1a151e3e2bb8ff90936308484d4749867e0a2c12c826f13e62b1c5518ac1010e40ec03583311c750c0e27a864309aa01fc85b828b046209641378181030627cc56380fd1eb2021c81d8edb1a4e1a8469b83031a6115c627a81dd04ca15c4468894520760f4c34f877722061e3c3c8864309aa437485b828b0c0639c44a082310ace15dc1d0858f0c2a13a4696457183ba15c4085812d1f9e1174897459f8c86135429a457183ba13d42b8874921e6350c108858f1b2e3284848846f1b1e11642cf85baa1e7290c8888b7a9a8709945b98a3f021a424a3a4c4f50ade18fc303c28b045e075a2b8c1dd0c86135486e86071ce20a2c30183a10462159c2bb81810306038c07e80771db6006c2b88a3f042234b43a48d429a5b14e429a84af0832120c1a04571821a34b227ac4f50ae209c406b50a184ae0c6a6d8c4e91f9915c627a857104e6035a65eccbd028e36c284cc257018915c63a78ad909ea08bc7db909909ea09bc2b89103025a3f3c22e82891a95426627a822f1f6e13d4137857102162d340968fcf08ba09bc12c8231213240d48948e5d928a436c78d45719f66397427a826f04b208c45a6857113e62b1c2d4d03b0d321a3412b8c350b5241da84cca43206641d63458e21213140ce12b8c350b5241d278dc257186a40cc2d4c061084515c627a828904b208bc5a68f1b0ae234fc2d48087148516a627a82891b0213d412c822f169a0f4c8808beb03da44d22b8c4f5051209bc04085710b52290a2b8c4f504b22d3404085709e3723444a29073207539767d984f504de440c1448d991b02) (ReplayFast.packedGroup 6 0x230c4a1828b046209cc72e910283bf2d3404881df1a6216162c2809114de37342ae85570bf317e45a54983871e2d922fcc38f1675077e7c881de8b5302442fc89e683bf02440ef8d4a806b00d479941df969a02442d481df14a2260c4f9908904a232b20efc5a90516096413981df1b3117e64ae80ed1a6d16a62fc85a895271a643abc68d1c4e03140e38f368b5327cc145823104b209cc56385a9221117e62fc875683e702f41e881f31f4a033a3abca23021a360c0968fcf16e917e60488e628b0b16147c880d68b0b17e42a78091118634b469885851aee42c4771908915261a3481f86e70ead3b8e048810d13ce06a477148c38122238446188d1128623cc78dc1a902b209546f382630bd61a4a656c0ed19593c3e0488a6e9dc709444ae908b01da3f2c3474e858122279c4b68a891af709a46bd4e63841229ba696c5f901220a2c12c82730b0a34b40ef8d77021a279c4ae80ed00d235a40808d049a5b34b44f941df812208244f3896d1512094c043815903bd3846217857e8b0b04b420483fd0b0935061258fac8bf317e40488d410122352e6988d989a83238447e88f31a67081c6cc4d319a6229441098a929a6308241068a588bf33e442fc41cd9cc607322fcc5f9051516162bf838f0b0930860488a89220a2a0a5bac45d1a9517e62a78091046209641398c21220632542588b75221234c40bf806104ae17e461a4d3197323d1c00380050256022489184f5021a08244f34b75948242c45be909316e932560c1818100623d1a610c0911842135c0c1818100e63d1a610c0911842248464a8d31000e00140958089010e3b8a698cf4702fe3b6c0438e10992b29044f98a43206628fc2c790e30d1530860488c9502fe060c7a38007000a04ac044912309ea1c4c2968383184204f409d8cba992b32540028031025617946984c9581223b6c03b8f47001e04ac64a8d3187061cfc6104c95830212442968c15206a384464a8d311a660b7c4834c21a10a250c34c868d1e352b0601881d28f7b1ef45bd859116d91ef62c7859916d51be687186e48cf7345466280931a8113d668284f51a5d13f627e90248cf3118c2804091812243fa32ac0691a2505de76b804b05e903e65898b48812305dc13880f90122026e316828a812305dc04d8f8d02ee09c40488b4e8ba3006c0068074812302444dd81771bce094c560868a82eb05b4345409b813605d40bb827101f206b40eb85ff051513961e9826d019d05d6048817701f209c404d85d1035a05d482e83c30c12159c2bb90f90072049c30780690ac505d6048817701f209c404d85d1035a05d487284e5078618242b3857700723414646860f0caa3ffc78790d48cab158c09390f88ba306b47b144e5812201ec682809100f603e404d81ad02ea43940bb82710bde00e4646824302ae13941298de70d161a4478786bd028205c2272c17701f206b401c860f0bde391404887bd13a2274c4d790f90662049c7fc8c2081372d3c8528175012243940bb827101f217442ff90e1012203e40bb8e851a0a139426c80910df2026c7ff867a89cb02440bb81db0872139420384a920ad17460ba809121ca05dc13880f90caa0f0c304854f0cf2429c1e990f300d227444c185d1118543ce03486f88cf302440bb827121e619e468250f381f20f0c3048577012243940bb82710df219ec33c8c8d1fff04ec0a38d01025e342a33ccfff000a3d8c11b8ed721751956048817700f641746868d050df2094c6f3868b0caa12ec8788aa2813f15e41e086088137024433c809b013e020419387128df3260c461821113a519ee47982670df243522e8c46f0ba119e633c867b0d1a4224878c26d0df142960bb8f9184e20a2a04dc09b0cf238841abc26d203d05d604880f90c7e15bc30283c320ba148c2588f91214a0d5c0ba50e582ee09c407c864305152e2e1df8b8b06453f4e1328fd307ae4302864cf51139109f609e8cb084b7096c13e504b8866412a860cfa9167d42b61db89baa0e742b44eb500189d202040cf45bf88ce16fa7c7c0e701ca0672787ccaf128938761eb86249b6306840ce80491dad348e0a28cb29a33074c7df81049a2f05b45a74d11969e2b060b68aac8cab2b040b68b7681f303e487f460f8bea3c3a07ccb4d01f206b468b8f9081f32d3407c8f91076f3d445a4416d9c3636c42f682651c42386c80f81eb01021b640ab81a081f32d346a1817704e20a2c3238f910122183c826854f01f205b42929055076e01a469143b784e20a2c29085291dd201d41db9001003640f4864416d82ee09c414586471a8641342a780f9012243c40408ee90a9e09542f5817700d2379c32a8d050cd61c9c25881d7064e069c11b81b10a6e067424281490b7633fc688816d0b9243cc116460f9a8605dc138828b0c8e3e4404890731d0a346427484f90a52149429081d7036216ec0ed8713064a02041908e1d20ba183a68ccde70caa1a44258867d1a313a168608ffe9a3301a40bb81d7046e06740d090410102117404e83270a6d345e7c7904c83d7099c1e98bf303d6033a307c60f1a2e2d2a307cd190c1e3a146f3460f96f643cc3074d2389d200e40bb82710516439482a903d1dba345c68ccd190b9a348a68bc5c90b8e345a872cb7b21ca379a879cb7b04ce2b0a878c27120aa068270ed04d1c3a2b12872ce851f99)))) (q (q (ReplayFast.packedGroup 6 0x265481b4d0d81ea055239bc737097d341e07180e5029932b63638ad884670f0411949d58c7e0a2a0e6c0b10399271607a8073030d268e0d981fe821304244dd46af84c2085414044d389a61802089c58f02250bf630b8fdc8593388470d83571f9a02040b841bd852a0a642e88e1e834b0b3c1a241098212035a0b8c4e90349044e133820b03520f4c5f98ca11f921dcc04081570d9e3e9c0cd4109924206f44e28cad021201ec03482530c7e18b413880911a0a044c0b88a6b151229440ba900282e301a412982c902e242bc1059076822734143168643022613d45444113823234040ee818919f602c405781c70386343c67f85ff183a34346838427191a00f408986af0de20aa478a8305059e0d1c68441098122042453742fb955a082c5a542c9958e082c5bd41718d16386c71085ed04da077c0ab8170821309c404880690212094c3168d1121a9042631686430232268c6828cfb0386071c4ea8cff1a1e0bf417d8109000a022c0a982c9033d27560e181c719fe343c60e8e9a934704644d185a113aa3ba2689c5430b7532b67c889c4971f18b406b49c59376271406b4a9384ee439a4e2c9c51445280622d8418938b06f4500862d04d240d47ae89c50d3213a475683c701a128066bd8b4e93ab00c40a549d18ada18024e2c1591eba3d9a0b8c24d02e1260e2a18ff30b751b260d486932005161608c8762837b06f45a644f584ea046427a869f0eee2fcc7e6858909d23b2a27ac3570102268c2d0444184ee16943198620876f3f745e1861720dd06f64dd874f037a11041db8ad91bce1a2c710863709ea13ec7e98aac89eb288c5568f1b1e1d11062208de712da3c3a220cde70d2a1dac3458f0f09ea38841368aad070643020decde70d1638840488441037a1b2452c89830b09268e11b8bc2930709dc2d2862f03460c648468a008d9318dc78141bd95b209dc6f386950ed61b240de828a8d9309dc303c6330515110656c8de70d16181c34a876b012209bc4ae84410d721b22220cde71d0a32b4134844092bb09bc3abc6470515181e7cf860704ea1ae483946bd84ae1d5a115c1b3178505c634586910db21af40b841bd8c96260c4ae4171845606f40b84661815602bc33049838c6e38f482c46c1828a24822d4c125033505160a28b4c873305847218181032b00c40b6c433020d05160ca8145073205b413780910d8225742d490730c66416410b85571b2a3aec6b480ed13a211bc6a58d8e8b53257435c868b204e1d7c7dc868b04a202447a885a9018a30d485c8f370bfa2714030854f039212c45c58c1d1ad11b060ca839902da09bc3608633012229bc4c182570be205845c785fd1c8a090c3b481b50cd630d40308e4302fe10e40838007001a001427e9008930712c47218061186a25b634a876b1c7a2d2a360c399032a05140b6864b04de02441138a890d821da4335899513051b0654484f59f72260a080cd13020235c20cacf0302d905165a6816d0732065404882570d8218dc32389d51526013c0a284f51bce30d485c89a301320cec6c644f58d161a54710876b12d90516040809709ea3634080853102892a4e0b68399032a32ca4eac6470c6e024484e8699196627544b687690cd630d403080991c8614bc6c649d58102025c73c85291b1925b61ab86c9951238f45bd46c182da0e640ca8d98828b363c0a28d68832b350c13780911e06191c0ca82270b521ae67108e1b195e08dc0ef45a984ae0244345875f1bce031479b81c712d9089e0b0909d0ee21a640ef41959512085c5bd4191832a089c0c844418d161a54710876b1c7a41921ccca9302da09bc04886c10b522a1c52089d5049e11040ac808704d21ae435e90911c42069c06883990d9116a62d48f9f1e0618cc82c8d3712bb02444b68f51150516a64ae85a9097228f2360ca9302da09bc13d809105161b045438a411f7a39cc69b8b788d8305b4137828b15263c3c51186c10c6634ca6a5c42f093610242bf4d33a23e085c5a546c18d82447a5bbc2570bd61a6434f8e270bfa3cdc25881c10306055c11646c184d21b0403082571a6603144ca81c71e6e1d7c710900f20762dda699c68b0d2a34cc710876b201e3ee45bbcb6d06f22d92360cc350d163884043903b0d822dda69bc217223d34ce12b868b0d2a32bc3b582371f0a17f2360c257186a0a1c34586910d2a04ec360867d0ed6065404e85110bf92a4e549911e9a5b392434c4cad947e155c7bc4a93a08618dc3238a92888303b42204a9381222a4c543821716f12a4e12b8cad042e28fc7928b7b04d22a4c80f4cad8122279c544911515092dd60628d7315cf072479b416d82da24824cac24f016203120b6c16d01ad16164ca8d1715cd05b65a6816d1559077e1368e8282db077c2c28f0f02da42b40b6825104e230847108d110c662d24104826521822d2c1eb8b7493af42847278f6e93a709947d4416d84e218dc3238cad13ae05b4345875f1bce38f44e949d793ae2dec68bc557209932b61288d17184105b6128816c9843095c345875f1c99161606b81df0b0a447a5bac55708de36546c7842f2231230e7c08faa8b0b02442c28a5113e6441c10b8ac28b0b0244104821113ce2a1431986471841077e04881df11c223cc4a188c31f2223f410385849187077c04888e111e6230c69988fc9187077c47988d104c6) (q (ReplayFast.packedGroup 6 0x18fc1194f9f88b60b120dfc63b037d3d3e2638f4e9f1f13642ba86089f0f09b47cd4ee18bda05647708e8a9f0b093c0624f8184d6198a6cfcd9f05c20b6c6cd4f5f825a04ac1fe8f5e85db14bc1764ee584ca40e22eac5d51dc93b7e0b48ff0847b08f47c28022889b3e3c226426784ce3f220dbc2091dbd030606081b69eff099413689fa9dc70f2c77183e08a8b0f142a24f7984aa17ea7b7c253018d3d9e4cd8ff712ed3ab62188eac9ec7367465c82d51b413d661ae81d69e67021c56c4f25a0c6060a78dc08721053c3e007800500e934c669883e29df311a420c4cc399820b4c6614d9f9b3e0b546d14ee9997632d41698cb68b8317041f14ee39f421c7a74fc0e31d3d3b2e11b81ad20813aee03b80fd1efa2b021a6c1b106993a6e8998e9a9d5b00cc15b4e9f81ce060274dcc1b171a308c7418c169d0b092c3634e83807e3a7a73dc4b1004539ce21d8ef89cc73dac4f04e5d84da401a541c335150535e665c813b1af110be217843303a9394621882b695cb163c2cc8ae49c9b3fe430446638796198a724c1af20f90d4e1e1831c835f06bc11d81b106a535160718d449c6f101420984e6869b15a41a64d47800e00140444d4581ca052a5d6cbad184932b613b85ad195934f605e81789a6339ec0674179879a05e40674d2b888a11e2694c0ff085e3dfa659ccb31a5235da659cd2b197604f46594d2b827e04ec6c74b3b809243e2593c40907fa15f2574c24b1fae43a2573c42b049638da56cc269200d2a0e19788fe84470f3412f822294f3075c2a18a639f7e41c24e8c6e307c91a064ca8f1113a5185661e8e39212d06fe1e089d0813b095c3468e27186a17f4030809c82131564084418f89de0f4c0d482670bda06fc0ac87710d321b0c30a8681031d1b46092820081971b440658a868da3155c3684a3d9a6223cc470820711f927568688d448003000406b45f99e8e041c21c8602828b35dc0a28d6880030c0c0004573800e0014045456b8372090a0f9c4db0ad6180a0a2c1371965040613281f281f315cc0eb4001969e024453781010bf20cfc000834301f100060a2800104262b622fcc9d504c2091414186e7169a389c6b98e3d0bf1275656c81459f2205148828a2281f303e46e44685849e044a0a2c101028a0cfc593824f06361a2c710868502c225b613881de8d0b1b5c51e41458d0a051449f46d784d640ea080c091020229ba369c2750d7104063428091000226ec076806902011b462aa8a7882073aec08186028d83049c10046bb84de2752348c18b1b011a1609a80008d0307b4067454788ca151a33ec26504da2b1a0dfc159049a1ada0b9c6bb0d6e06fc0b9418d8d321a7435b86c5034e2ba40c640018002035a303cd7316750bf607a860685f72b9c062429f81ee061a143c0f702a907362459124839705fc25481c388721382084c24f039a2652051c01900260222000c29f0ae2042414f80011242024453780a304e6152c17d8b4d02c217c45a585571c7a1da43358c3500c200e40e140a384e60a2c17e8b7680030a7c139809b0d820a7c08480010145070e1288e5103061b3425887651d7d028e2a5809101462a1c5bc8ac50416447a065c55916c5028e78782570bd6152c0518a3f13e6155c059ce3d03520994105875f0eca1da436c86cd0cd6055c0e540a384ae17ac13985f112da30d403080391696155c71e875f0eca1b3455682630352082c36c81571ca10276258818680030a7c13981091e0618dc0ee854b04f602440e18a87100a200c4f38a85150617ac12b808704d2275c535911f04361b4c36886d70d021a14101800100c2019c04e8157046e399c8488a7b0d161d7c80780c51eea1a6405980a30d6d027601c854b04e617c41218183036a1374265857f1a550006134808701222a1c53182870d161a44710867d201e032c04e83370001070e14f8109223e070c5a64d2ba02e02346a385c91a79070e12782730a9602444b68c35018a071c0e18e49046e40d40468d471a5603dc2bf85ad03fd392613985f100c200e42a5809102fe090c07b81b50afe351e81a8fa293af095c4eb460780e605fa2a5c2730c0d0a7e14f8b4e86a3152c1a881b8839730d47c381ca853f0a7c4904d1389be32547204d1189aa3254301422784e2089a687c58f0df10a7e14f80d6995b06d40fe4c21823209d48764b77823209d472c4a63986a2a1a0dbc5f3036e090a3f5c0f502951abe00b800900ed0a7e14f81090d5e09c404884f50fd629ba0efce211c36077a3f5c24f155a044c5a546af84e2275404886af044e2a1a357c27113aa13d41278b4d1a22308214fc921053e2d3a2b6c2450d5d0a7e511856d16ee0424048826920763884372829f1c92093c81d8e210dca32b214fc26920761a7c3bb86990d1a0f4c04380911c9a13543218e710c063c0c19f83c11a1e3fcc5428a6b14a229e4689858f0c2a1fac14584e901ea3d64118859f0306125476d8a63053e351a726c26921de2d222b6c56d1e1d392652c8adf84920a0a2b6c10916ee288c12782691c9215b4835903a8adb093c81d86990d1a0c6c4ca8ad50ada2b7a724c2690c7e0cfc11990db1a1f093c6874b7782122d3c5118f0f169a093c13490db186a03140308b772075387e12490bc8adb15b47204d7b8d1a26526b9c9951c9e3ee269bc4930a7a34ce1ca83409a1f) (ReplayFast.packedGroup 6 0x8ec0eb443f822a10e421f8c270a1e308a21fc115087a121421c841b08a203e421f8c7518a231fc23a87350de22afc5e6443f822a10f421f84858b8a0afc63e85c719110afe2f785f1057d10fe21e841b0b12045407c843f0cbe30fa21fc4a508a20a3c23a87330dee1c5421f86530a7e2f8a21fc8ab072a210a08ac2f3087e010c219848501f208fc11a85f1022a3a840ce9121121e242427788cc887f010c2198485185504562988c3681f30b3c21f80f90d5604542938423092d149e29382d905aa3132293cb9705a22e4a08ac2cf01f21aac08a843f172a312416f8c5f091331a4211c3f10845121622b852681f310fc08a82cf01f23d5423b83f30b36108e2f785f1084511de02183b507460c7c5cc831c8847179c298864a81f310fc1678043047603e42508423032a3d6421f8043059e03e42508423173204541da83a3063a14c42cd442380860ed41d18423064a0c7c296832281f310fc02183a3076203e401a875c81f308ec07c4423847e108a21fc43f022a0b3c021823b1ffe1ac401a443f822a0b3c02182eb006a3d5423b82eb890a2e541698b92858f3b245cb82db18bd04565c682c709120b3c171867305d604540a3813f087e3a045fd443f81c610fc3948bf885d70bac25fcf55008600d423bc23b1eb10bae2e285f30be20bac5008c5885d7172c61c42c39052013474c4115852e0aec02185f5076a09041d583a301c6305c192843f006a400c3558f5502d61ca42a381bb0886118418083550b860454642835d190614fc2af874d0a0e3bd45f04115a006110c21f82eb08ee0b0c286811485d71aac1808043064a05ac39a87330e7a141c17584a50a1e12fa175cc1f07560a5c07183a30bea0ed4120843f0a8e0bac6db8ef517bd170e2e18c07094a143c39b82c28ce7122415d82cf0be210743398c4d05db3fc462882ed18b919ce7aa835d105d122616382e117190b1e22982c71735114e071843310390b1e167821d987e010c2f982350bde17c411d8bdd07f2300c0fd813b03c623ec2448c7b08a60b1c10e85c50b92163463c88f1087a0de42be421d827617bc02188f911ee08741c781bb11de3d1c2ae8c78891317cc2f8848887f31ad480287308087010c1fc82cf1d022f9a1fcc673183620445c68043029204d407184690e5210e421e8c2317fa0fe201dc03b09290fe66098c2f17ae173401d86b307f12ff661385f50be2143428785011855204660b86730086038c408465f98f2313c63d8bcb0a7e197a5f3c67318352f6e0148e46902310fc4084bd38872309a408cc1b0e5317d42f982971df11c5e2808529174919ce5c680430292308c02181350bea17cc22382db0ce60a5421f90031d9a119c60987170ede1ca42e58811190d1ca678283f90a1a1ca408ac5f50bde309c08a8c1e8e53144c6154717808619cc801846705b61ccc37b8c330e2a2f5a339c717182e30bc2108029007e04d42f985ef087a125439486730b8a1bc42be835510991c5e60b813505b600fc3598716970b17cc2f88b848e2f107c2238eed0eb21dbc2e2850d0e2d2e1623385b8957f0b4c2eb4a0188ca0dbc2dc484d88420b8478a482f883a107c63f8c6f05d6318a414c5f5047e08d42f884611e6a066c285481d8bea17cc14b8a00902310fc2f985ef06ba15f42f18c8a8e2f210462346fb8bde17c42e282be8d671ce410184948d633d647aa42c7800a2f2c16386b08bbf0d742be45c397fe2fec5fe82eb180900f601e871c89131194244449585c23cc208bc03d052e17d42f985f101c6400c20c841b087a12542e1848917ce321c2e681168b8717cc2f885c2892b17cc2f884950b87122463d44958be617c41708c5909130dbc2e1448585b60b8462442c3883a143c23b4043847608d40fd813507560ec40a985df092a110c244848508ae116c1b880431082322a021c043046a08ec0fd8c13183608fc11a819d0be20b0c5e98c0703ce0d9438b8abf09de2af2161ced30d661bec1618bd68e2f27dc4f8858d13f5166e634849798ba0b545d2449581c608ec11a81fb02a610cc2ef85f50be60eac1d8900308320a5c1b884950bca179c24b88110e2e20bc634881d05aa2f6c61c8c5706ca166a40ecb91170a07941b2881c892b054c1d583b1052e0dc411d823503f612544088717105220be5d08c6505aa3162414c5f1105207940f68bd88e2f2e245fe82d517f5125614b823b046a07ec09a82cf092a1c5c4208c0d07560ec414b83710be2322c0f28829905e20742c68828908317bc2f883f50c951c5e5fc8bd918761c5c622481187560ec414b8371047608d40fd85f1102221044268599188a302c0f18be68bbf17cc2f884590bbe16ea812cc470b96322a80fc461185540262ee8c7ca00717d42f980e3052a10fc20c4fff98c2313c16a8b9a9fe3108420f8c569fcf191c7c8432d865a12dc7374fdd88420b4c776414f88ae118c0a742c3808a0d94161465f838e197a7ebc4ef1d513f4e19c80871f9d3ac612f83cd1d613f462f890cc9f9f0f347f34fcb879a39ba7e2c3bd1f893f26107825a9dfb00a40a384471dfa1d627dec24b211d3ea613083cf1fa23a127d3c3cd07c63a9c5f94af3866a0cbc57945c1879617027d2c6450c09076607981d887bb0f747358f369e23426478880ce8e5b092c25c872d212d146628c86690e493e8e32190b69f43))) (q (ReplayFast.packedGroup 6 0x945ca85f50be22e742308716805b00b401ec025183500b601d8c1f005a107417782c305de11ac07c8043046a08ec6208147007a0fe40fd8be1180e23a40f38116807b11a42328c07007a321201dcc1f005a107423580f90a1e111460b8b8d226611e439c820300762f5a022c44917e900b60128c1b08a6308c14b85f50be617c4071802d08c2106428084390a523202016c0e3005a00fc5e98728807f01145fa402d805a305a017c03b17bd00b60168421052e03e42fa83b504820eac1d180e31856309c222843908f61d642a3850d092d00b607c80430e6a1bc46138b99175600b48178301038614bc61b4025854a17d42f8803f004a115c2808525186d009601f8c17008e0c141838025008600bc5cc8521177500be60b8047060a309a012c02508ee070c63a802f0bea08fc11a85f10a02023c231819a805f010c3a18bf5005e011609f8b8c807f30ac0128477182e0aec01f805101f201140e18c750a260bd457e41c38bea17bc0e14051804a11dc60b803f00a2305c0218b99008e04561838baa808f009423b82bb01f2011a028c02508ee305c01f8536808f0bd4577403f886617d42f7803f09c2309c022c3050a222c5201fc43301f217d42f980e30a1a00fc1828307184e010c5cc8044807f2c54577885109061062017cc17004a11dc14780f9008617d42f985ef0be2038c5e2802f007e109c023843300a20c1447f89190f121e1c48d8ec508321bbc221848708ae11642418917122a14442598c850b16194a028c047086600fc2138bc5005e009423b80f90086038c028811506aa0a9c37a86771e322e5a08ac5f30bde17942be40518bea17cc1d185ef07620d7c637805106b20454498878d096e1064241892e808f00fc5e2802f004a11dc07c8043074617bc1d88047087a0d7c15f8447057a31bc1ac8931122212dc3ad42bd9c8e397c15e42bf98d631e418283591221011e01f8427178a00bc0128477051e03e402185f50be617bc2f880e3008e0afc635830512321e243c3891b1d8a245425984190dde1444221850718ee194c766845f180631ec2ca8f0c857f011c01f802508ee010c15283050a2a2452152c025183d011e01f842709622f14017802501f217cc2f7850d008e111c23c875b0e6a0d541ac86f10a7a391c63785e30af9011e01f802508ee0aec07c804318d60c1417a88fe807f2f14012847701f217d42f985ef007e31b421c84e10a1a011c63584470eb60d541ac8c6f0afa178c639403f978a009423b80f900860afc16082ed007e0a941ac89030f1a309c02185f50be617bc0718b9908722ed420c848309c100fe021830712220d6401f8c7885db009423b82bf05822f1402182ed060e24441ac8c2e85db2f1401282bf058211ac15d80f900860a941ac82f512050b062f985ef087a15f42e285e30bca31f43a58c8100862e645dd42bf978a009423b80f907460ec41af843d057e010c07c82ed058224941c5890085db0dd448042c180860b0448f85f10b1a24a2160cc330be211f461142bf86aa17d42f784470eb614342708c26857b111c28a8758854b010c63f8b991771045648c8789122210642aa8487122d01462f78903121a155448585e718e5011e2958c72808b14ac5dd403f9886010c3c485f50be608d411d80e30866106422e845903fa302464381e511d50096022802501f2011c0288ba5188e111c3b787330dee00fa028c047022a443201fc03f18b9011e0128045008e045407c83f1054a17142ee8c5900a23a0c5d042a5883e17bc2f8864b0a1a44cc22384790e661bdc60b803f17190146622814717410116023811518f64024023811518f6313c2f985f1054a0ff42dc836117ba2e6c02280f9005244cc02886710dee0af2152c047022a31ec0128c3f189e153c02185f50be60e8c11d83b101c6075c1af8bcb020e071c1ac800d11be10645cd84670276300a012c4750be20094210841d05d9009615287350e661ce437886f70406009462b8b9f007f111c7444025808e03e416082bf17922e4c01f8024857f10f407c85f30bde0afc2be8355054e21340178b82857f178c2ec8c8a854b111c07c85f30bde0a9421e82c108f211ec28685c5057e15f41aa8c5d17a200bc15386f50cee2e9401f8494858310f4223804701f217cc2f7832d188a30e45e385d9005e15f41aa82a70dde1bdc21f8b8517b20d8402282c0887f2fe409f8b90865b051c09e8b89087a17cc2f78ba10bb215f41bc8b84854b03e462182a5028e2e7a152c47908f614342e282bf1911011e23a8c17008e0454899850d08a203e43ac87330dee1c545ec80f9171a143401f8efc808f03e42fa85f1087e30dc24282a518a614b47f88679008d0a96242855f186e10fc08a832701f2010c29383f10be217bc89989091fba243c48689070e6a0f2c3788ea9043e0cb415244858abe10fc08a80f9008631dc61f8589046a08ec5cd8485180607f409d8ec08abf30dc1ca82be808f2fec0238c38890b17d42f88678808f011c38e443f986e11d408a843f07fa0afc29685c51fe212142af80f9008644cc1ca89088abf143c6134485822a03e42fa85ef09c20c048998eed0e6a1bc4152cb8d054a305a23ac115184510fe08a843f08ea121463e852d8bc60afa242c4850a4f162424bc6fb2049121608a82bb1d3511d602180e30be617d420c800d020e) (q (ReplayFast.packedGroup 6 0x435c390447984da3b8a23bcfe51fc511d61758ffe88e7007445c4471804a08fc0c044698822100c14c82950ba20c7c19083c309c5114e12f8ade88a3092c75744499fd22652223c2491d61110619c8af287bf0b6c666435f870621bc1af83cd083a0e3c2f88875106a21a419c83df0e3e1c84710868d13a6403c4ca8de7102a1f7c3fd87b308820eb4715435f870621bc12f81790b0e02f4122881506be1fea222c27b1d2d110e6f387ca887f1a3439081a4837b0cfc0de4427841e0a12210ce2113a5107e2ab82511cee17ea20ecd431d2d105600e888087f3009479d43eb89aa180a169c3c305a50fa620184150afe160c1eec3c10757190c7c5438b89aa3bc21c2c64300fd0dfe08281da86bf06b4865432d8c9a0002186c1a9041604062c8810086131c847138fb8860f0cbc1f142ed8ee2389c79642d385320a547ef42cd810e1fb2161c0870fe90b06160885d097a1f02160c4b709721eba15fc01d10710a6e1388dac852f0f5c1dc4241879a0994698404f87763ff200ec01d009e0146028829705320a6c08b83f507ce0fbc1688c6718d20ee2028c29507ea0f9c1f78c5d18b638ca027c01d052e014402782df05a232da027c04f04810af61708cd88483007414b82951ec5014614a804f00a236720ecc2e31995014614b82951b36007414a82d919ae007416b82d9052a333c00e804f05b20b3c20584030bce1264295805100c230d4346872110e606961e683e080a30a54668832119220c24428404f80a2013c4458295053607640d2885b077e0d7a0d2c04f034a228c15e8e3d04810af63b4866b2141076602781a50bee100c20a857f037609020d2c051009e0e3c445404f80a20c9c00e8295057a0f9438f87211c421a347139099186a3cdc79680610a9e12c45c58de70f6e069444b804f0f1a07643ff8e3d038e224415f82c101260d5a160c297052a330c2f38cc6857f0a5c14a8dc51b860b54664404f864e014415e83e50e421a3461a80611c4e3cb425882951e6e153c5c5801d026a013c006868d1bce1edc7138f2d09623cdc84c840320c21ffc08381c7039232a20d2c32700a20af41f287210d1a30d40308e271e5a12c484c82951e6e153c5c58de70f6e0a64191839d003a069415f878d009e0b044488e3d20c21ffa160c78d081600543178fc72146206473f87e3021a32c215fcf2d09623cdc14b8295219e1ffc71e81c7112218bc2498dc51b860b4c6e541a5834a007215ec01d059e0d0215dc0df01c21ada152c2691fa50146193887307ca1c846b987fb1c4e3cb4258868d1bce41843d9401d80a221cc00e811787e60fd41f383ef18e231cc7194051803a20f415282bd0576014414a87210d1a389c08b8c351e6e3cb4030854f09622e2c43442bd80a20af4390868d1c4e30d41858f2c857b0074152883c857700741f28051107a1c8408b82be855701ac186405180a20e5441e40f98e420f92028c051003a03e441e8c350d1a1c84152c3e307920e04437421d8aaa0f72028c06101f208740358050843b007425882031e59070e1e683e280a3007407c81c300a20efc43d83e504ae1c847138f7710d1014600e805101f2070c41e85f7071a0f120e1c299052a0c8c43081c3040727443b441c384ae0a5414d8f371eee153c1af885481f300744398051852a01441fa8dde803b20f40e1839104ae00741ca8203064e03e44518e7d0439080e101801d043a0e341c8888a843b00741c085f7080610541aa857d043a0e44451421d8eaa1c8414a85551bca315c62a83f50555007600e82030e420e0410e401d854a1c843aa82bd043a0dfc00e42a5864e0a543468e27186a3cb403084b106420afc12b8f77072a21820e1c83d03860c9c15d82a501f20af43908e271e5a0a543468c3500c212c419082bf871a215215ec21d06ea21a2152c327070a0a9442a40f99116216c1df80f88577070c41e81170e421d541ca801d86aa17dc20184150afa21ec1c8832704ae0a547bb87690cd630d4030801d01f23b0c1d18381055715546b98327052e00540068295043a201444c82f508d6173c2c4858d0b22076c45488211e7a09dc748421d843a0f8200ec01d002a003400d90750cea0e0442b42a784c20a02152c3bb01f109060488804843b0f24437420384ae1a3471390eb1869070e1838305213d045e3468e2721320d6479b41158be20f54719405187e20fac02840f985320a547fe831f0962018484f4051852a316c62e83e91c65011e25484ab034101166cf8ee8808715e47d8403d9b4e050c6c6403b807625045b98471161500ee01d893f08da241a01dc46f08e62c22017c3bd1f4900b657c8b031de62a6a014c32f165d00960168395004a00b40148043006a0ed412083ab074617bc01782ab1c9100be0129023005b12fc0124029804a0e041bc8f54804b00f4012804d08d20b347404025982e009401480f9171a00f42298c230a2a2f6c3788735008900a66138029004a010c5cc8115182d00a660b803d08a6308c5c68029007a0094193847701f2108475e86f50de219dc39a803b005e070c016850d1a5500be01d802f171900ee01e8453171a038c6118c27027e10e43948bf4805b0a5c2fa85f301c610e480f8418804b0094016803b1736114c5ca403b805a307c012803b18c20094244403b805a307c22982ef043900b601d8c1f005a) (ReplayFast.packedGroup 6 0x11ac012823b08a22104899815508e60b1c23a852f082a10440ea81c9117605bc18b807a88e730dc0e6846b004a0554899823f046a17c448783f5120e11a61e583e103be1c7a228c4511d0211a42748c3707ea009411d85e303aa073423585ef0be244cc23988db11ca239c47082c71d9211d41e583e10a521044754872111c622ec7138e2c88e7178c0e44469986e0fd422880250476178c0ea81cd08d608fc11a85f10342020489981c911ce39744704451839a11ac0128154888f236c7dc8902884712e46134139884604e45f74423804a050c09e8be88807009411d81d50392235a09cc14302722fe20e6cc23186e17d42f985ef0806110c21185e7108207340128c1317da07245c68c1f0282111a0e6c00d1a8a0732223c8db05be0b6460b8f171835100e012823b03aa178420144438bc238420e4c02503922fbc5f881c7178107265e781c503922f1a0b7c02517da2eac0b78c26887714ac2714099813240c220ac5f30bde10ec2ef4411804a08fc0bf859d08e1102e5a38a2109de2d02201c0250be617bc11d81d31c210fbe7348e230dad015e00681830302015c74343e9801a09d40b081ad1c564204061823d1582007c59d85a887cf09cc70e43bb801a10e480d435f801a036c80c431f801a32b427e428199fa324c68e8d151a3e1c64681427f84be09fa110c221050109fe1248eae80a3091413f400d801a0924028858710e501461c8805110790b3612482611d5d0b0e1308ade854f06b4657400d801a20d214ac2610796114204dc6a90dd20072027c3d50c39007612482a6803718fc19f401584de3d32006c01d009e005400d829501361f7c06a8873001a0c7c16682c306720d1e1358fd6863f035456c8872813709cc04d8414860f34fc3488dbc860b09c472c42999afe062c6dd400d801a105214ac08b1cf1003600e804f0806003400d859f09aa3e8c32183eb052a0a641f442959d760a5214cc493020e058a14acf23051507661e58306837b18fc29140799ada32ec0a08d8e803b007403c832701aa21cc1e683e30e421a340de81d9083a0a620eccde70f8106f603c832701aa21cc1e683e30e421a3438f8e21060a1b5c1dd82711c420d5c040804f081600540ef819f046e32bc098401d860a01e419380d510e60a5400e850d01aa21cc03c8327037a0a640ec846f10f5076606a887300f20c9c00e84850816100c182849b0ba218b469280690f6506f606a8873079601e419383e30e421a3438f801d0a1a182c18f82711bce076200ec30500f20c9c06a8873037a21d400e8295852a1dfa00ec0d510e601e4193835f003a0a663e88295879a3faa00ec079003a06f42e8800d08060c1408280d510e60c9c1e583e30e4a19a438f8e210c7e0a6414a835701020e541a389d51cca12c428e8147028632aa0dec0d5003a18fc03c81bd1a65007606a8079064e21cc1af887308e60f2c00e43bb9bce1e72182c30501aa21cc03c832709090c1600a840b060a0eec1378e7f01aa21cc1398079064e0c7c32181bd0e360d021ddc305051601e419380d510e60eec242401d803a3fa422143bb80f20c9c06a88730c8618b418f435384d23b8218fc31f0fa20b0c393431f87960f8c38f87211c361a346f387c11d161e720ecce1b0d720762182c30500f23e44298840b0806179c80943059f22007403c832701aa21cc26783e50e3e1c8470d868d088618b431f8de703b10b4e1e68fee83b31f443e38f6b0f4901e606a8873079a3fbc03c81d91f4600743e541d988d201e20cbc2d51bd901e6006801b00f2065c06a887307ca1c843468de7032e1ebc0358d08832f03542238872822f19942fe411585ae0762027c117060a0d4c439833d009e135c169829505320eec18f84b10046045403084e9032d0c1624483e7060a121a1f3c35307e621ca182c48906a621cc2088403001a0a5400d83ef07ce01dc24a84e7175a38cc035829508fa2edc1828bae892b005480c8e33047e00940bf448986a621cc1f383ef022e0054006801b0bde3e74719807d2031121e00e886288fb0fcc5d88bb307de0f9c719435386a613a423c4447865e21421a9c117083a2212160c0ed19fd0afe1ed8340832f11cc7e6801d0ee21f2c3468f6e822f0a6414a8117064e065c43982bf082a0f0c1a9831f09be01841e683e10e421a3406382530f65065e08b8327032e0afc1dd804f1cf6045215fc11710ea0cc442841178582121c08b8197001a006c15f844700ea1252223c3bd1ce10afe2438489022e21cc15f84470f510afe1f2872b0cda1c8400e82bf0d1a111c14c8295092e094c23e80c6857f0afc3e584ab84be425a1f6c3ed0956380c2e48dca8957171c2e68dce87db373470285cb1c010b062438489022e065c30c82c107da21cc1af864f078621cc1f287210d1a111c24bc7a9187a20c2160c5f11c66309424b82c10c5621cc22388370f5212ec4184497801a0a6414a801b00ea0c8a243c1170822100c27184b1032e125c4398023090d125e2448447106912260cb81170ae2174424484958be20f541f784110806138c14c82951c660c8c1608c24891321cc242c3e50e421a3400e844285830b0445887cb0976218a23ec0611cc9045e08b841108161414242801b001a01dc43a84e91c8621cc258847c890f0ef408a4485882a065c19f862b171d11f628c83e488f7))))) (q (q (q (ReplayFast.packedGroup 6 0x105c1d185ef027215fc0d58c2e82730fc41d185ef08261014145864709c6072409c8d07029a0fa43cb41c9882610142f784e3082e110c1fb85ef0392070c61343f783921e7a1f8c0e901c6074a1f4c4230f2504e607280e30272308a0a6c0e501c605321dec55710bd04de07280e31a02323409b8cfe8747039c07483a304850eb61d688b3101a156444943ad875a1ff42aa88088777104c20280e501c61cfc21d8d90875b155c2ae888c8747002c009801900ea40621d0c807115a155c45742b99142200c2ab88a481e3002c07380e3003203c474f428181ca038c0a2423b9c4e1a3412886bd16e908760588cfa84231034072841701d207ec10082770b71070e40684b9100d06ae3e2879f0aae1f220d3c3cd07a62d3a080c4c10202188c1ce8e70820308c473883a1095d03fe2018e9c81b716c4242404d81fe08f411d82712102058411c8ac107e20a2c0eb81d301e63d9406d804d01c60fa42ea8c3117ee3efc0a181011a8618b431c8633088e02442b481a7127624dc49c892b079a06aa0d3c3c9034e23e447a88f711de06ae19c821c834f164449241018472040447d893d13a6164434c894f17d618fc4a84143875a0ecc1b841018baa0eb41d98371123e2f9447640ff847609c484081611c8a40f4714810100c2069c0a18181113e03fc01883f109d2106418b81ab1c8208440e183cb1d520f8c10f847a8387070c390909d16b5084619c8b55044e2d4a0d5c161047638ac08082711c52050c28f8181006206aa0a1c271051604040be81db02c240f421a81a707b6066c10881431dad08460be81db086a17fc29084190bc6192a0cdc1a10746066a0d5cedb001e42ea0d3c0d50121040611d8e2b04e205841458e431c6a12c41dd90bb01020fd40808d430c8602441e6900707c2087c13682650e423d245684101847638ac0b08e3504e20eec85d82811c8605fc21c903d07460a2c1fa8e29077a02040d381ab0c5a18cc1f38625078e0244258810107ca1c7c3928e210cd20344132821108aa23e47ca8ace835705840bf80fd04e208ec71483bb1c6a38ac85d828b1c8a40f47218439035610541fa808107ee0ae42338090892f137c325446787ca1c7c71083cd097e03441328ab485730fd415c84df0c960e0c1ca8091066a00b215cc2b908820242140c27102c238d40bf83bb047638a47158e45207a390c21c81ab082a0a2c1de81d1060a148420c8280882b03f421c82711e7a0c142548457082906ae0d586b506090ef6138901d060a119c7654211957a0ef41f28aa50e42137c24b8aca82030ce45a8892316822abc108810087ef14bc1fb43bb82c205fc138823b1c5207447218439207a0a2c0268143095214841dd8419082a407422b828184e20a2c72183f7196605840bf80fd087238d41fa8091098a0a0415cc2f5071a0ae2140ca8321da0a04035891a898b32cc1fa84df0c960e3c1ca82b7008a13121fbc3f706860d1426f83950c95050e73c804906090136025804d033501e603c84cf0286348a267cca7028e35a2262c90f044e243211dc23b004a074a0a6c14d0e7e1df211fc025047e11c40bf852107e1003e007800500ed130e12f906b1e3512fe117823703bd12ee0b48f4e892f1a346f3909d130912562d885ab02e1124e1e68f1a8913092c827448782c2066c72183bb02fd0ef619783d107c61c84713868d0e3e386c7108487159a09b41de8f9b130a2b24384863f1595121e31690a1159512161eb861c877b0d5c36b8f7b1f9907361ea83bd0c42073431141e383ce078c6bf447d9ab607946a8445f8c0a0e741d286211c8a07e20e6c45f1ce212a40e644758b4a1d4a0f0c04b1d1d06ae254846102e1029e05381e103561a1c05f4473864230746b544559f9e087c7374451a132115461a444d879a34c2006c00d1c99111e00684fc883300347e84415801a4122208c00d1d65100e006901687e3003422641f9801a07e206dc00d01b50e8e006901a86ef00342624317801a3baa18ac00d1ff50bae00684c2858f00347fc4295801a3b5211ac00d1d9907f60068eb4839b00347554171801a106200fc00d003d05463258000807f08ec2f88235052a05c461b85dd03fa05440e6803f08d600940a682c71d920c5c17541fd83f60c520b8c29517ea30dc14a81cd047608d40fe8c3318260094235814d007e172c0f288f70bc6100a0a8c295039a11ac0128151039a0a5401f8c3707e217c40e68295007e243c2f7890d186e009411a823b07960f8438f87211c36389c0b8858903fa23a47fb8ba9121624142f1837703aa111a0b8c5f1039a0a5401f890f07960f8438f8e1b074608fc11a8f810c1a05c446643f187ea241a08bc3cb022d0e8e0e6846b052a00940a88081007e30dc11f85f30bde08ec0e988db0392178c2bf8435030222fc0b7806107460c9c1f8867f120d0e8e0e6846b052a00940a8803f0476074c46d81c9186e178c2f785f30afe10d420a83b507460c7460f83f51506241a14ac1cd08d600940aa91331202114461b81cd1d0211ac01285ef0be208ec8998155058e3b2423a83f1062e178c0ea84110392239447388d9052a2382208c0250476178c0ea8647039217c446588e311ce0d1c4704317882230dc1f880250bde17c411d8841082a14bc0ea81c911ca239c45d88e102de0f2c18b8fe111b9114661b81cd1d02) (q (ReplayFast.packedGroup 6 0x2a009c24d0016039413180e30e7e04d4206840501d2126c14085db0bc2084c10681d504021fda005c24d0016039413180e30e7e04d4206840501e2179c24d400b84c6002c00c80130f4e01d4034813684cf0f0c269424d849a098e6a2878a849b038c072878e84733f8c23b8dfb05c233a210cc21304322022116c31b166d08760bd81f684231c5478485d6807b00f46b5419b84ea08dc0da819a840f0b7415e41018c5204020fac26f1d2107b61e18f8e83d318c423a410f8996405206ec0dd021d078e13181e8839b098c0fa41c9849e0bea0d7c239035d070e1178eca836f10b469441ab87ca3a9c7c341a38da61b920c9c2730c66068a0c7c62b0399062e2f78242830b09e4121413980d604e20b9c68d0e4230620b7c24f0635053612f8e1e8273124c0438e3a81130224222880281130df404440d3a12a2ba2044c39310fa0224069807d04be04e43ee900f10d504e6124906a81a7034c09c814d04be1cb43e28ae707121ed20a6c0d30492097c7d683f1074104e6069825f01ce038c3a48ed100c212c40c240d381a60fc4404820704222092069c219042a35141f887828147097c39640898726103420b85b90112039410040898112227441688b5084e1084372408984c2028c00e86e51c3602247cd886a8147028c459889b104a16647d440a3841e20ac40d858d1f51022644d8ba9104901f61ea8fda80df39ac33a406d86ae40047e6402f805e01b423e8d5480db07b40f18d76805f365c0f18d5a80270fc409c826f080a105c071802f002617dc6a2806f0afe01b43d187f70f0a03b46b7406d9a8a04e4138827300fa203c03687ce80fb101420b80130bee01bc2bf813904e609bc20685bb1a8a00bc13880e300fa1e6c3e987ef0f0203b42c78d7480fb101420b85f70afe01f43be87950f060f4c12a816e80fb03940868d7c80df351409c827104e6022403e87cf0f3601bc3be407d8112351409c827104e601f4407806d8fe601b43cc407d802609540448d45005e04e4138807d0fa61e040d480ed0412396c7bc407d811201f4037c10d01ca01bc6c0407d8112351403e878280df0224009802f027209c4139825908261034323850300dd02266a2802f027209bc07280e30f461fdc3c280ed1ae235bc2f0873e80df104c20285f709c602240378807038636d2037c1a900dd02260a687bf09de36f42f08db880df09442f5806e80fb00bc00985eb04a204e412c81a900df0564370876b1ef1004e09c827104de09cc009880f0f9e20b43f9806d1a8a1e62036c0e501c604340768d66802704e41388013003202240368289218501b609c82710032002c3cd87f10fa601b47d087e100ea01a410e406d84de09c43eb8273081a105c2dd82670fdd00be09c827104de09cc12c806d005e1f2445b880d10561fc40ac85ed049a06a435b86990dad00be017813904e209bc13982590bd601bc40787cf105a1fcc128815903521adc34c849280df01bc09c82710016006403e879b00ea195203ec06f027209c4072807d1f9a028c064c4e9060d01f63bb869f0dad01be1448138805f01b40178393027209c4137827304b21eec453881f0fd2200c4528159035209447d7406d805e0e4c2a7813904e209bc13982590c7e3e8430283c300da1eec453881f0fd2200c44488590bda06a40ac824d0d260322036c54f005e18fc0058019027218141e1807d1f4209c4137827304b2034c036880f105a1fcc4328895049a06a40ac80c900de02c43458ba70db101b61e581730fa601b43fc4173849a17b40b987e1102e214c0ac86c882e709342f680e302e61f5c4098159019201bc058868b0e0e33e20b9c1730fb602c40378cfa82e706a412685ed02b21b64345899481a704e413882730f9e1e7c3cd87b51a4e2652017c54f027209c4137827304b2039407181ab005e034c3e7879f0f8a1e8c3cd87bb079606dc0a5877c81a7153c0d5813901a60a2430140d38356105c09c827304de10342dd827104b212c40698809116a20943f7824d0bda06a40ac86d90d1630f40c7885f1f4622b2069c54f005e09c4137827304b207240698605078205cc1e5818b0fee163c331418b849a15643f0816f102d05ce40785591129034e139826f04e2153c01781c904b2104c20680e50c86186c0b9880f105a1fcc12681a904160f340ac8d971aee364c608822d031607b434f80d282e717b41e5819310461fdc3eb8e8b049a05640b987708327163c7b587750d8a099c07287d3100e056414c819284cf163c1058d968393229c40f87e90392200a0d5c13904e209bc13981ab04ce0ae4258827304de0fdc1a98557101e0f4c1768f6c86a70eb440442b9882e09cc137840d0b7609c415c83a1074609541fb84b91b6e0ed440488b50fde06a41e98352874722dc406882b031e1fc215cc27304de09c41d1826707d20ae41fb83bd101e155c45a43f7904a155c3fb43e988261034324833d0a1614e21dec3ad1fee20221d6c55710ed0e8e1d683bd05720dcc43e8417081a16ec1d184bd1b6e0ed445a88250b32226a1dec3bd116e22cc7fb882a877b411c1d143b58aae203c2c787f687470ef43fc4267916e22cc406882b0fe2072612683d302df0564133413987460fc409c81c9007e101420b85ef0afe0ed4209800b003201d40b7806909c638dc5dc833b1d720eb20e4c3f1080a) (ReplayFast.packedGroup 6 0xf347f789b8817302e40268fe701f20cbc588821900c230d434a876b080502e61ca80b916d243245b5809114f6427471e8d730e8e1da45ae866b186a018472184b1071a2c1419b907881730e5420b83b5079a0f8c3908257081a3fac3468e270bf60d9c71e87b90a9e25ac7d8898104ca090405a80b9003a3f3a20bc39501f20ce419a8b6f160e0f3412b8367071a2d7a07cd09d01f10e561ca800116d218cc5b6822721910e561ca8404877b1b2c1fd43a1888e0fea1cacf910c660f3484e872107c60ce41138b7083fb12541f141d9892a07620acc417077a2b5c0ac81fd16d628d40488a7b1a862db471e86970dad07f60fe839505a6256a0fec4d71a860f340fe8a39147610841d0875f0ed2388433586e306ae30d404a83e28843418414887711eda27c20fecd43079a07f45a18421087709ac043900688432a04696849283fb135c8308ec683c727342c7898082b317ac32381fd012228d453d8251010e10844e481591bce1a2c71081e31e361b5c55d83c71f8e2db2210c4d70516350c1188b6d0777060c21d86d6872b26e4829849283fb07f41e683bb12b63fac19a839514190eee1dd833508f90eee24986990d1a379c1ca89a083fb191c26b83bb12ba350c14583cd0462060c0308c350d161a347108e1b0e420f8c19a8a9d092607f21eac3351fd50ef656b83bd167e2d041ea8339079a0a941f187211c4e417c1d043d584ae0ce41e683d5054a0d9c1f187e513e21c8413282410d1a389c7e780b9016a38f400e43bd88420ef413684bf08160ed475444bf946a44145b444218c66000404683b506b630046a4427d828e09f220bc42115ae2cfc25f84171e66285a25fc637011a0d6c69f44bd964a2c8c2c78aa08973349c8504417865e12540ec8a3b00d6021c20b44958e421a34850449180d601a44d64485879a11f63378492884310845b48a37164204e61978138884310844eb8b1e877b0ef45b64421854a108223dc339218d11de2788741089d11d670d8fcd168d11462f98e92803b00742284467803a198206ec01d01b9117e00e8658800700740014455803a1942227c01d0e050fee00e83fa888f007432e4443803a195a21dc31f0d31108e1ab8b46884328dc4eb8a168833157475f44179c1a30d21adc08714410a7614e835a882b39a47428a3a8827080c7ba440d939a3d445b7440596823d444dc4403968638f453643f786720cbc59043f187e20ce44e543f1939e256c1a389ca87d3427439043b782320eda1eacb6f054a28e21deca3b054a2dc21ddc4d71d6d0e861d08a38876b0ce45a043ad84da17b436b808702b232842c4818c87471b4c38f43a19c7a2792126c46f04990bae07282ea8737098470c8e8a86ef199471e43678cca3dda1a9cd7b0e410cae84e8ec6852306b45f5829085cf092c7b68e171f910ace3218f9085273f9c06b42918ee22fcc112c5890029007600e82e7056617ac43f401d844a0a4400e80d685230a443168882844b0b9c1e682b307c208a41128721200e1a34063809317450a461738293052217b41e58f008653120406c43178dce0b0a18ac3c1003e1802073c5ef2016148c2b7839f073a1334260845f01ce08bc2a6861d09ee0362183c3c10c090bee3168604821306a41058108820313cc08041a38346425a173c01d10e1036e27b80da85670a4c14883cd1e0101be0378e3c803b035400e8832851b0184721401d872220ec00e825f051a21fc1fa833f1c261ec2146c2b305f6219c1468306803b007442742b3872621e2147c0330a110a3612585eb051a0a4c147829104be0f4418a87010dbe1b7437f868b0d320b9c61a809301a10ac631e833e855718d41628f8906510a0615982b1000a3d0a00ec01d05020e44155884a85030cac18b85f707aa0fd47ec82ab06a60e441408e150fb10c5e1c4839307220d9c155831686cf0aac423432b86a60e4442282ab86560aaa194c4f7009d0c5e42482fb107d0a061c8884510923e743d6401d87120f4c13085ed05260a4436f8281062e1a2c372870b0ee22fcc1948393051a0a4c447801d132a0d6c0f3880b0a9e3ec44134329851a0a4c194835b0b920072194c39307120df4447888704c20ca21a9c33105550ca6149828f079e16341b38f9a863f1a3480842ab851a0a4415590b2862f0a4c148839b0d42033a18ac29305220e6c350869501a20254063430786e621b217dc28d05261554387842a85db03dc24581548277372c677813b1b0d0bae0b081b30302390c0188012858f2d945be8d7315110af60ec82b99cda05ba14cc16101c642a464a428185220a4c36e426384ae39ba126c51b0e8a3f32065c0cb150a2d842ae8b788433135c721420d89aa14e20feca0d1752284a0fcc4b70911075619c8fea81ff11642ed84988017002c07f418f801612520b8c00b031d015e0058056826f002c18f400d80160032078c00b088d03a6005840281cf002c0fc40e580160dda071c00b062d036600583148113002c175407580160b1a00fc00b03f9006600581708027007c005c0e301d2074c005826300260864140401381c6039c07282630e7e0934009852b03021494298850d0016104c206840501b2105c2ed83930bc2124431d801904260eec6c68d951ad2364c6bb8d97084a03b422784a50a7e1dec3d585630ca60ca439d8f1c8033004c126863b0112))) (q (ReplayFast.packedGroup 6 0x1de816868d08e901661c0803f06da0dac1b784a903fe343407a82370a560602010ce970e26005c0ee806107020a2409a838304f605ac1ed844107ca1c84391868d0cce138402c846b00ee192c23f85890b5e16dc07f8403083603dc0b18d6b004203bc35386d5036e052c2e785d3038a086a23fc20103fe11747508237036a100c0c0407787ae2a4c5df8f1f08fd0166346871300c23d6c1448d0d02aa054c79083b51db201dc07b817d02f6048402c8451003212bc81684750c5a023a270c3810706143a0a5c0b909c1005e0308381007e3a5c1c183db002e18dc321814b0a562e1c1a384f1834a1c8434684e7017213c20a5c00f02a614442048e7e802f003c01f82890a061024287851108b2115c22e814307ce1fac0a58fb30c9601dc0bd818b002e06e2288c2891a1a05547908ed900ee05ec00b856a8a1f3a0427e4507967a29cc6b98b568a0739fc25d44fd8976116c0a944bb82a612ec0a544f382a6052c219847e89e313847fb8c3514a5139e61a80c7049e2a32270c48513d112a61e280771db23c9a23dce4308f6060211cc23906e111c60438a2a84fb35e46c6413f8be61014238413b827609f4664813f1b0507661da81d886b705847cc8e4284d70e741d4832283b323fc48781d91219011e13881611c860ec402384e0819309ac0648ea8846b09c473c829b06b63954729860f04690d6e1388161217639e4008835a8763060c21c817e81171144202400782c2022c76b800702fe060c7cb843909c212a47ea435187620d441214239869e0d4484d8018832f08e46748ddf0932116c0cb44dd87ae3f62267c617099d00361e1800c89a7155457444cf821e063a21fc43f1329132e2da8200898b0d746ec44c19dae12fe039805e897b2a344ca8b66897710cc24c4495866a0ce457e447d9b5e34fc04b8cbe88f700c476d41bf89aa06fa23acaf502de299a211cdfd1b9236146ff8d4f0e3233a202fc05f00e2004a0c2c5f102c20612210c5311965103e1fe840107fe06e435643a3881e0e8c77b440f8812103c77b4029867200a220ac41514b62bac2ae8ae0882b2b8c52e855514ad102e130871f0dd61caa202c4dd0996006202fc05f002509f613e813a87ef298c53c834f06e10fc619c832f16290f7e2978182876b338c10383df1ba10eb619a8b02874706e484d429599d235240498d2080bf0a5402f4347866a0cbc57742999d023cd472c422b869e1532089c4d51c8500be02b801f1e063e4402b8099067e0a640898347045616f400f84d5051608c40c1800f025600bc550802f027227c21a3c0990ae2007a14cc22b0132007c08983ab0782015c26a833f1e060a2c1188273030203cc1a3832f05310d1e5508a691646042458c4299882a0f92115c0570132044c1f5801f09aa0cfc1ed90dd051608c469b8c9482270f6c02b8099067e0fdc81540578132007c322862d0c8618fc02b8113139201a45b489c9012229ec1158b6b16da108427a893508de03b410b8d8f1ad24114682422b96d62aec10585bd15761ef46cb411380ae026400f863f0c8618b4089826f04560ce44e58b7104a6379c34586d3075a28da115c3cd1fd60f8c4e783a307e1044e08982710456272c5b88abd04a605d46f3422b879a0ce47f581e31f4e273a089c3f11bce108c34540578132007c31f862d0c8a0a2414c8161009a015c53d8b6d16d6093c0ef81130d162aec0b78c211a262c7a02bc04d02c218fc321862d0c8a0d1c1da84df1c82344c5bb85a1045638bc3688056876b0f341fb83e30e3e1c8434686d3164a05bc5404347879a05841a384df1c8601841da83e306722dc453e8b6f0d0a2af21dac71f0e421a3406381df049e2a021a3c3cd07ee0f8c38f84151c3612f45f98b248533007c14480990c7e190c316864508420f341a383b503ba0a6438f87211c421a342058493010a020c3f28a3b13ca13947c280a1017e02bc20243b588420f34211871f05330a641f14347868e390426f8421079a227c23a83b506723ccc51b44759e0e108e7108e1b092628e451d8f6b13e10d1e21083cd07ee0f8c1a3871f0e42388470d868d092605bc51c8a3b13ca3dac15389f0882b1c7c3908e1b0d1a05bc20a8a80868f2c845928347142d0c660748318884312fc5b6440b89260d5c51d43f788f60fdc5b443b587ca1c7c7108caf092628ea14cc3b5167d007e06b8099003e0a6407cc641216d007e56b829901ae0264210825f01f2097c19f8e410c7a09245a382830dca1b9c5a18e211c3611d4346835717e613a420580810b12163c25d8aab0ec6049c03a801f14da265459c442195ae0a6404c80d70c560cfc22986e70d1a379c4dc429985322c4220bc12708210a660a68ad683e718ec26a83eb03e6158414c441594fe3dac527440d817e101634480028807136c2648018872b1be4213435b9caa06e2146cb711f062af20f1c1e3139d07de0fb85490b7d02e612780c681332d1405c80d5013109060078ed68133026456b824b04be384c244828309621b9c34689b9051a436204cc0b904822b5c04c84150dca38841ad84228133097c046835b0132288485f8b10813318d419e824b0506352404c8c98848302e456b83930496097c14186e71c4e1a3486c8061080610147138f2d09623c9205cc0d704f602e20acc6bd050903e670989b88173056456b8b3f0172) (q (ReplayFast.packedGroup 6 0x3a5c0038f0300e60cfc1c1828b046209cc07f84d7085212740308027015103fe04683db068a11f2039c007070201ca064c471079603241f1871f1c363dac4f640c1890a3dfc226407387b60d1c1a08dae80bf1214513404b82ca41a2024c26f08a1011e69a8cbb0126342a010c0850106111a00bcff711e90046738860307823fca003ce97002e05841388007004208646d880071d2e005c010821902c2135c0c080610c860f6c1c18011009a066429485251dae012c0a9803502ee32cc1e6810f07c60ed4390902d121900861ed8e970706005c003801102c2008418280491dae390c1d8814b099e0f9a010c3db1d2e0e0c00b8007009a0584010864b029639040c0843d1caa017a010c01707b63a5c1c1800700220664026827102c20f5c30b8021076608041a8402186e20e0414c4011809a09c40b08e790536118c09f80470432135c0398071030200840838401002201de092814906be090a008d0bb0d6a00440dc8edd0286090a010c1610946046c01080e2808f39e402680470c96394c72a8e4100bf0de42c14047853639e41388047024a399c0da81b3097e121a023c2711cf20a6c023846300be10141a786b50265011e0b082fd008d017e73c829b08c604fc026827102c2390c0c08073008e42ec35a8107002204cc1d9840e808f0584251811b01e20086060805e800f3a5c00b804d04e205841c183db0072011c22880590042053c20180e50c9616d436880068043005c0238e9700b2058402683831cf20a6c2d08125004218dc32185290a4a14840c0803507020d1c74680ff03b1008602380171d2e0a6c0928e79007205841388451090e168402c838307b60084280864b1ca613240c0803107f100861f883db0686005c74b8e7900720584138804708a2121c03084e90b4201341c1862d07ca1c84392868d0cd20554258817d1c9600f40a080210a2e0e04236807682ab0fc40238e970c5a0f943908017007201340b085a107b60d0c73c827108a2121c030829b024a01641c08161030200d41cc8e8d02c504ce1eb861706e1011e74b8017007201340b0827106a204cc0a780470c861484295852f060a012412085731d2a017411f835b0d4a0e040b083db068e305474683b502aa0ee41e383e30e421a3484e8474808f3a5c00b8133029e02040238039009a09c40b0838307b6192c0c5824106860fc42b98e9502fe06e42048e55060a0124616838102c2305474683b507ca1c7c80381df04ca2a7a099ce97002e013413881611cf20a6c23181330c8614a429285211c860604030800f006242ec176818507020d1a0c2c3cd07c61c841c08e8d056a058e1da80768267005c74b8e79008e00e4026827102c20e0c1ed864b031639540dc86af090d011e74b8017007201340b086370c5a0614023814f04823a541d88d530371011e74b862d002e00e431b804d02c209c41a883db1cf2011c256813302ab0de41e24059824e01620a7c16108f5052e26b84968073008c01c84b1205105260da812705d505064a3894d13ae245a099c5f1052d048e4998ff711dd03be1eb8a92802f0e0400b4029865e0ce459880290aaa2c72010c9492142245200bc01707063a5c1ed828901de0c9c1a0834509ae18dc32185310246108403c802100c20f9438f87211c421a342498c35145100863418183046e0de47aa802104d60fda010c3e50e42389c346871f1c3638847af84930a0e07fc2c48bf3004212f2091c485119d03be74b8017070603bc31b812301fe0cd41d6843b141503fe07f8d8c8247233c242810f866a240207fc27d01ea369c22e849f086635ac0a08cb881df12546c68017070612846d380f501de248a07ac147197103be077846d120103be24288d2802f023400b40598b6e0802013c335075a2c0457f8a6111862a6a00bc379004e03bc00b8e9705120e0c1ed80ff067603d4325808f09be271408780590b5e16dc00c848f050d03d61eb8a930b6a016407a89c5029e3c4a07fc02701de005c74b828907b60d1426b85310a520bb44e28153021e016409080fe81530f94390868d186a02e453a4027870203bc00b83271d2e0e0c09986370c86135c298852905da27140a98f21021e0adc2c083e50e3e1c8470d8e2709e2141c03090ab07be08dc054805f0246009c2a68589090a2fcc0108a4c8267005c1ed834481ff16bc00c40ef87020afc00b40219c7a27aa00bce9705120e0c1ed801707021c4c01f8073004203bc07f82ed09ae0adc02c85af0b6e00640b2810f1c0e060427983a504390166100805903fd03fe3258e410786137c284831d1c0e0ebc1d4850f06e216bc2db80191ea60a1a077c3d71526399c27980598366047c02f40219d2e0e0c00b871300c20e0401086370c86135c5c384f1066a0eb454d8ff715fd008600b8e9707061c4c03980610702008402c862d1c820f0c26f8509063a0ebc1d48371177a260a02cc49507ca1c8c33387210d1a0e0c74b802105120f6c32583d700b211ac5df84bb09323a841ff81b71ad614141f385890296173c2e981c5090a278a02cc3d7051205540a98f2101ee04cc2678123028608e2010ce7509f9005e74b828907b60e043898061002e008431b864300b203bc2958b87034a1c7c3908e1b0d1a139c07f858917e503fe10081ff02923df2077ce970c861c4c0308f5b1e420d1c0d283b50e42) (ReplayFast.packedGroup 6 0x3e4432181291966066411b90551a3204c6593800502610666091816789f214a40cc81311e1e1c4a094c3cd124e0f8438f87211252418c0ef4123a08206841fe8b270ae60dfa02ece9707b63e443218025083a0f3404c839707b20f8438f87211c36048c02e85250906070c68c80050ae604c40cf405d9f22190c1388153196644cc5fb833b0a52017411b816702d241547df82ff0a8901761219041034206bc094805c82471a340f28e27124e3dd4091402584ea06b47a28fc11dce049c7d88eff1f7e150c012825386be1042110c35d044108fe2b98f40847301a44bc41f195722ea45b341e583e22ea4558418f8b7a0f6c1c68345031e37fc35a81e081eb363407a8da6831f16f46ff8d851b9207940c741e387e240aa054c06b015103ce0798feb1311063e558858d03c501561f0871f1c421c841368ee30cc60d5c27282bb094a112c2c98363089e3c0402a86da811313ec1df83d71d4a16ac2d880891dbe063c2bd82af069508a64ed89851fee276200bc94b002e251a006c3fd07fe00320f7c2cf047207bc1148365197908e66c58cb7028e368a114cd571aaa327417981471ab1089618883130a65088619281da843f189c291421b9c0637cc1b28d64841b14947b8819f046e05a422e842f003107d609d8f3f0f1d07866b183651bd905f6390868d0e3e386c6f38c3513122ea44f04179846e06c4078819c82ab049c3794153996601e435a832505e903ce19c8aca81b718b403f40c193ba3fdc4c4402793c2277c01389c680cb095c1e6900701b605e202fcf33002b278c032823f02a6055400a90dd12ba1d5c0178259071e017c52689f903c228c200ac0c1002a0554017817d05223bcc079417d84ae09b41e585eb069219d47fa90071dc6198c08b8f010e4208e42258593094e015434682bb0436428425a83bc818300540aa8a47079a00bc19c83e30e3e08e471089d313f500560aa80c1005e09b477986630b1200544f640c1949a050c1c18a1d1476437c19789fb017a03020aac2d312ad054e11f854b00c903ce1c789ee80cb019407982d312be00bc1e683e10e3e1c847108beb13a606b44fb40f380ca03cc02f802e81e7019407983cd07c21c7c3908e2117d606b41bc826a81e70f34079802712b103ce1e6825506ce287a06dcfed015b01040be80c480cb08fc5148153070a190c7d183cd07c21c7c3908e210d1a036c032820d1e0600bc4e989f680cb0f341f087210d1a1c7c70d8e2100ca02b4781802f13a63e1c4fd40ad879a03cc7c380ac81b70f341f0871f1c42190c03b80db02aa09aa0a9c2530ae2054c51c8a4b1de609b4331822513ed054e2b88253079a0f8438f87210e4a388470d868d0e1a19a4110802f13a63e1c0a98a4713f60d2419c81ad1f6e23547ca84b104fa087c11480c706361b7c0308a1d05ee3ec41e181f5064509f623880d084430f341f0871f1c4203cc110826b879a3fbc4ad89d312a5094e2b88a2706f201961e683e10e421a3438f8e2106c2001c079826d1fee198c1ab84e50b12010400a89ef0faa01944a9415393f6010c51940ad82a6285a032c2531ede0194062802b015908fe1e6827f13f908e682f8720844309bc15341438786050a10ec33914e100de0ed803706ba39ca099c33907ca1c847138133118a3dd446041af878a06ba0f1c3c91fde078a0f9c68d03e6417c4be421b948e2ea44fa41e38b8a078c2c8898a84272c942c88aa884230e34262420d9bce257a101c58d0cc507d62a7829c83e7379c4e041f19bce277a079cfef12c1034e07980d280bf017c33a41ef9b2a36246aa8d4d1b1608446cb4185878206120f0c0bd0b320da2087c46f042e043a0eec1ad085e126c097845903e904060808b4e83b3169c360410f9b1e326c6b4410189de288a005c101060e131c26c856501e2002a080cedf060e0c542ba84ff001502b6056840c801b136400640ff9c621c4477240a78bda386c36c8bf30b16029a06dc62901b6043a03bc1010c5203fc77785b300ed071e13c83b6838b09240e2415d84920e6a07ec2570bd606a40558553038e156c35b81ef02ba0372070c0df01c21b62009c0fd0025042e1e9825f0b1e083c6508fbb01021dcc3bc819f0d9e19b4085822103e106060c082c4838b26541098f2e837339e46d8857306b506de687856c8367163c1ca41858c12027c64a418183c21184740819e82ff155c10b8d9482fb028400e41778aae08546a041258c62168a07fc629020203fc1fe812480ef16b407480d900ed049627b800a815301a44bd404b9bce26ca004c95d07d6158409290dd1f160e941ce84d50bde02a47da853d21a634440258457046200241d1416d93a625da0b1c273076e3e420aac3eb0756040403a839d09ee1a8a0a0c1670281054e61e895a82932b942c68a94828718fc7e1414184ea3b3a039c02500e504fe31484dc82670ce410186ec825b30f44c54125a1ba07ca017c007005d039e31380e6823705842d0410f8c52040407f8075073e180c26680d9031e414207fc0750c09032615182a1074102a631d820c80ef15dc301407382c201da025c53d0a7212040b6804b0a15017e7c98720804f095c1b340079d2e001c7c8808d00e602a426b8027000e0e0c74b8f0301fe34fc23e83271a86032402f40ff825a3dcc22e85348153023400383db08fa0e041a240278702)))) (q (q (ReplayFast.packedGroup 6 0x6ec006805e802f1d7c3b48e210cd6033c71085eb01a20384056400d804a0e3c1ed874f002e006404c8675004e003200cc379004900361e683e1001a006400b871f1c42386c00e80991f1a274c02389871a863e1c4c5401d8e421a3438f8e1b002e006400681bb004a3e34022801d0112350c021401d8e421a3438f8e21079a0d544be82650082033c06887c300390106390868d0e3e386c71083cd04ca3dac06780d10f9a007602080b5003901164cc89dd1312350c7314019834a0f6c3a78019004f3d743904019801a3e3402280170e3e386c0068025004e09e43908e270e3e38841bc809913a6262479b8beb1e5a153c0d884b103b63b7c07d8019023a05e2022c7210d1a003400b83db00863e4402281630c95011600b87210d1a010c7c8871f1c4200941bc805713a62624850897a80872664850898c804f0f6c3258f9101e9005e01283db004e005c1c280d6804f3e8406b4017804a0f341ed80450e9e009c00680250af2076c82a8bd5045e06c407d837900fe015c021809f079a1c7c71089d3002e131c00c811d0592012c0ea8acc802f00941bc807f00ae1c7c71089d30e421a342bc905517aa08bc02180170097036c548401783be005a013c02506f201fc02b83cd004e1c7c022c3e3071a1252013c02517aa08bc2bc905506f2010c710804713a6036c0ef898a804b0f341698027004a01141c190df01ce01d42c483e10e3e388470d8bf3139e274c4c54045804a0b4c01382b3079a0f8438f8e21008a04fc03b827f008d01161e683e10e5619b4390868d0e3e38840dd82b300b2019412f82490446382470590d9050a011402080a10056014c02580c11316080c4c34065932e266c4c9826d040501661e683e10e5619b4390868d0e3e38840dd82b306c20164032825f0492088c7048e0b21b20a140228041014200ac029804a80cb3d9c4cb4025879a0f84395866d08a6009c01290df00ca0f341f087210e0a1c7c71082d300da029c4bb898b130a1e844bf8981037a050c13686631dc613941ab80b7015212c44bd85930b2e13ac05d83390106032418740a79c42274c4e7899321e218fc0a1807b0922346a036c383004b0f3413f8024809702fc343844301be1f3405387c2808b0924395866d084e102c4ef4025804e0b4c1e683e10e3e012c06180251ece009c169804b079a0f8438f8271001a01b44e14025835a09d40228caf119200944cd40c3932e277c138806d0019012e013804b05a6263a02cc5ef1f62159c0d68fbf1dfe3f0413a805904a503060d682751f623d140aa81fa80eb18ec2b78605073e180c2f49051065101b670d8e2103be01b40b4811d00ea4152032c2790c4e15bc805821f074e0e7431180f10872076a025c62d1f21011e0b68992804f0f6c013829305a60f341f087210e3e1114023804b013201940d680c104ea32bc4cd40c1835a09c482f8caf13c101961e683e10e3e38844e987211c4e05f44c58985131201ac2f6833904c63cdc12b842500a9012e1c18026808f0b4c01383cd07c21c7c7108445008e02644e981f30e41011e0c9898e804f0f347f78026808b046487c4027937e0f341f087211c4e003402280271f1a3fdc02580c0808b06ec02283cd07c21c84713800d1f22011c13289c1079a0f8439085eb04ae0d9c15d8064808f0f3431b8163009603ca022c3cd07c21c843958e270cda01142558047018501161e683e10e42389c2228045018503d64bb89971f56266a061cfef133101e6010815e809725fc7ba8986808f3fbc022c9911eea265a014c2651a79009613885ef035a3f047d88eff03ba3efc2b38cb306be105a006c3db01ae0114006904b025e1d84138819f033a08dc2b98d18802f04b4554400d801a011401483db01e900360228025002e0f6c06b80290ae20e041e682710516054c02b8079068619d4006871f0e42041470d868d0ae600c40f2804b08de011a025cfef045100a60128029079a0f8438f87211c361a340258fef11923dac45e404b9bce2312014c3db01ae15c400bc025008a0f6c061864b002e0de404c838d06f212540c7401787b60114061864b004a005c014838109420d1424a8dfb19d2051c6e44029808a0094061801707b6192c2de8397079a0f84390868d1c4e04a4825849b05e60bc40978407164e07d43c784e3084600c41908029065e3cdc02541298b7a026400b83db0c9604ec35a821b079a0f843908e270d1a1c7c70d8e210b7a02641ed864b03ca0fb4237854f04523de44e98ab2802f0f3400b81331fde231a091c3790131030e1ed8025008a048c1bc838d0132128406180f5868a125407a40c387920f8438f87211c42389c06141239d2e0f6c13880450252048c1c08345092a03d4493891d082604cc4a34129a096126c097840902f2298a091c045004a02641e483e10e3e38843908e2701860f6c1cb85f100f22fdc0a98cb3064a0c9c1778123046e07440fb81ee8247346409881d68187274c47c88f50dda22f202ec0c30281011620e80251d2e3e44321805d06f20e3411083cd013216f40c0834d024608dc68c8573041a19d4022817d0e3e38844e9823882473e4413881230252412c29290f7093d04a67c8827100f232cc0b39041047e0682091c3e10e3e077c494405d9d2e3e443218271004a107402e83810252412c292849f02462c9c82a412984e2) (q (ReplayFast.packedGroup 6 0x5400e80a702c2093c33a87210d1a427405c806108d2001c72182751f22002c1ed822d011607640a54027804e0f2c1668027057a029c33a87211c4e0f2c2f6824f0052045c79b855b00a900a600a8ada804f00941c78015014e19d4395866d0e42002c0138aed02b22e02013c00b014e01bc5ad4025800e002c00a8027004a0f2c1f0871f0e42386c346824f014e02e44ca806103e200743b68116804f009c012c015000e002c00e80a700ca19d41f48b66802b029c1e483e10e421a3400a8007003a058426f8024802b00541e583e10e5619b401482450d8d00a6053801507960f84390868d0e3e386c5d480430052001c00e8161008f0f2c1f0896d0e3d010e00a802787960f8438f86d3000d005600580a707920f84390868d02de2c5a003c027000e0f34021850d003a00bc799801500b209b402f804707c1017e779826d13f211141018a0512ba292202cc015001629340378098808f09442f683cd0e3e1c8470d80e11c4e184c30881170bf6165c2c984a50ab611da013c00700863ccc0538047004e0f7400e4047837e0072013c00b004e011c22282031405011e0058445140d001e02180071e6601640548a31088a017c00e826d005e3bcc023895d13dd02a621f801480b3002c02c400780860f6c003805d9f46035a023c2030151001e003804300160f6c00e802f1e6601741368203008e02a600a843f145d017600a800b087e28ca023c63b0012035a022c6431e05010e7998a25014e0114799804306020ce413685ed002a0f341f185c11f9e3aa438f8721010a020c2758e2109ca0d8c36f82f90d1a093c7c282bb08cd01160538f330016291c02e8a33008e29340058015148e0ce40228099871e292a023c0431e66002c523805d14660ce400a83cd07b60f8c390868d003a137c0238e4080bb005419c83cd0891010e02e8043142a0af400a4043802a0f340058a1d0086291a02ec0070926388438f813900ba441433a8b2080bb04e400582a51665004e02e81ad1dfe3f04009404781720184108402982de2a3a005c00b1d2d001e003801c804b093c06380610305002e00e8025009a15c4012800b003a350c10e800701320f241f18721213a29d4005cd4307b600a4316800b03c500a605480251a860074017854b0cea1c84392866901820ce43468025003a427405c816f00c22cd4721802909622a9c7ca8f03038e011a060c02f0cea1c84346909d02de2cc205fcb77023204da054cd43004a00742a580a9060600bc19c83e50e3e1c843928e210cd2274c05f81c70182007401783e50e3e38844e9806f156502fe012801d0606152c01781bb04e602b427484ff0c2e02d405f80c1a13a2b3a05fc33900de38fc47c40b58da2268c260808b82c2390c11e808a815b05840dc40a9803a00bc1e4832b16a5029e017801c804b15c4012400b8c5a0cfc005404782de2462012c01d014e3ccc2a5800701320f240128015008e01bc1288d4304e60f6c50d8a45145e0ce41f18fcb0e3e1c842588e210d1a274c61a838d13ee01846ec82af030608dc0b280e903fd029e51482a51a862d4a04fc45d040102260308218801334cc004407f86860d1420282ac80f3383405c4077848a096a020c04115da164454c405f802a35cc4ff4059802a28cc6b98a4c808b0f2420f404186c20522013c25f0089008600a89e6803b01fc013801d00420f34012c32f03f90086006802512e5007603f8021004e00741c7800d1366259c02c89b0804f00741c68e97003a0f04013862d1ce20bec2b2827300420f6c1a0804101b213dc30f84590a75010601083db06823a5c00e83c1004e18b417d85751f4201fc24a835d032e267a013c07f00420f34013800d008225a2010c00b004202641bc801c804300741c6800b0042007403f800d12ca269c037838f1349002e010801d00fe002c4cf83751371002e74b801d004201fc33a871f1c42274c02f862d201e0e344bc800b12a9017e03f801d1d2e00847d086750e3e386c4df8f87071a26a2010c01d00be048c74b8fa300fe029c4de800d00fe25a419a83cd07c61c843468f85015602bc05c87250cd21bfc38f8e21049e01dc4df846d00f217b41368fa708f20d5c070844b0b1613ac049802105d239841fd407980fe007402f8379139d017e33a87211c4e1a3438f8e2100ee00741808e9700fe003404f89d3015202244e08257186a17f42fd80610962153c5c58c1d055e02b431b80b51c7a003402f807912c502d611d8970815b0f24006833513b2107c4b740a98cea1c84713868d059e00341ed850d06660d144e082571f9630d4258806108e607244b4409f80ee01fc04f80a7803a3a5c0f68fa3066a0b3c1ed834500ee0efc17d862d06ba065a04fc335138606ac4df40898cea1c84713871f1c360f3404485eb04ae17f42fd842500aa270a044c9dd1f0e278203fc01d071a003403f80771bce1a543b580891602298471e8afe811301fc1e68e9703aa3fac57e8fa3068d01fe1e683d480f33b7c18c4077871e007600e82d3136d01d6710826d06ae01e436c4041857a26aa013c041004d0076169843f003901b61c1809880cb0d4c33a4059879a0dda025ca731f722cf2023c3090ce901161368269140d00961e6832f0049010e0b9816e80830cbc4da4027801a26d44ba802585720f8a00ec00d12d1006634b900e801b) (ReplayFast.packedGroup 6 0x6600c84f50015006602e8289003a016400a80190036010a026c0db0012191c11380a88033002c00bc227004d005600a86470c7e036c0b080170182089c0b9401793ae02fc09481df0d1605ba00ac0a902b204b40b6824f02ea05ba008c0150022015400e804d00ba18b4032837900ae427434c89d301b10056008805d0c5a18cc00e812901ea05e40328155061a042402b837902810046008805d0c5a009a008c05d023a35cc31b80db13ae005413986330022015c00c900f0d32389c71e801701bd00661e88d7313ae05f406181470aae38f483f875f0eca1d9c3b480af0156388437e86670cd219ac05c838d00c601bc23683370b9e016c06680850126115400c82e880b70cdc05d836508aa0b9400cc6ef1cc20aa200bc269010e005c8074011802a01743168633003a0de426580110b02039c0a380cb0296047c0908087080a016c69d401784ae17ac34c868d1c4e027406385fd01ee0184258818302ae0594074818c802b017431b80db0c5a18cc00e806b00ae006400a8137025204b4010808713a6099407f83d1017a17ac12b89d70b221a6434e869b002e3c4434686c50d9e17f479b80c709da073425a855100ce018c08883bd01ba029436e4015802a0c340bc401580d2030c04389d304ca0f4405e80150d321a6c788815b1c4e1b3c05780fd1e6d00660b3816902b2055400c8e3c80d70364023806b02f235cc1bc814280d7082c03580698aae09442f580b280bb00046a180691e06016403b8fe700ba029a034c50d1e0600246a1806902a61b5c25c828b0d3202440b140699e06350c02c850d001201a405486d709720a2c34c809102d901a66a1801d0a1a3c0c004828b00da048c36b80690d32024618f842880db01741c1813b0d020e3c09f405d871e182c2868f030012016400e809100ba04b47f3828b00da0082048c60b1e060164286800902863f9c145814700db08c403683ba80bb1434781800904ae265402e80b10aba1a2c34784b11c421b340488fe70f2203ac0e781a90dae05a2048c9950d16388436b80779f22030a036c50d1e06002425884d7003a01a402e84b9029501a625c813280b303640349113003a048c084813f061a04ec2e28059031e069c06886991c4e0dd471e809b00120cdc28683451b1901a6043804b0b8a01a4004850d032e007413880470d0a002a034c01d00d21d7c70d8fab001501a671e804680bb265472784188063274c036402f805e2cf42ae8b56805f00bc06a80ca805f2a2c20a824b005d00462d781b506f20242004c02701b6002402e801d00d200443218d1104620a2a008c01d0022093c12481308023002402e801d0022064c08d810501c603ec03b831a8023002406d802700ba00740c9806909aa00440c381131a0a00d47af8d911b120c2c06440118326003c008838b02560512008c19309aa00d4018817b1e8e041c2fc818508020ff431d86290b7635346cb8d891b2a0d64008406981ae014400e806900f6190c08180550582011a02ec0db00ba009a008c19f0291002606d802700ba036c013801d01ae190c1598571051608c40d683dd09aa060c1f5800f001200447ab8e7f0a161c6c84340098ae2190c1c18008835b01ec034808d027233d208ec01d008d01ae0c08087218901a60358069023904e6043804a825f04bc182410f96fe3e0c56440ed81da043a064c1390192416c0b140779c7201da08ac1ad076a081c08a41ad876a06b416f82d119b506b666782d91ba506ae6148f39009d06961b9801e83473a1482f86e683430564104812c833f04fc2c78142833b2c4c06d407980d60cc403c4101886210dc29e4007800e04020a8c00702a1032e00380ca8333001c1634197800e0cb201dc0070075000600380008327001c51e418f800e19f20c0c007148105f600387e682f3001c5bc4173800e2caa0b6c007165105a600389f282cf001c5284163800e2a8a0acc007158505560038ac482a7001c563414b800e2c6a0a4c007156d051e0038a2c8287001c5b04141800e2d8a09fc00716c904ee0038b6c8273001c56a4137800e2002099c00714d504c60038a58825b001c5424129800e2a1a091c0071511047600389ae8237001c4704117800e2342082c00711e503ee00388fc81eb001c4a140f3800e2512073c0071259038e003891281bf001c4a040db800e2d2206cc007155903260038a188187001c51f40c1800e2cb205fc00716f902a60038b7a814f001c521409b800e2c3204cc00715f501be0038a0e80cb017c25180be80bf01945bb806f00bd02462c0822a80df01945bb806f01c606d45e1406f89a20a7a032c2410235017e0b081cb1c8501660038b7b158e082c5444055800e2482028c0071375013602380070c0d012e0038a22808f001c5374043800e2d2a017c25f05061b9c713804b16ad00a63728050804f001c5a6402584c2068a00ec0070121005612885eb03521afc772400d87a2130a005cb4f000f002c0068007009a3a5a005c00b000e00740b0804700160f2c166801514a9002e0058a77002b009400a8027000e007405381610cea1c7c014896d014e19d438f8e1b00522ea4390802f00de1af404d838f152900be05386750e3e386c0148ba90e5619b454b856d071e2b3a014c0a70cea1c7c710801d001600a44e98ad08053001c01783e90ce9009e013800704ea))) (q (ReplayFast.packedGroup 6 0x377a033c48b07fa123424784ba80cb122c2478f4a804b32e40128da080c7122c03183fd00ce10c4245806301b6123c0324067a042036a032c3f500ad018e247803a80bf377c67480031bf5017602f805d007200d4663405f9b7e33140018dc680bb33040108dc080b7358401c8d5e80af015c011802b19ad015e67080391bad01360268de919ca00946ed404d809a37540158cd2809b00e4026403d807a0a3202ac4f500a9014e67480251bd9013666e802319c900f6087803d0b1a2b32024c005056d00fe6758df7005637ba01ec591021d000e170800280770cdc001403985be000a01ac2dd000500b616d800280570b64001402985ae000a012c2d50005008e168800280430b8c001401b85e20e2475140158cf6005464b8cf6802b025c04a8c8e8027040415b400d85ea0454001c00d00062b4a006c0d50131000e00d8b0300422bfc001825d04f6003400f80150026134c57b401380262c0200ac37301310036124800d0005004e04c862b07262bfc6cc820f153609dc0b8400394160264011807d000605ac00a8099004609e40b84003933e0264011827902e201f413d825f004a007c00984530dca38844e98a9b03d22bfc0148003160100a6587817714c9004e12f8249007e4204835803f13a6004c54d40258132114c1b98099024a2bfc3738e27004a10ac57b402584f205c458040239606006e00d82611c26267a00dc01b1602092c1308283013209ec0118a9b0dca386c5d4801f004a098404c827b041e0b9c57383cf003e0dcc57b4023834629841308099005205dc01140298036091413083d3098628440b0802b153609d461081df00522432015c099036e008e1c98afe8037006c57e80991f3a008c130899f0c2a2bba011c09901f2006c57e40218726026200dc01b04c217b412482830dca1b9c7108e1b01c21a341e99105004240340678fcd010613ac0118af71bce07144cf90d9018a298403380a1006a07ac03a4023813209ec01c838715fd006e480801b049209847b0802304920084286860b0132386c7e6801509d2308454d802d021600961bd8afe8047092401083d301320b0c37286e71c42386c346900d17e63f34040858909d2161454d81b315fe0ac46f3899e80430f4c1cd8a0a8037008c012802115360984012872d03f226741f7801a80430984396809904f607e4015899d1de6034c00f8373004100961308e1f15e9008e04c802315fe0f4c01d8a9b004a05740a68a08804b3084012403b83662bfa012c2751f1a0464012803b0dca386c1648bf3046e0812012c215004a259201dcc4b0ada091c4b240399c363e1c0d24035953609d401f9081002500ae3468316804709841248fc50c7a08cc83682611c3e008652f899515e1006e47f805f1411006628685f700320e4c004401987261aec06b40159602005457e40179eaa074a00ac0a3133d000e13d816b003e0f4412f824b0bd638940fc82831f7a122457486e50dce12cc71080e10d1a033c61a80bb016e014c0158003088e117c006815f0db61adc36e85410382196a008c0190016017400b8019004200741388059002a058400881351a26008c026850d003643b41048c0f046a3cac056402382a6089c0aa4021802e006402c8011003a0174010864701b6008c0a9910502d1008e025801100ba007400b801900b2008432380db021a04d4043910520f608240914021826a06840ac80c3010e043483d4019802e004400e805d0c6618dc31680470032008c021802101b604d42378d8f1ed2352c888817f02a9008e061818100d205a200cc633008e008431b80db026a00646c7846f0085008610b81a0802f004400e805d002e18cc31b862d004600e4077805701b604d401e8049004200d423782171b1d00d6061900f1ae61a640a186bd071a00ec6c74021826a04b401089d7010e11bc80781331a6a1a646a3868d1c4e02747cb8c351e6e00d47a3806100b5012606d81350942352c024802113ae403c09986991c4e02747968f37006a0654258805b9716032a024c17f1ae60e340a1403d825206040bc8087042e431201cc0230022017400b826f003a1864274863701b618b43198135011a04e483391191a5e34d4237813d018604b40bc81910d7a1b0a011c01100ba005c31b80db0c5a18cc1378135003a058400c803909fe185c01180b5192a0d0c0ce8dab1b5205e425b816c804713fc0b084b1004601240788405087210d403f819d007900e613780ac80330e64725842d025d005e1378011026a007402e805b02c2005c0918019017e18fc3218d130152036c01c80c1042e11bc0c580791b1e02041cc84db0335006602e801d002e17dc0cc805b024600641c7864a8033191c0548e3d0ed219ac0b78c350112030200bc05b02c2017413790ed024e005c321801900720124072814f1cf213a47e68771213a009a00cc12702c209bc85a808b00e201ca00bc05d003a016c00880190c7e005a00dc2270251006606d816104de077c34590ed024e04d40a88d1300720124201814f1c8639e403084e9017204b4099833104990046008801901e6007408d805d00c6441436b80db0d32191c321801a80c7046c08b827102c2089c0ef80f50d16344c0b780e28033006402dc04b0016017402d8647220a036a02dc00b003a017488286d701b61a6432180470037389c0218e3d004d) (q (ReplayFast.packedGroup 5 0x16f401381e71561001e0288f9e800b01440088015001e3c3c26b800500c601c479c8f9f0449001600a800f1e1e135c0028055000200440038031001a005c017806b03b500360188f0b0b022c9c0068b871df5005e0268e5100310056028805500020044003803100c2005400b859d1eaa0a3c29981db0ea200bc00cc03f003200b40148ce4803333740108de8802f00c4006800300ba1cc4165875108ca14cc01382010962079c84f8ace802b014402a80111d5a0062003c05900e601ea000c05100aa012c00580450022001c00080151f1201b400b4015802a0032000c00100f1005e025807d00a21cc400f85c50402009c020858d029a084a00acea30049001e00380110096014400b8267002a3e7c7c483ec802b00440058015009636946fe802b19e1005602580550016004401280531ca215cc0198f5503b60144022801f0b8a105400a85c9006e006a021c04b00a2018c7cf8f89004d00de1248064802f01cc02185c500a20154593804b058a160400880531eaa0a3c2848037002d00e66fa8dff005633ca003c043009601440238006806b00e401a8cee803b00746fc8ced005637c202dc0110049000e03a805b000600846ae40799f3e014a012c08100f200940158cee810337ec6f6802d19d101fe10d801d03c2009601480788047009403f8023007232da03fccb50056366a031c05100aa01260318e8f07fa012203ec0550501007600e8cdf004237aa03ccdf30042338203bc457001101062de8041004d01d66518c9f006a329200dcb5915ba085453b400180360002039c0f9000101c6707800080df06ac000404f809e0002036c2ab0001018e810800080b33e74000405587120002028c37d0001012e1c88000808f18d4000404581aa0002021c33d000100c61c98000804f009c0188ce7006a33b2018c003007237e2013cde119aa00846ee401d805200b467340198e5e014a008c3f50001002e1f98000801312840318498800f36bc65f8021005636cc7cf8da48003001c000850d0012002c0134007800e014400e80470022345c02140118002035c008895d01b100460088de70d16388400080190061004600380508017000402280d6800f004406b400181ae0004036863f00b218b4008811d0376036c00380510086002c27a80ed00a9001e02580d7000201b431680db0312021c046800680b301b406b80010c5a18fc02c804280db035c00880db004e3d440284007811e001c69c40678942018c033406b9eaa014a034cc291e51019e02b809f0931015e25080631cad014e02b805280cb0f3c1308e191f75018e0318431091e01940338e81004b00946ce405380a6) (ReplayFast.packedGroup 3 0x16000c2c480430096002c00080310006015c02d4003801600440258001006201540288003000e001401c40078016009c024801c80070144025805500120124000805100aa012c008800b000e002402f8731040200c4024800300ba003c00685cb006a378a007c1e700920172006c03b15910026003804500a2007c0058011009601fa003c00b0022012c000803100aa01440338005000e00f401d80531ca23ab42b98294800f015c03b804e800b116c00440018096002c0008055000a004438980230ae6004a000c001006201440318011000e01a4037805d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23695 : (runProg 6 (evenMask 217) (s23695,get4 s23695 0) p23695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h46 h64 h76 h79 h80 h88 h94 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23695 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5537,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3205,(R Z7841 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z300,(R (R Z4644 u39 39) u103 103),Z300,Z300⟩,⟨(R (R Z1629 u16 16) u64 64),Z5642,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2659,(R Z6688 u64 64),Z2659,Z2659⟩,Z3413⟩,⟨⟨Z930,(R (R Z5374 u39 39) u103 103),Z930,Z930⟩,⟨Z1924,(R (R Z5766 u39 39) u103 103),Z1924,Z1924⟩,⟨(R Z2834 u103 103),(R (R Z6959 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3665⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z5448,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5872,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2995,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2995,Z2995⟩,Z4258⟩⟩,⟨⟨⟨Z35,Z4496,Z35,Z35⟩,⟨(R u29 Z1469 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2525 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3260⟩,⟨⟨(R u1 Z408 1),Z4698,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1729,Z5674,Z1729,Z1729⟩,⟨Z2679,(R (R Z6770 u68 68) u75 75),Z2679,Z2679⟩,Z3467⟩,⟨⟨Z971,(R (R Z5392 u39 39) u103 103),Z971,Z971⟩,⟨Z1973,Z5803,Z1973,Z1973⟩,⟨Z2868,(R Z7015 u64 64),Z2868,Z2868⟩,Z3759⟩,⟨⟨(R Z1198 u88 88),Z5467,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2315 109),(R Z6024 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3030,(R (R Z7652 u24 24) u88 88),Z3030,Z3030⟩,Z4321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4568,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1498 93),Z5579,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2574,(R Z6520 u92 92),Z2574,Z2574⟩,Z3304⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5320,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z5698,Z1789,Z1789⟩,⟨Z2762,(R (R Z6829 u68 68) u92 92),Z2762,Z2762⟩,Z3536⟩,⟨⟨Z1003,Z5409,Z1003,Z1003⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5824 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2913 49),(R Z7120 u92 92),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3821⟩,⟨⟨Z1317,(R (R Z5486 u39 39) u103 103),Z1317,Z1317⟩,⟨(R u109 Z2361 109),(R Z6180 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3050,(R Z7691 u92 92),Z3050,Z3050⟩,Z4356⟩⟩,⟨⟨⟨Z247,Z4612,Z247,Z247⟩,⟨(R u29 Z1557 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5347,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,Z5735,Z1834,Z1834⟩,⟨Z2781,(R (R Z6855 u64 64) u68 68),Z2781,Z2781⟩,Z3596⟩,⟨⟨(R u93 Z1070 93),Z5430,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨Z2973,(R Z7371 u75 75),Z2973,Z2973⟩,Z3874⟩,⟨⟨Z1363,Z5508,Z1363,Z1363⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6280 u75 75),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3089,Z7757,Z3089,Z3089⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1415,Z5542,Z1415,Z1415⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4654,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u80 Z1642 80),Z5646,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2663,(R Z6708 u64 64),Z2663,Z2663⟩,Z3427⟩,⟨⟨Z934,Z5378,Z934,Z934⟩,⟨Z1940,Z5779,Z1940,Z1940⟩,⟨(R Z2838 u103 103),(R (R Z6974 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3675⟩,⟨⟨Z1148,Z5452,Z1148,Z1148⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5980 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2999,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2999,Z2999⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4504,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1476 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2530 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3292⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4708,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1737,Z5679,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3495⟩,⟨⟨Z981,(R (R Z5396 u39 39) u103 103),Z981,Z981⟩,⟨Z2041,Z5808,Z2041,Z2041⟩,⟨Z2874,(R (R (R Z7056 u24 24) u75 75) u88 88),Z2874,Z2874⟩,Z3763⟩,⟨⟨(R u29 Z1255 29),Z5472,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3035,(R (R Z7662 u24 24) u88 88),Z3035,Z3035⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4583,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5584,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3310⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5326,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1814 u103 103),Z5702,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2769,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2769,Z2769⟩,Z3555⟩,⟨⟨Z1019,Z5413,Z1019,Z1019⟩,⟨(R u45 Z2084 45),(R (R Z5828 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z7151 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3829⟩,⟨⟨Z1327,Z5494,Z1327,Z1327⟩,⟨(R u45 Z2383 45),(R Z6196 u74 74),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3056,(R (R Z7711 u64 64) u92 92),Z3056,Z3056⟩,Z4362⟩⟩,⟨⟨⟨(R u14 (R u8 Z261 8) 14),(R (R Z4624 u39 39) u103 103),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5619,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2617 113),(R Z6600 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5353,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1844 u44 44),Z5745,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2787,(R (R Z6862 u64 64) u68 68),Z2787,Z2787⟩,Z3618⟩,⟨⟨(R u93 Z1083 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2982,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2982,Z2982⟩,Z3878⟩,⟨⟨Z1374,Z5518,Z1374,Z1374⟩,⟨(R u80 Z2470 80),Z6352,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3100 u92 92),Z7773,(R Z3100 u92 92),(R Z3100 u92 92)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4476,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1422,Z5549,Z1422,Z1422⟩,⟨(R u113 Z2516 113),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4664,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5655 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,(R Z6721 u68 68),Z2671,Z2671⟩,Z3455⟩,⟨⟨Z954,Z5383,Z954,Z954⟩,⟨Z1954,(R (R Z5790 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2843,(R (R Z6980 u24 24) u88 88),Z2843,Z2843⟩,Z3719⟩,⟨⟨(R Z1171 u24 24),Z5457,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5988 u68 68) u92 92),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3009,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3009,Z3009⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4520,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1490 93),Z5570,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2551 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3296⟩,⟨⟨(R u14 Z478 14),Z4716,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1759,(R (R Z5684 u39 39) u103 103),Z1759,Z1759⟩,⟨Z2734,(R (R Z6817 u64 64) u68 68),Z2734,Z2734⟩,Z3503⟩,⟨⟨Z986,Z5401,Z986,Z986⟩,⟨(R u8 Z2046 8),Z5812,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2883,(R (R Z7108 u24 24) u88 88),Z2883,Z2883⟩,Z3773⟩,⟨⟨(R u93 Z1287 93),Z5478,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3042,(R (R Z7676 u24 24) u88 88),Z3042,Z3042⟩,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4592 u39 39) u103 103),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3317⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5335,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨Z2773,(R Z6843 u68 68),Z2773,Z2773⟩,Z3581⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5417,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 Z2122 109),(R (R Z5832 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2947,(R (R (R Z7320 u24 24) u75 75) u88 88),Z2947,Z2947⟩,Z3854⟩,⟨⟨Z1342,Z5499,Z1342,Z1342⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6232 u64 64) u74 74),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3074 u64 64),Z7733,(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4368⟩⟩,⟨⟨⟨Z283,(R (R Z4631 u39 39) u103 103),Z283,Z283⟩,⟨(R u93 Z1581 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2647,(R Z6626 u64 64),Z2647,Z2647⟩,Z3351⟩,⟨⟨Z907,Z5357,Z907,Z907⟩,⟨(R u108 Z1858 108),Z5754,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2810 u39 39),(R (R Z6882 u64 64) u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3633⟩,⟨⟨(R Z1116 u24 24),Z5440,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2241 u75 75),Z5859,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2987,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2987,Z2987⟩,Z3882⟩,⟨⟨Z1382,Z5526,Z1382,Z1382⟩,⟨(R u108 Z2478 108),Z6392,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7785,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1431,Z5554,Z1431,Z1431⟩,⟨(R u113 Z2521 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3245⟩,⟨⟨(R u8 Z366 8),Z4676,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2675,(R (R Z6747 u64 64) u68 68),Z2675,Z2675⟩,Z3462⟩,⟨⟨Z967,Z5388,Z967,Z967⟩,⟨Z1966,Z5796,Z1966,Z1966⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6990 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3738⟩,⟨⟨Z1193,Z5462,Z1193,Z1193⟩,⟨(R u45 Z2304 45),(R Z6006 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3018,Z3018⟩,Z4310⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨(R u93 Z1494 93),Z5574,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),(R Z6496 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3300⟩,⟨⟨(R u15 Z529 15),Z4732,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨Z2749,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2749,Z2749⟩,Z3527⟩,⟨⟨Z993,Z5405,Z993,Z993⟩,⟨(R u8 Z2050 8),(R (R Z5817 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2890 u88 88),(R (R Z7114 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3799⟩,⟨⟨Z1304,(R (R Z5482 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3046,(R (R Z7682 u24 24) u88 88),Z3046,Z3046⟩,Z4345⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4602,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3321⟩,⟨⟨Z830,Z5341,Z830,Z830⟩,⟨Z1825,(R (R Z5727 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2777,(R Z6848 u68 68),Z2777,Z2777⟩,Z3589⟩,⟨⟨(R u29 Z1044 29),Z5424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2156,(R (R Z5836 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2962,(R (R (R Z7337 u24 24) u75 75) u88 88),Z2962,Z2962⟩,Z3861⟩,⟨⟨(R (R Z1358 u74 74) u94 94),Z5503,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6252 u75 75) u92 92),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u108 Z3081 108),Z7742,(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4383⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4639 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1594 93),Z5633,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,Z3392⟩,⟨⟨Z923,Z5361,Z923,Z923⟩,⟨(R Z1894 u39 39),(R (R Z5762 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2820,(R Z6903 u74 74),Z2820,Z2820⟩,Z3644⟩,⟨⟨(R Z1121 u24 24),Z5444,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5866,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2991,(R (R Z7570 u24 24) u88 88),Z2991,Z2991⟩,Z3886⟩,⟨⟨Z1404,Z5530,Z1404,Z1404⟩,⟨(R u49 Z2490 49),(R Z6408 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),Z7806,(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5539,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u94 94),(R Z7842 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z4647 u39 39) u103 103),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5643,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2660,Z6692,Z2660,Z2660⟩,Z3417⟩,⟨⟨Z931,Z5375,Z931,Z931⟩,⟨Z1930,(R (R Z5767 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2835,Z6963,Z2835,Z2835⟩,Z3668⟩,⟨⟨(R (R Z1145 u88 88) u94 94),Z5449,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5964 u68 68) u74 74),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2996,(R (R Z7587 u64 64) u92 92),Z2996,Z2996⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1470 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2526 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3261⟩,⟨⟨(R u1 Z414 1),Z4700,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1730,Z5675,Z1730,Z1730⟩,⟨Z2680,(R (R Z6771 u68 68) u75 75),Z2680,Z2680⟩,Z3488⟩,⟨⟨Z972,(R (R Z5393 u39 39) u103 103),Z972,Z972⟩,⟨Z1975,Z5804,Z1975,Z1975⟩,⟨Z2869,Z7025,Z2869,Z2869⟩,Z3760⟩,⟨⟨(R Z1199 u88 88),Z5468,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2316 109),(R (R Z6027 u64 64) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3031,(R (R Z7654 u24 24) u88 88),Z3031,Z3031⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4573,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5580,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2575,(R Z6524 u92 92),Z2575,Z2575⟩,Z3305⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1791 u39 39),Z5699,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2763,(R (R Z6830 u68 68) u92 92),Z2763,Z2763⟩,Z3538⟩,⟨⟨Z1004,Z5410,Z1004,Z1004⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5825 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),(R Z7126 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3823⟩,⟨⟨Z1321,(R (R Z5487 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2363 109),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,(R (R Z7696 u64 64) u92 92),Z3051,Z3051⟩,Z4357⟩⟩,⟨⟨⟨(R u14 (R u8 Z249 8) 14),Z4616,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u29 Z1564 29),Z5612,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2614 113),Z6592,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5348,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨Z2782,(R Z6857 u68 68),Z2782,Z2782⟩,Z3613⟩,⟨⟨(R u93 Z1076 93),Z5431,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2205,Z5845,Z2205,Z2205⟩,⟨Z2976,(R (R Z7376 u64 64) u75 75),Z2976,Z2976⟩,Z3875⟩,⟨⟨Z1368,(R (R Z5513 u39 39) u103 103),Z1368,Z1368⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6284 u75 75),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u108 Z3090 108),(R Z7758 u64 64),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1417,(R (R Z5543 u39 39) u103 103),Z1417,Z1417⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3211⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4656,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5650,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨Z2667,(R Z6712 u64 64),Z2667,Z2667⟩,Z3451⟩,⟨⟨Z936,Z5379,Z936,Z936⟩,⟨Z1943,Z5780,Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R (R Z6976 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3707⟩,⟨⟨Z1167,Z5453,Z1167,Z1167⟩,⟨(R u108 Z2282 108),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3000,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3000,Z3000⟩,(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1477 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2532 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3293⟩,⟨⟨(R u14 Z465 14),Z4709,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1749,(R (R Z5681 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2714 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3496⟩,⟨⟨Z983,Z5397,Z983,Z983⟩,⟨(R u8 Z2043 8),Z5809,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2877,(R (R Z7083 u24 24) u88 88),Z2877,Z2877⟩,Z3764⟩,⟨⟨Z1278,(R (R Z5473 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u109 Z2320 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,(R (R Z7664 u24 24) u88 88),Z3037,Z3037⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4587,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1504 29),Z5585,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2586 49),Z6538,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3311⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5327,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨Z2770,(R Z6839 u68 68),Z2770,Z2770⟩,Z3559⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5414,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R (R Z5829 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z7162 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3830⟩,⟨⟨Z1329,Z5495,Z1329,Z1329⟩,⟨(R u45 Z2385 45),(R Z6212 u74 74),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3061,(R (R Z7722 u64 64) u92 92),Z3061,Z3061⟩,Z4364⟩⟩,⟨⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z4626 u39 39) u103 103),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u29 Z1568 29),Z5620,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,Z6608,Z2628,Z2628⟩,Z3337⟩,⟨⟨Z883,Z5354,Z883,Z883⟩,⟨Z1845,Z5750,Z1845,Z1845⟩,⟨Z2789,(R Z6871 u68 68),Z2789,Z2789⟩,Z3619⟩,⟨⟨Z1095,Z5437,Z1095,Z1095⟩,⟨(R u108 Z2217 108),Z5854,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2983,(R (R Z7504 u24 24) u88 88),Z2983,Z2983⟩,Z3879⟩,⟨⟨Z1376,Z5520,Z1376,Z1376⟩,⟨(R u108 Z2472 108),(R (R Z6354 u24 24) u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7774,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4478,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1424,Z5550,Z1424,Z1424⟩,⟨(R u113 Z2517 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u8 Z354 8),Z4666,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R Z6723 u68 68),Z2672,Z2672⟩,Z3456⟩,⟨⟨Z957,Z5385,Z957,Z957⟩,⟨Z1960,(R (R Z5791 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2846,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2846,Z2846⟩,Z3722⟩,⟨⟨(R Z1172 u24 24),Z5458,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5992 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3011,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3011,Z3011⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4523 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1491 93),Z5571,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2552 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3297⟩,⟨⟨(R Z483 u12 12),Z4722,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1760,(R (R Z5685 u39 39) u103 103),Z1760,Z1760⟩,⟨Z2736,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2736,Z2736⟩,Z3505⟩,⟨⟨Z988,Z5402,Z988,Z988⟩,⟨Z2047,Z5813,Z2047,Z2047⟩,⟨Z2887,(R (R Z7110 u24 24) u88 88),Z2887,Z2887⟩,Z3793⟩,⟨⟨(R u93 Z1292 93),Z5479,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3043,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3043,Z3043⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4594,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5596,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2590 49),Z6556,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3318⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5337,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1821,(R (R Z5709 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2774,(R Z6845 u68 68),Z2774,Z2774⟩,Z3582⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5419,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2133,(R (R Z5833 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2953,(R Z7323 u75 75),Z2953,Z2953⟩,Z3857⟩,⟨⟨(R (R (R Z1354 u74 74) u92 92) u94 94),Z5500,(R (R (R Z1354 u74 74) u92 92) u94 94),(R (R (R Z1354 u74 74) u92 92) u94 94)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6244 u75 75),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7735,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩,Z4370⟩⟩,⟨⟨⟨Z292,(R (R Z4632 u39 39) u103 103),Z292,Z292⟩,⟨(R u93 Z1583 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2648,(R Z6628 u64 64),Z2648,Z2648⟩,Z3352⟩,⟨⟨Z920,Z5358,Z920,Z920⟩,⟨(R u108 Z1861 108),Z5757,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2815,(R (R Z6883 u64 64) u68 68),Z2815,Z2815⟩,Z3639⟩,⟨⟨(R Z1117 u24 24),Z5441,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z2269 108),Z5863,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2988,(R (R Z7521 u64 64) u92 92),Z2988,Z2988⟩,Z3883⟩,⟨⟨Z1383,Z5527,Z1383,Z1383⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6402 u24 24) u88 88),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7786 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1434 u12 12),Z5556,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2522,(R (R Z6460 u24 24) u88 88),Z2522,Z2522⟩,Z3246⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4682,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2676,(R (R Z6766 u68 68) u75 75),Z2676,Z2676⟩,Z3463⟩,⟨⟨Z968,Z5389,Z968,Z968⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3741⟩,⟨⟨(R Z1195 u88 88),Z5463,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z6008 u68 68),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3023,(R (R Z7643 u24 24) u88 88),Z3023,Z3023⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4559 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),(R Z6500 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3301⟩,⟨⟨(R u15 Z530 15),Z5314,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨Z2750,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2750,Z2750⟩,Z3528⟩,⟨⟨Z997,Z5406,Z997,Z997⟩,⟨Z2068,(R (R Z5818 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2891 u88 88),(R (R Z7115 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3810⟩,⟨⟨Z1307,(R (R Z5483 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2357 109),(R Z6100 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3047,(R (R Z7683 u24 24) u88 88),Z3047,Z3047⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1554 29),Z5605,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),(R Z6566 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5342,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R (R Z5730 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2778,(R Z6850 u68 68),Z2778,Z2778⟩,Z3591⟩,⟨⟨(R u29 Z1056 29),Z5425,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5837 u39 39) u103 103),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2964,(R (R (R Z7341 u24 24) u75 75) u88 88),Z2964,Z2964⟩,Z3866⟩,⟨⟨(R (R (R Z1359 u74 74) u92 92) u94 94),Z5505,(R (R (R Z1359 u74 74) u92 92) u94 94),(R (R (R Z1359 u74 74) u92 92) u94 94)⟩,⟨Z2435,(R Z6256 u75 75),Z2435,Z2435⟩,⟨Z3083,Z7745,Z3083,Z3083⟩,Z4386⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4640 u39 39) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨Z2652,Z6668,Z2652,Z2652⟩,Z3393⟩,⟨⟨Z924,Z5362,Z924,Z924⟩,⟨(R u109 Z1905 109),(R (R Z5763 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2822,(R (R (R Z6905 u24 24) u74 74) u88 88),Z2822,Z2822⟩,Z3649⟩,⟨⟨Z1127,Z5445,Z1127,Z1127⟩,⟨(R u108 Z2274 108),Z5867,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2992,(R (R Z7572 u24 24) u88 88),Z2992,Z2992⟩,Z3915⟩,⟨⟨(R (R Z1407 u75 75) u92 92),Z5531,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7807 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R Z4440 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1412 u75 75),Z5540,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u94 94),(R Z7852 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R (R Z4648 u39 39) u103 103),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5644,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2661,Z6696,Z2661,Z2661⟩,Z3422⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨Z1936,Z5774,Z1936,Z1936⟩,⟨(R Z2836 u103 103),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3670⟩,⟨⟨(R Z1146 u94 94),Z5450,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u108 Z2279 108),(R (R Z5968 u68 68) u75 75),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2997,(R Z7611 u64 64),Z2997,Z2997⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4502,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1472 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2527 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3263⟩,⟨⟨(R u1 Z415 1),Z4702,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1735,Z5676,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R (R Z6773 u68 68) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3489⟩,⟨⟨Z979,(R (R Z5394 u39 39) u103 103),Z979,Z979⟩,⟨Z1976,Z5806,Z1976,Z1976⟩,⟨Z2871,(R Z7026 u64 64),Z2871,Z2871⟩,Z3761⟩,⟨⟨Z1200,Z5470,Z1200,Z1200⟩,⟨(R u109 Z2317 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3032,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3032,Z3032⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1501 29),Z5581,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),(R Z6528 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3306⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5324,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1812 u103 103),Z5700,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2764,(R (R Z6831 u68 68) u92 92),Z2764,Z2764⟩,Z3540⟩,⟨⟨Z1005,Z5411,Z1005,Z1005⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5826 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3826⟩,⟨⟨Z1322,Z5489,Z1322,Z1322⟩,⟨(R Z2381 u78 78),(R (R (R Z6188 u24 24) u74 74) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3052,(R (R Z7704 u64 64) u92 92),Z3052,Z3052⟩,Z4358⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4618,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5613,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3331⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1839 u44 44),Z5740,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2783,(R Z6860 u68 68),Z2783,Z2783⟩,Z3614⟩,⟨⟨(R u93 Z1077 93),Z5433,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨Z2978,(R (R Z7387 u64 64) u75 75),Z2978,Z2978⟩,Z3876⟩,⟨⟨Z1369,Z5515,Z1369,Z1369⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6286 u75 75),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u108 Z3092 108),(R Z7767 u64 64),(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1418,Z5545,Z1418,Z1418⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4662,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R (R (R Z6719 u24 24) u68 68) u88 88),Z2669,Z2669⟩,Z3452⟩,⟨⟨Z941,Z5380,Z941,Z941⟩,⟨(R Z1946 u46 46),Z5782,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2840,(R (R Z6977 u24 24) u88 88),Z2840,Z2840⟩,Z3708⟩,⟨⟨(R Z1169 u24 24),Z5455,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3005,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3005,Z3005⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5567,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2549 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3294⟩,⟨⟨(R u14 Z466 14),Z4710,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1750,(R (R Z5682 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2719 113),(R (R (R Z6806 u24 24) u68 68) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3498⟩,⟨⟨Z984,Z5398,Z984,Z984⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,⟨Z2878,(R (R Z7095 u24 24) u88 88),Z2878,Z2878⟩,Z3765⟩,⟨⟨(R u93 Z1281 93),Z5475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,(R (R Z7665 u24 24) u88 88),Z3038,Z3038⟩,Z4331⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4588,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1505 29),Z5586,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z6540,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3315⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5330,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1817 u103 103),Z5704,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2771,(R Z6840 u68 68),Z2771,Z2771⟩,Z3566⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5415,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z2942,Z2942⟩,Z3842⟩,⟨⟨Z1330,Z5496,Z1330,Z1330⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6216 u74 74),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3067,(R (R Z7731 u64 64) u92 92),Z3067,Z3067⟩,Z4365⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z4627 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5626 u39 39) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2645,Z6612,Z2645,Z2645⟩,Z3339⟩,⟨⟨Z894,(R (R Z5355 u39 39) u103 103),Z894,Z894⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨Z2791,(R Z6872 u68 68),Z2791,Z2791⟩,Z3620⟩,⟨⟨Z1102,Z5438,Z1102,Z1102⟩,⟨(R u108 Z2220 108),Z5856,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2984,(R (R Z7506 u24 24) u88 88),Z2984,Z2984⟩,Z3880⟩,⟨⟨Z1380,(R (R Z5524 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2473 108),(R (R Z6356 u24 24) u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7775 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4484 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1426,(R (R Z5551 u39 39) u103 103),Z1426,Z1426⟩,⟨(R u113 Z2518 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3237⟩,⟨⟨(R u8 Z357 8),Z4670,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2673,(R (R (R Z6736 u24 24) u68 68) u88 88),Z2673,Z2673⟩,Z3458⟩,⟨⟨Z959,Z5386,Z959,Z959⟩,⟨Z1962,(R (R Z5792 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2852,(R Z6984 u92 92),Z2852,Z2852⟩,Z3733⟩,⟨⟨(R Z1173 u24 24),Z5459,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5996 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3012,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3012,Z3012⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4524 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1492 93),Z5572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3298⟩,⟨⟨(R u15 Z524 15),Z4726,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1761,(R (R Z5686 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2745,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2745,Z2745⟩,Z3506⟩,⟨⟨Z989,Z5403,Z989,Z989⟩,⟨(R u8 Z2048 8),Z5814,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2888 u88 88),(R (R Z7112 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3794⟩,⟨⟨(R u93 Z1293 93),Z5480,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,(R (R Z7678 u24 24) u88 88),Z3044,Z3044⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4596,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1509 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2591 49),Z6558,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5339,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1822,Z5720,Z1822,Z1822⟩,⟨Z2775,(R Z6846 u68 68),Z2775,Z2775⟩,Z3585⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5421,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2136,(R (R Z5834 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2958,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z2958,Z2958⟩,Z3859⟩,⟨⟨(R (R Z1355 u92 92) u94 94),Z5501,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2411 109),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3079,Z7738,Z3079,Z3079⟩,Z4373⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4636 u39 39) u103 103),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1590 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,Z3357⟩,⟨⟨Z921,Z5359,Z921,Z921⟩,⟨(R Z1867 u68 68),Z5759,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2817,(R (R Z6889 u24 24) u88 88),Z2817,Z2817⟩,Z3641⟩,⟨⟨(R Z1118 u24 24),Z5442,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z2270 108),Z5864,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2989,Z7564,Z2989,Z2989⟩,Z3884⟩,⟨⟨Z1386,Z5528,Z1386,Z1386⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6404 u24 24) u88 88),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7796 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1437 u12 12),Z5558,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2523 49),(R (R Z6462 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3258⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4690,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨Z2677,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z2677,Z2677⟩,Z3464⟩,⟨⟨Z969,(R (R Z5390 u39 39) u103 103),Z969,Z969⟩,⟨Z1971,Z5798,Z1971,Z1971⟩,⟨(R (R Z2866 u24 24) u64 64),Z7013,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3756⟩,⟨⟨(R Z1196 u88 88),Z5464,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2313 109),(R Z6016 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3026,(R (R Z7644 u24 24) u88 88),Z3026,Z3026⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4560 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1496 93),Z5577,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R Z6510 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3302⟩,⟨⟨(R u15 Z531 15),Z5315,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1787 u39 39),Z5694,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,(R (R (R Z6827 u24 24) u68 68) u88 88),Z2754,Z2754⟩,Z3531⟩,⟨⟨Z998,Z5407,Z998,Z998⟩,⟨Z2070,(R (R Z5820 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2892 u88 88),(R (R Z7116 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3811⟩,⟨⟨Z1309,(R (R Z5484 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u109 Z2358 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3048,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3048,Z3048⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1555 29),Z5606,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5343,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R (R Z5731 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2779,(R Z6853 u68 68),Z2779,Z2779⟩,Z3594⟩,⟨⟨(R u29 Z1057 29),Z5426,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z2176 108),Z5838,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2965,(R Z7354 u75 75),Z2965,Z2965⟩,Z3868⟩,⟨⟨Z1360,Z5506,Z1360,Z1360⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6272 u75 75),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R u108 Z3084 108),Z7746,(R u108 Z3084 108),(R u108 Z3084 108)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4642 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5639,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2653,(R Z6672 u64 64),Z2653,Z2653⟩,Z3395⟩,⟨⟨Z926,Z5368,Z926,Z926⟩,⟨(R u109 Z1906 109),(R (R Z5764 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R Z6909 u74 74),Z2828,Z2828⟩,Z3654⟩,⟨⟨Z1140,(R (R Z5446 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5868,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2993,(R (R Z7575 u24 24) u88 88),Z2993,Z2993⟩,Z4254⟩,⟨⟨(R Z1408 u92 92),(R (R Z5534 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7816 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1414,Z5541,Z1414,Z1414⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4651,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5645,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2662,Z6704,Z2662,Z2662⟩,Z3424⟩,⟨⟨Z933,Z5377,Z933,Z933⟩,⟨Z1937,Z5775,Z1937,Z1937⟩,⟨(R Z2837 u103 103),(R (R Z6972 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3672⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z5451,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u108 Z2280 108),(R Z5978 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2998,(R Z7622 u64 64),Z2998,Z2998⟩,Z4277⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1474 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2528 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3291⟩,⟨⟨(R u1 Z420 1),Z4706,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1736,Z5678,Z1736,Z1736⟩,⟨(R u49 Z2687 49),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3493⟩,⟨⟨Z980,(R (R Z5395 u39 39) u103 103),Z980,Z980⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨Z2872,(R (R (R Z7041 u24 24) u74 74) u88 88),Z2872,Z2872⟩,Z3762⟩,⟨⟨Z1254,Z5471,Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z6035 u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R (R Z7661 u24 24) u88 88),Z3034,Z3034⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1502 29),Z5583,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3308⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5325,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1813 u103 103),Z5701,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2768,(R (R Z6833 u68 68) u92 92),Z2768,Z2768⟩,Z3542⟩,⟨⟨Z1009,Z5412,Z1009,Z1009⟩,⟨(R Z2082 u72 72),(R (R Z5827 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2933 113),Z7135,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3827⟩,⟨⟨Z1323,Z5493,Z1323,Z1323⟩,⟨Z2382,(R (R Z6192 u74 74) u92 92),Z2382,Z2382⟩,⟨Z3054,(R Z7706 u92 92),Z3054,Z3054⟩,Z4360⟩⟩,⟨⟨⟨(R u14 (R u8 Z258 8) 14),(R (R Z4623 u39 39) u103 103),(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u29 Z1566 29),Z5615,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2616 113),(R Z6598 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5351,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1840 u44 44),Z5744,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2785,(R Z6861 u68 68),Z2785,Z2785⟩,Z3615⟩,⟨⟨(R u93 Z1082 93),Z5434,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2210 u44 44),Z5852,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2979,(R (R Z7489 u24 24) u88 88),Z2979,Z2979⟩,Z3877⟩,⟨⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6288 u75 75),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3095 108),Z7770,(R u108 Z3095 108),(R u108 Z3095 108)⟩,Z4401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4466,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1420,Z5546,Z1420,Z1420⟩,⟨(R u113 Z2515 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4663,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5654,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,(R (R Z6720 u68 68) u92 92),Z2670,Z2670⟩,Z3454⟩,⟨⟨Z953,Z5381,Z953,Z953⟩,⟨(R Z1950 u46 46),Z5784,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2841,(R (R Z6979 u24 24) u88 88),Z2841,Z2841⟩,Z3710⟩,⟨⟨(R Z1170 u24 24),(R (R Z5456 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5986 u68 68) u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3006,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3006,Z3006⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1489 93),Z5569,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2550 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3295⟩,⟨⟨(R u14 Z476 14),Z4714,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1755,(R (R Z5683 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2731,(R Z6809 u68 68),Z2731,Z2731⟩,Z3500⟩,⟨⟨Z985,Z5399,Z985,Z985⟩,⟨(R u8 Z2045 8),Z5811,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2880,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2880,Z2880⟩,Z3769⟩,⟨⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3041,Z3041⟩,Z4336⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4591 u39 39) u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5592,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3316⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z5332 u39 39) u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2772,(R Z6842 u68 68),Z2772,Z2772⟩,Z3575⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5416,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z7271 u64 64) u74 74),Z2946,Z2946⟩,Z3848⟩,⟨⟨Z1332,Z5498,Z1332,Z1332⟩,⟨(R u45 Z2394 45),(R Z6224 u74 74),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7732 u64 64) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩,Z4366⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z4628 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1580 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2646,Z6620,Z2646,Z2646⟩,Z3341⟩,⟨⟨Z906,Z5356,Z906,Z906⟩,⟨(R u108 Z1849 108),(R (R Z5753 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2796,(R (R Z6873 u64 64) u68 68),Z2796,Z2796⟩,Z3632⟩,⟨⟨Z1114,Z5439,Z1114,Z1114⟩,⟨(R u108 Z2223 108),Z5857,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2985,(R (R Z7509 u24 24) u88 88),Z2985,Z2985⟩,Z3881⟩,⟨⟨Z1381,Z5525,Z1381,Z1381⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6360 u92 92),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7784,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1428,Z5553,Z1428,Z1428⟩,⟨(R u113 Z2519 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3242⟩,⟨⟨(R u8 Z360 8),Z4672,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2674,(R (R Z6737 u68 68) u92 92),Z2674,Z2674⟩,Z3460⟩,⟨⟨Z960,Z5387,Z960,Z960⟩,⟨Z1963,(R (R Z5795 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z2861 u64 64),(R Z6986 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3735⟩,⟨⟨Z1186,Z5461,Z1186,Z1186⟩,⟨(R u108 Z2289 108),(R Z6000 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3016,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3016,Z3016⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4540,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1493 93),Z5573,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3299⟩,⟨⟨(R u15 Z525 15),Z4730,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨Z2748,(R (R (R Z6820 u24 24) u68 68) u88 88),Z2748,Z2748⟩,Z3524⟩,⟨⟨Z992,Z5404,Z992,Z992⟩,⟨(R u8 Z2049 8),Z5816,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2889 u88 88),(R (R Z7113 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3795⟩,⟨⟨(R u93 Z1299 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3045,(R (R Z7680 u24 24) u88 88),Z3045,Z3045⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4600,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5601,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3320⟩,⟨⟨(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),Z5340,(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80)⟩,⟨Z1824,(R (R Z5726 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2776,(R (R Z6847 u64 64) u68 68),Z2776,Z2776⟩,Z3586⟩,⟨⟨Z1042,(R (R Z5423 u39 39) u103 103),Z1042,Z1042⟩,⟨Z2145,(R (R Z5835 u39 39) u103 103),Z2145,Z2145⟩,⟨Z2959,(R (R (R Z7335 u24 24) u75 75) u88 88),Z2959,Z2959⟩,Z3860⟩,⟨⟨(R (R (R Z1356 u74 74) u92 92) u94 94),Z5502,(R (R (R Z1356 u74 74) u92 92) u94 94),(R (R (R Z1356 u74 74) u92 92) u94 94)⟩,⟨(R u109 Z2420 109),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3080,(R Z7740 u64 64),Z3080,Z3080⟩,Z4374⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4638 u39 39) u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1592 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2650,Z6660,Z2650,Z2650⟩,Z3359⟩,⟨⟨Z922,Z5360,Z922,Z922⟩,⟨Z1871,(R (R Z5761 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2818,(R Z6890 u92 92),Z2818,Z2818⟩,Z3642⟩,⟨⟨(R Z1119 u24 24),Z5443,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z2271 108),Z5865,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2990,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2990,Z2990⟩,Z3885⟩,⟨⟨Z1401,Z5529,Z1401,Z1401⟩,⟨(R u80 Z2481 80),(R Z6406 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3158,Z7805,Z3158,Z3158⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4494,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1468 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2524 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3259⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4696,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1723,Z5671,Z1723,Z1723⟩,⟨Z2678,(R (R Z6769 u68 68) u75 75),Z2678,Z2678⟩,Z3465⟩,⟨⟨Z970,(R (R Z5391 u39 39) u103 103),Z970,Z970⟩,⟨Z1972,Z5802,Z1972,Z1972⟩,⟨Z2867,Z7014,Z2867,Z2867⟩,Z3758⟩,⟨⟨(R Z1197 u88 88),(R (R Z5465 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2314 109),(R Z6020 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3029,(R (R Z7646 u24 24) u88 88),Z3029,Z3029⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1497 93),Z5578,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2558 113),(R Z6512 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3303⟩,⟨⟨(R Z536 u12 12),Z5317,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1788 u39 39),Z5697,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2757,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2757,Z2757⟩,Z3533⟩,⟨⟨Z999,Z5408,Z999,Z999⟩,⟨(R Z2077 u103 103),(R (R Z5823 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3813⟩,⟨⟨Z1316,(R (R Z5485 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2360 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3049,(R Z7689 u92 92),Z3049,Z3049⟩,Z4354⟩⟩,⟨⟨⟨Z244,Z4610,Z244,Z244⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5608,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2612 113),Z6572,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5345,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨Z2780,(R Z6854 u68 68),Z2780,Z2780⟩,Z3595⟩,⟨⟨Z1065,Z5428,Z1065,Z1065⟩,⟨(R Z2187 u74 74),Z5839,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2970,(R Z7356 u75 75),Z2970,Z2970⟩,Z3873⟩,⟨⟨Z1362,Z5507,Z1362,Z1362⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6276 u75 75),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R u108 Z3086 108),(R Z7747 u64 64),(R u108 Z3086 108),(R u108 Z3086 108)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4643 u39 39) u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5640,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2654,Z6680,Z2654,Z2654⟩,Z3399⟩,⟨⟨Z927,Z5373,Z927,Z927⟩,⟨(R Z1920 u103 103),(R (R Z5765 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R (R Z6947 u24 24) u88 88),Z2831,Z2831⟩,Z3656⟩,⟨⟨(R (R Z1142 u88 88) u94 94),Z5447,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u108 Z2276 108),Z5870,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2994,(R (R Z7576 u24 24) u88 88),Z2994,Z2994⟩,Z4256⟩,⟨⟨(R (R Z1409 u75 75) u92 92),Z5535,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3195,(R Z7817 u64 64),Z3195,Z3195⟩,Z4444⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23695 ok23695)
